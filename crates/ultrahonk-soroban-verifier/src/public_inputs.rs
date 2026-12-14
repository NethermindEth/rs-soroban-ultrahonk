//! The checks on a circuit's public inputs and the public-input delta.
//!
//! The caller passes the public inputs as 32-byte big-endian words, in
//! circuit order. The eight limbs of the pairing-point object are public
//! inputs as well, but they come with the proof and are not part of what the
//! caller passes.

use crate::field::Fr;
use crate::types::{
    fr_is_canonical, VerificationKey, FIELD_ELEMENT_SIZE, PAIRING_POINTS_SIZE,
    PERMUTATION_ARGUMENT_VALUE_SEPARATOR,
};
use crate::verifier::VerifyError;
use soroban_sdk::{Bytes, Env};

/// Words copied out of the host in one call by [`for_each_word`].
const WORDS_PER_READ: usize = 32;

/// Calls `f` with every whole 32-byte word of `bytes`, in order, and stops at
/// the first error. Bytes after the last whole word are not visited.
fn for_each_word<E>(
    bytes: &Bytes,
    mut f: impl FnMut(&[u8; FIELD_ELEMENT_SIZE]) -> Result<(), E>,
) -> Result<(), E> {
    let mut buf = [0u8; WORDS_PER_READ * FIELD_ELEMENT_SIZE];
    let end = bytes.len() - bytes.len() % FIELD_ELEMENT_SIZE as u32;
    let mut start = 0u32;
    while start < end {
        let stop = end.min(start + buf.len() as u32);
        let chunk = &mut buf[..(stop - start) as usize];
        bytes.slice(start..stop).copy_into_slice(chunk);
        for word in chunk.as_chunks::<FIELD_ELEMENT_SIZE>().0 {
            f(word)?;
        }
        start = stop;
    }
    Ok(())
}

/// Checks the public inputs against the key before anything is computed from
/// them.
///
/// bb takes the inputs as a `bytes32[]`, compares their count with the key's
/// in `verify`, and checks each against the scalar-field modulus while it
/// hashes them. Here both checks are made first, so that the transcript and
/// the delta read inputs that are known to be canonical.
///
/// # Errors
///
/// - [`VerifyError::PublicInputsLength`] when the bytes are not a whole
///   number of 32-byte words, or when their count is not the key's count
///   less the eight limbs of the pairing-point object.
/// - [`VerifyError::NonCanonicalField`] when an input is at or above the
///   scalar-field modulus.
// bb v6.1.0: honk_contract.hpp, verify, generateEtaChallenge; honk_zk_contract.hpp, verify, generateEtaChallenge
pub fn check_public_inputs(public_inputs: &Bytes, vk: &VerificationKey) -> Result<(), VerifyError> {
    let word = FIELD_ELEMENT_SIZE as u32;
    if !public_inputs.len().is_multiple_of(word) {
        return Err(VerifyError::PublicInputsLength);
    }
    // The key loader rejects a count below eight, so the subtraction cannot
    // fail for a key it has loaded.
    let expected = vk
        .num_public_inputs
        .checked_sub(PAIRING_POINTS_SIZE as u64)
        .ok_or(VerifyError::PublicInputsLength)?;
    if u64::from(public_inputs.len() / word) != expected {
        return Err(VerifyError::PublicInputsLength);
    }
    for_each_word(public_inputs, |input| {
        if fr_is_canonical(input) {
            Ok(())
        } else {
            Err(VerifyError::NonCanonicalField)
        }
    })
}

/// The public-input delta: the factor the permutation argument needs so that
/// the grand product accounts for the public inputs.
///
/// It is a quotient of two products with one factor per public input, the
/// circuit's inputs first and the eight limbs of the pairing-point object
/// after them. `offset` is the row of the first public input, which the key
/// stores and the key loader requires to be 5.
///
/// The inputs must have passed [`check_public_inputs`]. An input at or above
/// the scalar-field modulus would be reduced here, while the transcript
/// hashes it as written.
///
/// # Errors
///
/// [`VerifyError::InvertOfZero`] when the denominator is zero.
// bb v6.1.0: honk_contract.hpp, computePublicInputDelta; honk_zk_contract.hpp, computePublicInputDelta
pub fn compute_public_input_delta(
    env: &Env,
    public_inputs: &Bytes,
    pairing_point_object: &[Fr; PAIRING_POINTS_SIZE],
    beta: &Fr,
    gamma: &Fr,
    offset: u64,
) -> Result<Fr, VerifyError> {
    let offset = Fr::from_u64(env, offset);
    let separator = Fr::from_u64(env, PERMUTATION_ARGUMENT_VALUE_SEPARATOR);
    let mut numerator_acc = gamma + beta * (separator + &offset);
    let mut denominator_acc = gamma - beta * (offset + Fr::one(env));

    let mut numerator = Fr::one(env);
    let mut denominator = Fr::one(env);
    let mut absorb = |input: &Fr| {
        numerator = &numerator * (&numerator_acc + input);
        denominator = &denominator * (&denominator_acc + input);
        numerator_acc = &numerator_acc + beta;
        denominator_acc = &denominator_acc - beta;
    };

    for_each_word(public_inputs, |input| {
        absorb(&Fr::from_array(env, input));
        Ok::<(), VerifyError>(())
    })?;
    for limb in pairing_point_object {
        absorb(limb);
    }

    if denominator.is_zero() {
        return Err(VerifyError::InvertOfZero);
    }
    Ok(numerator * denominator.inverse())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// No fixture has more public inputs than one read holds, so the reads
    /// after the first are checked here.
    #[test]
    fn every_word_is_visited_once_and_in_order() {
        let env = Env::default();
        for words in [
            0,
            1,
            WORDS_PER_READ - 1,
            WORDS_PER_READ,
            WORDS_PER_READ + 1,
            70,
        ] {
            let mut bytes = Bytes::new(&env);
            for i in 0..words {
                let mut word = [0u8; FIELD_ELEMENT_SIZE];
                word[31] = i as u8;
                word[0] = 0xa5;
                bytes.extend_from_slice(&word);
            }
            bytes.extend_from_slice(&[0xee; 5]);
            let mut seen = 0usize;
            for_each_word(&bytes, |word| {
                assert_eq!((word[0], word[31]), (0xa5, seen as u8));
                seen += 1;
                Ok::<(), ()>(())
            })
            .unwrap();
            assert_eq!(seen, words);
        }
    }

    #[test]
    fn the_first_error_stops_the_walk() {
        let env = Env::default();
        let bytes = Bytes::from_slice(&env, &[0u8; 70 * FIELD_ELEMENT_SIZE]);
        let mut seen = 0usize;
        let result = for_each_word(&bytes, |_| {
            seen += 1;
            if seen == 40 {
                Err(())
            } else {
                Ok(())
            }
        });
        assert_eq!((result, seen), (Err(()), 40));
    }
}
