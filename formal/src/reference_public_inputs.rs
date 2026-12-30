//! Reference public inputs: develop's (f5b60dd, 0.2.0-beta.1) `check_public_inputs` and
//! `compute_public_input_delta` in `public_inputs.rs`, with every field operation done by
//! crypto-bigint on canonical values.
//!
//! develop's `for` loops over iterators are `while` loops over indices with the same order, for
//! the translation to Lean. Each other change is marked `// differs:`.

use crate::reference::{less, R};
use crate::reference_error::VerifyError;
use crate::reference_transcript::{be_number, Reader, FIELD_ELEMENT_SIZE};
use crate::reference_vk::VerificationKey;
use crypto_bigint::U256;

/// Added to the public-input offset in the numerator of the public-input
/// delta.
pub const PERMUTATION_ARGUMENT_VALUE_SEPARATOR: u64 = 1 << 28;

/// develop `PAIRING_POINTS_SIZE`: the limbs of the pairing-point object.
pub const PAIRING_POINTS_SIZE: usize = 8;

/// develop `check_public_inputs`.
// differs: renamed from `check_public_inputs`, because check.sh reserves `check_*` for claims.
pub fn public_inputs_valid(public_inputs: &[u8], vk: &VerificationKey) -> Result<(), VerifyError> {
    // differs: `%` for develop's `is_multiple_of`.
    let rest = public_inputs.len() % FIELD_ELEMENT_SIZE;
    if rest != 0 {
        return Err(VerifyError::PublicInputsLength);
    }
    // differs: a comparison and `-` for develop's `checked_sub`.
    if vk.num_public_inputs < PAIRING_POINTS_SIZE as u64 {
        return Err(VerifyError::PublicInputsLength);
    }
    let expected = vk.num_public_inputs - PAIRING_POINTS_SIZE as u64;
    let words = public_inputs.len() / FIELD_ELEMENT_SIZE;
    if words as u64 != expected {
        return Err(VerifyError::PublicInputsLength);
    }
    // differs: the loop of develop's `for_each_word`, over one slice. develop copies 32 words at a
    // time out of the host and passes each to a closure. `fr_is_canonical` compares numbers.
    let mut r = Reader { pos: 0 };
    let modulus = R;
    let mut i = 0;
    while i < words {
        if !less(&be_number(&r.word(public_inputs)), &modulus) {
            return Err(VerifyError::NonCanonicalField);
        }
        i += 1;
    }
    Ok(())
}

/// `x` as a library integer. Below r, since `x < 2^64`.
pub fn from_u64(x: u64) -> U256 {
    U256::from_words([x, 0, 0, 0])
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
    public_inputs: &Bytes,
    pairing_point_object: &[U256; PAIRING_POINTS_SIZE],
    beta: &U256,
    gamma: &U256,
    offset: u64,
) -> Result<U256, VerifyError> {
    let offset = U256::from_u64(offset);
    let separator = U256::from_u64(PERMUTATION_ARGUMENT_VALUE_SEPARATOR);
    let mut numerator_acc = gamma + beta * (separator + &offset);
    let mut denominator_acc = gamma - beta * (offset + U256::one());

    let mut numerator = U256::one();
    let mut denominator = U256::one();
    let mut absorb = |input: &U256| {
        numerator = &numerator * (&numerator_acc + input);
        denominator = &denominator * (&denominator_acc + input);
        numerator_acc = &numerator_acc + beta;
        denominator_acc = &denominator_acc - beta;
    };

    for_each_word(public_inputs, |input| {
        absorb(&U256::from_array(input));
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
