//! Reference public inputs: develop's (f5b60dd, 0.2.0-beta.1) `check_public_inputs` and
//! `compute_public_input_delta` in `public_inputs.rs`, with every field operation done by
//! crypto-bigint on canonical values.
//!
//! develop's `for` loops over iterators are `while` loops over indices with the same order, for
//! the translation to Lean. Each other change is marked `// differs:`.

use crypto_bigint::U256;

/// Limbs of the pairing-point object: two G1 points, each coordinate split
/// into a low limb of 136 bits and a high limb of 120 bits.
pub const PAIRING_POINTS_SIZE: usize = 8;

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

/// `x` as a library integer. Below r, since `x < 2^64`.
pub fn from_u64(x: u64) -> U256 {
    U256::from_words([x, 0, 0, 0])
}
