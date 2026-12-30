//! Reference public inputs: develop's (f5b60dd, 0.2.0-beta.1) `check_public_inputs` and
//! `compute_public_input_delta` in `public_inputs.rs`, with every field operation done by
//! crypto-bigint on canonical values.
//!
//! develop's `for` loops over iterators are `while` loops over indices with the same order, for
//! the translation to Lean. Each other change is marked `// differs:`.

use crate::reference::{add_mod, less, mul_mod, sub_mod, R};
use crate::reference_error::VerifyError;
use crate::reference_sumcheck::{inverse, is_zero};
use crate::reference_transcript::{be_number, decode, Reader, FIELD_ELEMENT_SIZE};
use crate::reference_vk::VerificationKey;
use crypto_bigint::U256;

/// develop `PERMUTATION_ARGUMENT_VALUE_SEPARATOR`.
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

/// The running values of develop's loop: both products and both factor offsets.
pub struct Products {
    pub numerator: U256,
    pub denominator: U256,
    pub numerator_acc: U256,
    pub denominator_acc: U256,
}

/// develop's `absorb` closure: one factor per product, then both offsets move by `beta`.
/// Every value must be below r.
// differs: a function from the old values to the new; Aeneas translates no closure.
pub fn absorb(p: Products, beta: &U256, input: &U256) -> Products {
    Products {
        numerator: mul_mod(&p.numerator, &add_mod(&p.numerator_acc, input)),
        denominator: mul_mod(&p.denominator, &add_mod(&p.denominator_acc, input)),
        numerator_acc: add_mod(&p.numerator_acc, beta),
        denominator_acc: sub_mod(&p.denominator_acc, beta),
    }
}

/// develop's two products: one factor for each input word, in order, then one for each limb
/// of the pairing-point object. `beta`, `gamma` and each limb must be below r.
// differs: a function of its own. The inputs are words; develop reads them with `for_each_word`.
pub fn products(
    public_inputs: &[[u8; 32]],
    pairing_point_object: &[U256; PAIRING_POINTS_SIZE],
    beta: &U256,
    gamma: &U256,
    offset: u64,
) -> Products {
    let one = U256::from_u32(1);
    let offset = from_u64(offset);
    let separator = from_u64(PERMUTATION_ARGUMENT_VALUE_SEPARATOR);
    let mut p = Products {
        numerator: one,
        denominator: one,
        numerator_acc: add_mod(gamma, &mul_mod(beta, &add_mod(&separator, &offset))),
        denominator_acc: sub_mod(gamma, &mul_mod(beta, &add_mod(&offset, &one))),
    };
    let mut i = 0;
    while i < public_inputs.len() {
        p = absorb(p, beta, &decode(&public_inputs[i]));
        i += 1;
    }
    let mut j = 0;
    while j < PAIRING_POINTS_SIZE {
        p = absorb(p, beta, &pairing_point_object[j]);
        j += 1;
    }
    p
}

/// develop `compute_public_input_delta`. `beta`, `gamma` and each limb must be below r.
pub fn compute_public_input_delta(
    public_inputs: &[[u8; 32]],
    pairing_point_object: &[U256; PAIRING_POINTS_SIZE],
    beta: &U256,
    gamma: &U256,
    offset: u64,
) -> Result<U256, VerifyError> {
    let p = products(public_inputs, pairing_point_object, beta, gamma, offset);
    if is_zero(&p.denominator) {
        return Err(VerifyError::InvertOfZero);
    }
    Ok(mul_mod(&p.numerator, &inverse(&p.denominator)))
}
