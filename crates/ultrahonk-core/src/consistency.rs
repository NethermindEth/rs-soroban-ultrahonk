//! The consistency check of a ZK proof's Libra evaluations, without inversions.

use crate::{
    field::{Element, Fr},
    types::{CONST_PROOF_SIZE_LOG_N, LIBRA_EVALUATIONS, LIBRA_UNIVARIATES_LENGTH, SUBGROUP_SIZE},
    CheckError,
};

/// The generator `g` of the Libra subgroup, big-endian.
// bb v6.1.0: honk_zk_contract.hpp, SUBGROUP_GENERATOR
pub const SUBGROUP_GENERATOR: [u8; 32] = [
    0x07, 0xb0, 0xc5, 0x61, 0xa6, 0x14, 0x84, 0x04, 0xf0, 0x86, 0x20, 0x4a, 0x9f, 0x36, 0xff, 0xb0,
    0x61, 0x79, 0x42, 0x54, 0x67, 0x50, 0xf2, 0x30, 0xc8, 0x93, 0x61, 0x91, 0x74, 0xa5, 0x7a, 0x76,
];
/// `g^-1`, big-endian.
// bb v6.1.0: honk_zk_contract.hpp, SUBGROUP_GENERATOR_INVERSE
pub const SUBGROUP_GENERATOR_INVERSE: [u8; 32] = [
    0x20, 0x4b, 0xd3, 0x27, 0x74, 0x22, 0xfa, 0xd3, 0x64, 0x75, 0x1a, 0xd9, 0x38, 0xe2, 0xb5, 0xe6,
    0xa5, 0x4c, 0xf8, 0xc6, 0x87, 0x12, 0x84, 0x8a, 0x69, 0x2c, 0x55, 0x3d, 0x03, 0x29, 0xf5, 0xd6,
];
/// `g`.
pub const GENERATOR: Fr = Fr::from_be_array(&SUBGROUP_GENERATOR);
/// `g^-1`.
pub const GENERATOR_INVERSE: Fr = Fr::from_be_array(&SUBGROUP_GENERATOR_INVERSE);
const SUBGROUP_SIZE_FR: Fr = Fr::from_u64_const(SUBGROUP_SIZE as u64);

/// The sum of `u_k^j / d_(1 + 9k + j)` over the rounds `k < log_n` and `j < 9`, as a fraction
/// `(num, den)`, with `d_i = g^-i * r - 1` and `den` the product of every such `d_i`.
fn challenge_sum(
    gemini_r: &Fr,
    u_challenges: &[Fr; CONST_PROOF_SIZE_LOG_N],
    log_n: usize,
) -> (Fr, Fr) {
    let mut root_r = gemini_r.clone();
    let mut num = Fr::ZERO;
    let mut den = Fr::ONE;
    let one = Fr::ONE;
    let mut k = 0;
    while k < log_n {
        let u = &u_challenges[k];
        let mut coefficient = Fr::ONE;
        let mut j = 0;
        while j < LIBRA_UNIVARIATES_LENGTH {
            if j > 0 {
                coefficient = coefficient * u;
            }
            root_r = root_r * &GENERATOR_INVERSE;
            let d = root_r.sub_lazy(&one);
            num = Fr::mul_add(&num, &d, &coefficient, &den);
            den = den * &d;
            j += 1;
        }
        k += 1;
    }
    (num, den)
}

/// Checks bb's identity between the Libra evaluations, multiplied through by `256 * D * d_255`,
/// with `d_i = g^-i * r - 1` and `D` the product of `d_i` over all indices `1..=9 * log_n`,
/// including those whose Lagrange coefficient is zero. `d_i = 0` gives `r^256 = 1`, which the
/// vanishing check rejects, so the factor is non-zero and the scaled identity holds exactly when
/// bb's does.
///
/// `log_n` must be at most [`CONST_PROOF_SIZE_LOG_N`]; otherwise this panics.
///
/// # Errors
///
/// [`CheckError::GeminiChallengeInSubgroup`] when `gemini_r^256 = 1`, and
/// [`CheckError::ConsistencyCheckFailed`] when the identity does not hold.
// bb v6.1.0: honk_zk_contract.hpp, checkEvalsConsistency
pub fn check_evals_consistency(
    libra_poly_evals: &[Fr; LIBRA_EVALUATIONS],
    gemini_r: &Fr,
    u_challenges: &[Fr; CONST_PROOF_SIZE_LOG_N],
    libra_eval: &Fr,
    log_n: usize,
) -> Result<(), CheckError> {
    let one = Fr::ONE;
    let vanishing_poly_eval = gemini_r.pow(SUBGROUP_SIZE as u64) - &one;
    if vanishing_poly_eval.is_zero() {
        return Err(CheckError::GeminiChallengeInSubgroup);
    }

    let (num, den) = challenge_sum(gemini_r, u_challenges, log_n);
    let d_first = gemini_r.sub_lazy(&one);
    let d_last = (gemini_r * &GENERATOR).sub_lazy(&one);
    // Index 0 has coefficient 1: the full sum is `(num * d_0 + den) / (den * d_0)`.
    let challenge_num = &num * &d_first + &den;
    let challenge_den = &den * &d_first;

    let e0 = &libra_poly_evals[0];
    let e1 = &libra_poly_evals[1];
    let e2 = &libra_poly_evals[2];
    let e3 = &libra_poly_evals[3];
    let z = &vanishing_poly_eval;
    let first_and_last = z * &(e2 * &(&den * &d_last) + &((e2 - libra_eval) * &challenge_den));
    let middle = (gemini_r - &GENERATOR_INVERSE)
        * &(SUBGROUP_SIZE_FR * &((e1 - e2) * &challenge_den) - &(e0 * &(z * &challenge_num)));
    let vanishing_term = SUBGROUP_SIZE_FR * &(z * &(e3 * &challenge_den));
    let diff = first_and_last + &((middle - &vanishing_term) * &d_last);
    if diff.is_zero() {
        Ok(())
    } else {
        Err(CheckError::ConsistencyCheckFailed)
    }
}
