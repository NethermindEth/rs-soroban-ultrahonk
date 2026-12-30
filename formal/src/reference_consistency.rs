//! Reference consistency check: develop's (f5b60dd, 0.2.0-beta.1) `check_evals_consistency` in
//! `shplemini.rs`, with every field operation done by crypto-bigint on canonical values.
//!
//! develop's `for` loops over iterators are `while` loops over indices with the same order, for
//! the translation to Lean. Each other change is marked `// differs:`.

use crate::reference::{add_mod, mul_mod, sub_mod};
use crate::reference_error::VerifyError;
use crate::reference_shplemini::batch_inverse;
use crate::reference_sumcheck::{inverse, is_zero, CONST_PROOF_SIZE_LOG_N};
use crate::reference_transcript::LIBRA_EVALUATIONS;
use crypto_bigint::U256;

/// The size of the Libra subgroup.
pub const SUBGROUP_SIZE: usize = 256;
/// The Lagrange coefficients of one round.
pub const LIBRA_UNIVARIATES_LENGTH: usize = 9;

/// develop `SUBGROUP_GENERATOR_INVERSE`.
// differs: 64-bit words, least significant first, for develop's big-endian bytes.
pub const GENERATOR_INVERSE: U256 = U256::from_words([
    0x692c_553d_0329_f5d6,
    0xa54c_f8c6_8712_848a,
    0x6475_1ad9_38e2_b5e6,
    0x204b_d327_7422_fad3,
]);

/// develop `gemini_r.pow(SUBGROUP_SIZE as u64)`: `x^256 mod r`.
// differs: eight squarings; develop asks the host.
pub fn pow_subgroup_size(x: &U256) -> U256 {
    let mut p = *x;
    let mut s = 0;
    while s < 8 {
        p = mul_mod(&p, &p);
        s += 1;
    }
    p
}

/// develop `check_evals_consistency`.
// differs: renamed, because check.sh reserves `check_*` for claims.
pub fn evals_consistency(
    libra_poly_evals: &[U256; LIBRA_EVALUATIONS],
    gemini_r: &U256,
    u_challenges: &[U256; CONST_PROOF_SIZE_LOG_N],
    libra_eval: &U256,
    log_n: usize,
) -> Result<(), VerifyError> {
    let one = U256::from_u32(1);
    let vanishing_poly_eval = sub_mod(&pow_subgroup_size(gemini_r), &one);
    if is_zero(&vanishing_poly_eval) {
        return Err(VerifyError::GeminiChallengeInSubgroup);
    }

    let mut challenge_poly_lagrange = [U256::ZERO; SUBGROUP_SIZE];
    challenge_poly_lagrange[0] = one;
    // differs: chunk `k` of develop's `[1..].as_chunks_mut()` starts at `1 + 9 * k`. The bound of
    // 25 is the end of develop's `zip(u_challenges)`.
    let mut k = 0;
    while k < log_n && k < CONST_PROOF_SIZE_LOG_N {
        let chunk = 1 + LIBRA_UNIVARIATES_LENGTH * k;
        challenge_poly_lagrange[chunk] = one;
        let mut idx = 1;
        while idx < LIBRA_UNIVARIATES_LENGTH {
            challenge_poly_lagrange[chunk + idx] =
                mul_mod(&challenge_poly_lagrange[chunk + idx - 1], &u_challenges[k]);
            idx += 1;
        }
        k += 1;
    }

    let generator_inverse = GENERATOR_INVERSE;
    let mut root_power = one;
    let mut denominators = [U256::ZERO; SUBGROUP_SIZE];
    let mut i = 0;
    while i < SUBGROUP_SIZE {
        denominators[i] = sub_mod(&mul_mod(&root_power, gemini_r), &one);
        root_power = mul_mod(&root_power, &generator_inverse);
        i += 1;
    }
    let mut inverted = [U256::ZERO; SUBGROUP_SIZE];
    if !batch_inverse(&denominators, &mut inverted, SUBGROUP_SIZE) {
        return Err(VerifyError::ConsistencyCheckFailed);
    }
    let mut challenge_poly_eval = U256::ZERO;
    let mut i = 0;
    while i < SUBGROUP_SIZE {
        challenge_poly_eval = add_mod(
            &challenge_poly_eval,
            &mul_mod(&challenge_poly_lagrange[i], &inverted[i]),
        );
        i += 1;
    }

    let numerator = mul_mod(
        &vanishing_poly_eval,
        &inverse(&U256::from_u32(SUBGROUP_SIZE as u32)),
    );
    let challenge_poly_eval = mul_mod(&challenge_poly_eval, &numerator);
    let lagrange_first = mul_mod(&inverted[0], &numerator);
    let lagrange_last = mul_mod(&inverted[SUBGROUP_SIZE - 1], &numerator);

    let diff = mul_mod(&lagrange_first, &libra_poly_evals[2]);
    let diff = add_mod(
        &diff,
        &mul_mod(
            &sub_mod(gemini_r, &generator_inverse),
            &sub_mod(
                &sub_mod(&libra_poly_evals[1], &libra_poly_evals[2]),
                &mul_mod(&libra_poly_evals[0], &challenge_poly_eval),
            ),
        ),
    );
    let diff = sub_mod(
        &add_mod(
            &diff,
            &mul_mod(&lagrange_last, &sub_mod(&libra_poly_evals[2], libra_eval)),
        ),
        &mul_mod(&vanishing_poly_eval, &libra_poly_evals[3]),
    );
    if !is_zero(&diff) {
        return Err(VerifyError::ConsistencyCheckFailed);
    }
    Ok(())
}
