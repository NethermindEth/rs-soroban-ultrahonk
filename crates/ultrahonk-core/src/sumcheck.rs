//! Sumcheck verification without inversions: the round checks, the interpolation of each
//! round univariate at its challenge, and the final relation check.

use crate::{
    field::{Element, Fr, Plain},
    relations::accumulate_relation_evaluations,
    types::{
        Transcript, CONST_PROOF_SIZE_LOG_N, NUMBER_OF_ENTITIES, ZK_BATCHED_RELATION_PARTIAL_LENGTH,
    },
    CheckError,
};

/// `0` to `8`, the domain points.
const POINTS: [Fr; ZK_BATCHED_RELATION_PARTIAL_LENGTH] = [
    Fr::from_u64_const(0),
    Fr::from_u64_const(1),
    Fr::from_u64_const(2),
    Fr::from_u64_const(3),
    Fr::from_u64_const(4),
    Fr::from_u64_const(5),
    Fr::from_u64_const(6),
    Fr::from_u64_const(7),
    Fr::from_u64_const(8),
];
/// `p (7 - p)` for `p = 1, 2, 3`.
const PAIR_OFFSETS: [Fr; 3] = [
    Fr::from_u64_const(6),
    Fr::from_u64_const(10),
    Fr::from_u64_const(12),
];
/// `-j^2` for `j = 1, 2, 3, 4`.
const MINUS_SQUARES: [Fr; 4] = [
    Fr::from_i64_const(-1),
    Fr::from_i64_const(-4),
    Fr::from_i64_const(-9),
    Fr::from_i64_const(-16),
];
/// `1 / 7!`.
const INV_FACTORIAL_7: Fr =
    Fr::from_be_hex(b"2c3bfe5cebd0a9eb9f14f4f497651d85825c8d784b1a041a52513d139215f160");
/// `1 / 8!`.
const INV_FACTORIAL_8: Fr =
    Fr::from_be_hex(b"05877fcb9d7a153d73e29e9e92eca3b0b04b91af096340834a4a27a27242be2c");

/// A sumcheck round univariate of either flavour. A non-ZK row leaves the last entry unread.
pub type Row = [Plain; ZK_BATCHED_RELATION_PARTIAL_LENGTH];

// bb v6.1.0: honk_contract.hpp, checkSum
#[inline(always)]
fn check_sum(round_univariate: &Row, round_target: &Plain) -> bool {
    let total_sum = &round_univariate[0] + &round_univariate[1];
    total_sum == *round_target
}

/// `y[7 - p] (u - p) - y[p] (u - 7 + p)`.
#[inline(always)]
fn pair_7(y: &Row, u: &Fr, p: usize) -> Plain {
    // Two differences: 2r * 6r + 2r * 6r = 24 r^2.
    Plain::mul_add(
        &y[7 - p],
        &u.sub_lazy(&POINTS[p]),
        &y[p],
        &POINTS[7 - p].sub_lazy(u),
    )
}

/// The value at `u` of the polynomial of degree 7 that takes the value `y[i]` at `i = 0..8`,
/// or `None` when `u` is one of these points, where bb's inversion of zero fails. `y[8]` is
/// not read.
///
/// With `v = u (u - 7)`, `(u - p)(u - 7 + p) = v + p (7 - p) = Q_p`, so
/// `7! P(u) = Q_2 Q_3 (E_0 Q_1 - 7 E_1 Q_0) + 7 Q_0 Q_1 (3 E_2 Q_3 - 5 E_3 Q_2)` with
/// `E_p = y[7 - p] (u - p) - y[p] (u - 7 + p)`.
// bb v6.1.0: honk_contract.hpp, computeNextTargetSum
#[inline(always)]
pub fn next_target_sum(y: &Row, u: &Fr) -> Option<Plain> {
    let v = u * &u.sub_lazy(&POINTS[7]);
    let q1 = v.add_lazy(&PAIR_OFFSETS[0]);
    let q2 = v.add_lazy(&PAIR_OFFSETS[1]);
    let q3 = v.add_lazy(&PAIR_OFFSETS[2]);
    let q01 = &v * &q1;
    let q23 = &q2 * &q3;
    if q01.is_zero() || q23.is_zero() {
        return None;
    }
    // Scaled bounds, 2 * (|ka| * BOUND_b + |kc| * BOUND_d): Sum and Fr, 2 * (4 + 7 * 2) = 36.
    let s01 = Plain::mul_add_scaled::<1, -7, _, _>(&pair_7(y, u, 0), &q1, &pair_7(y, u, 1), &v);
    // Two sums: 2 * (3 * 4 + 5 * 4) = 64.
    let s23 = Plain::mul_add_scaled::<3, -5, _, _>(&pair_7(y, u, 2), &q3, &pair_7(y, u, 3), &q2);
    // Two reduced factors: 2 * (2 + 7 * 2) = 32.
    Some(Plain::mul_add_scaled::<1, 7, _, _>(&s01, &q23, &s23, &q01) * &INV_FACTORIAL_7)
}

/// `y[4 + j] (w + j) + y[4 - j] (w - j)`.
#[inline(always)]
fn pair_8(y: &Row, w: &Fr, j: usize) -> Plain {
    // A sum and a difference: 2r * 4r + 2r * 6r = 20 r^2.
    Plain::mul_add(
        &y[4 + j],
        &w.add_lazy(&POINTS[j]),
        &y[4 - j],
        &w.sub_lazy(&POINTS[j]),
    )
}

/// The value at `u` of the polynomial of degree 8 that takes the value `y[i]` at `i = 0..9`,
/// or `None` when `u` is one of these points, where bb's inversion of zero fails.
///
/// With `w = u - 4` and `v = w^2`, `(w - j)(w + j) = v - j^2 = Q_j`, so
/// `8! P(u) = w (28 Q_3 Q_4 (E_2 Q_1 - 2 E_1 Q_2) + Q_1 Q_2 (E_4 Q_3 - 8 E_3 Q_4))
/// + 70 y[4] Q_1 Q_2 Q_3 Q_4` with `E_j = y[4 + j] (w + j) + y[4 - j] (w - j)`.
// bb v6.1.0: honk_zk_contract.hpp, computeNextTargetSum
#[inline(always)]
pub fn next_target_sum_zk(y: &Row, u: &Fr) -> Option<Plain> {
    let w = u - &POINTS[4];
    let v = w.square();
    let q1 = v.add_lazy(&MINUS_SQUARES[0]);
    let q2 = v.add_lazy(&MINUS_SQUARES[1]);
    let q3 = v.add_lazy(&MINUS_SQUARES[2]);
    let q4 = v.add_lazy(&MINUS_SQUARES[3]);
    let q12 = &q1 * &q2;
    let q34 = &q3 * &q4;
    let all = &q12 * &q34;
    if w.is_zero() || all.is_zero() {
        return None;
    }
    // Scaled bounds, 2 * (|ka| * BOUND_b + |kc| * BOUND_d): two sums, 2 * (2 * 4 + 4) = 24.
    let s12 = Plain::mul_add_scaled::<-2, 1, _, _>(&pair_8(y, &w, 1), &q2, &pair_8(y, &w, 2), &q1);
    // Two sums: 2 * (8 * 4 + 4) = 72.
    let s34 = Plain::mul_add_scaled::<-8, 1, _, _>(&pair_8(y, &w, 3), &q4, &pair_8(y, &w, 4), &q3);
    // Two reduced factors: 2 * (28 * 2 + 2) = 116.
    let odd = Plain::mul_add_scaled::<28, 1, _, _>(&s12, &q34, &s34, &q12);
    let centre = &y[4] + &y[4];
    // Two reduced factors: 2 * (2 + 35 * 2) = 144.
    Some(Plain::mul_add_scaled::<1, 35, _, _>(&odd, &w, &centre, &all) * &INV_FACTORIAL_8)
}

/// `pow * (1 + round_challenge * (gate_challenge - 1))`.
// bb v6.1.0: honk_contract.hpp, partiallyEvaluatePOW
#[inline(always)]
pub fn partially_evaluate_pow(gate_challenge: &Fr, pow: Fr, round_challenge: &Fr) -> Fr {
    let one = Fr::ONE;
    pow * (&one + &(round_challenge * &(gate_challenge - &one)))
}

/// The round checks: the round target after the last round, and the pow evaluation.
///
/// `ZK` selects the ZK interpolation. `log_n` must be at most [`CONST_PROOF_SIZE_LOG_N`].
fn rounds<const ZK: bool>(
    log_n: usize,
    univariates: &[Row; CONST_PROOF_SIZE_LOG_N],
    u_challenges: &[Fr; CONST_PROOF_SIZE_LOG_N],
    gate_challenges: &[Fr; CONST_PROOF_SIZE_LOG_N],
    initial_target: Plain,
) -> Result<(Plain, Fr), CheckError> {
    let mut round_target = initial_target;
    let mut pow = Fr::ONE;
    let mut round = 0;
    while round < log_n {
        let row = &univariates[round];
        let u = &u_challenges[round];
        if !check_sum(row, &round_target) {
            return Err(CheckError::SumcheckFailed);
        }
        let next = if ZK {
            next_target_sum_zk(row, u)
        } else {
            next_target_sum(row, u)
        };
        round_target = match next {
            Some(target) => target,
            None => return Err(CheckError::SumcheckFailed),
        };
        pow = partially_evaluate_pow(&gate_challenges[round], pow, u);
        round += 1;
    }
    Ok((round_target, pow))
}

/// `(1 - u_2) (1 - u_3) ... (1 - u_(log_n - 1))`; one for `log_n <= 2`.
fn row_disabling_product(u_challenges: &[Fr; CONST_PROOF_SIZE_LOG_N], log_n: usize) -> Fr {
    let one = Fr::ONE;
    let mut evaluation = Fr::ONE;
    let mut i = 2;
    while i < log_n {
        evaluation = evaluation * (&one - &u_challenges[i]);
        i += 1;
    }
    evaluation
}

/// The sumcheck up to the relations: the `log_n` range check, the initial round target and
/// every round check. Returns the last round target and the pow evaluation.
///
/// The proof is ZK when `libra_challenge` is `Some`; only then is `libra_sum` read. Rows past
/// `log_n` are not read.
///
/// # Errors
///
/// [`CheckError::SumcheckFailed`] when `log_n` is outside `1..=CONST_PROOF_SIZE_LOG_N`, when a
/// round check fails, or when a challenge is a domain point.
#[inline(always)]
pub fn verify_rounds(
    log_n: usize,
    univariates: &[Row; CONST_PROOF_SIZE_LOG_N],
    u_challenges: &[Fr; CONST_PROOF_SIZE_LOG_N],
    gate_challenges: &[Fr; CONST_PROOF_SIZE_LOG_N],
    libra_sum: &Plain,
    libra_challenge: &Option<Fr>,
) -> Result<(Plain, Fr), CheckError> {
    if log_n == 0 || log_n > CONST_PROOF_SIZE_LOG_N {
        return Err(CheckError::SumcheckFailed);
    }
    // The univariates and the Libra sum are Plain, so the round targets are too.
    let initial_target = match libra_challenge {
        Some(libra_challenge) => libra_sum * libra_challenge,
        None => Plain::ZERO,
    };
    if libra_challenge.is_some() {
        rounds::<true>(
            log_n,
            univariates,
            u_challenges,
            gate_challenges,
            initial_target,
        )
    } else {
        rounds::<false>(
            log_n,
            univariates,
            u_challenges,
            gate_challenges,
            initial_target,
        )
    }
}

/// The final relation check: the relation sum, with the Libra adjustment for ZK, equals the
/// last round target.
///
/// The proof is ZK when `libra_challenge` is `Some`; only then is `libra_evaluation` read.
///
/// # Errors
///
/// [`CheckError::SumcheckFailed`] when the check fails.
#[inline(always)]
pub fn verify_final(
    log_n: usize,
    u_challenges: &[Fr; CONST_PROOF_SIZE_LOG_N],
    round_target: &Plain,
    relation_sum: Fr,
    libra_evaluation: &Fr,
    libra_challenge: &Option<Fr>,
) -> Result<(), CheckError> {
    let mut grand_honk_relation_sum = relation_sum;
    if let Some(libra_challenge) = libra_challenge {
        let evaluation = row_disabling_product(u_challenges, log_n);
        grand_honk_relation_sum = grand_honk_relation_sum * (&Fr::ONE - &evaluation)
            + &(libra_evaluation * libra_challenge);
    }

    if grand_honk_relation_sum.to_plain() == *round_target {
        Ok(())
    } else {
        Err(CheckError::SumcheckFailed)
    }
}

/// Verifies the sumcheck of a proof of `2^log_n` rows: every round check, then the final
/// relation check.
///
/// The proof is ZK when `tp.libra_challenge` is `Some`; only then are `libra_sum` and
/// `libra_evaluation` read. Rows past `log_n` are not read.
///
/// # Errors
///
/// [`CheckError::SumcheckFailed`] when `log_n` is outside `1..=CONST_PROOF_SIZE_LOG_N`, when a
/// round check fails, when a challenge is a domain point, or when the final check fails.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, verifySumcheck
pub fn verify_sumcheck(
    log_n: usize,
    univariates: &[Row; CONST_PROOF_SIZE_LOG_N],
    evaluations: &[Fr; NUMBER_OF_ENTITIES],
    libra_sum: &Plain,
    libra_evaluation: &Fr,
    tp: &Transcript,
) -> Result<(), CheckError> {
    let (round_target, pow) = verify_rounds(
        log_n,
        univariates,
        &tp.sumcheck_u_challenges,
        &tp.gate_challenges,
        libra_sum,
        &tp.libra_challenge,
    )?;
    let relation_sum =
        accumulate_relation_evaluations(evaluations, &tp.rel_params, &tp.alphas, &pow);
    verify_final(
        log_n,
        &tp.sumcheck_u_challenges,
        &round_target,
        relation_sum,
        libra_evaluation,
        &tp.libra_challenge,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interpolation_constants_hold() {
        let fr = Fr::from_u64;
        assert_eq!(&INV_FACTORIAL_7 * &fr(5040), Fr::ONE);
        assert_eq!(&INV_FACTORIAL_8 * &fr(40320), Fr::ONE);
        for (p, offset) in (1..).zip(&PAIR_OFFSETS) {
            assert_eq!(*offset, fr(p * (7 - p)), "p = {p}");
        }
        for (j, minus_square) in (1..).zip(&MINUS_SQUARES) {
            assert_eq!(minus_square + &fr(j * j), Fr::ZERO, "j = {j}");
        }
        for (i, point) in POINTS.iter().enumerate() {
            assert_eq!(*point, fr(i as u64));
        }
    }
}
