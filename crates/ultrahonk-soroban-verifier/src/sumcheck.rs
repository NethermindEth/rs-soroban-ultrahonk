use core::array;

use crate::{
    field::Fr,
    relations::accumulate_relation_evaluations,
    types::{
        Proof, Transcript, VerificationKey, BATCHED_RELATION_PARTIAL_LENGTH,
        CONST_PROOF_SIZE_LOG_N, ZK_BATCHED_RELATION_PARTIAL_LENGTH,
    },
    verifier::VerifyError,
};
use soroban_sdk::Env;

struct Interpolation<const N: usize> {
    points: [Fr; N],
    binomials: [Fr; N],
    scale: Fr,
}

impl<const N: usize> Interpolation<N> {
    fn new(env: &Env, scale: Fr) -> Self {
        let mut binomial = 1u64;
        let binomials = array::from_fn(|k| {
            let magnitude = Fr::from_u64(env, binomial);
            binomial = binomial * (N - 1 - k) as u64 / (k + 1) as u64;
            if k.is_multiple_of(2) {
                magnitude
            } else {
                -magnitude
            }
        });
        Self {
            points: array::from_fn(|k| Fr::from_u64(env, k as u64)),
            binomials,
            scale,
        }
    }
}

enum RoundInterpolation {
    NonZk(Interpolation<BATCHED_RELATION_PARTIAL_LENGTH>),
    Zk(Interpolation<ZK_BATCHED_RELATION_PARTIAL_LENGTH>),
}

// bb v6.1.0: honk_contract.hpp, checkSum
#[inline(always)]
fn check_sum(
    round_univariate: &[Fr; ZK_BATCHED_RELATION_PARTIAL_LENGTH],
    round_target: &Fr,
) -> bool {
    let total_sum = &round_univariate[0] + &round_univariate[1];
    total_sum == *round_target
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, computeNextTargetSum
#[inline(always)]
fn compute_next_target_sum<const N: usize>(
    round_univariate: &[Fr; N],
    round_challenge: &Fr,
    interpolation: &Interpolation<N>,
) -> Result<Fr, VerifyError> {
    let Interpolation {
        points,
        binomials,
        scale,
    } = interpolation;
    let last = N - 1;
    let mut acc = round_univariate[0].clone();
    let mut prefix = round_challenge.clone();
    for k in 1..last {
        let diff = round_challenge - &points[k];
        acc = acc * &diff + &binomials[k] * &round_univariate[k] * &prefix;
        prefix = prefix * &diff;
    }
    let diff = round_challenge - &points[last];
    // bb reverts at a domain point; without this check the result would be the value there.
    if prefix.is_zero() || diff.is_zero() {
        return Err(VerifyError::SumcheckFailed);
    }
    let acc = acc * &diff;
    let term = &round_univariate[last] * &prefix;
    let acc = if last.is_multiple_of(2) {
        acc + term
    } else {
        acc - term
    };
    Ok(acc * scale)
}

// bb v6.1.0: honk_contract.hpp, partiallyEvaluatePOW
#[inline(always)]
fn partially_evaluate_pow(
    one: &Fr,
    gate_challenge: &Fr,
    pow_partial_evaluation: Fr,
    round_challenge: &Fr,
) -> Fr {
    pow_partial_evaluation * (one + round_challenge * (gate_challenge - one))
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, verifySumcheck
pub(crate) fn verify_sumcheck(
    env: &Env,
    proof: &Proof,
    tp: &Transcript,
    vk: &VerificationKey,
) -> Result<(), VerifyError> {
    let log_n = usize::try_from(vk.log_circuit_size).map_err(|_| VerifyError::SumcheckFailed)?;
    if !(1..=CONST_PROOF_SIZE_LOG_N).contains(&log_n) {
        return Err(VerifyError::SumcheckFailed);
    }
    let zk = match (&proof.zk, &tp.libra_challenge) {
        (None, None) => None,
        (Some(zk), Some(libra_challenge)) => Some((zk, libra_challenge)),
        _ => return Err(VerifyError::SumcheckFailed),
    };
    let one = Fr::one(env);
    let interpolation = match zk {
        None => RoundInterpolation::NonZk(Interpolation::new(env, Fr::neg_inv_5040(env))),
        Some(_) => RoundInterpolation::Zk(Interpolation::new(env, Fr::inv_40320(env))),
    };
    let mut round_target = match zk {
        Some((zk, libra_challenge)) => libra_challenge * &zk.libra_sum,
        None => Fr::zero(env),
    };
    let mut pow_partial_evaluation = one.clone();

    for ((row, u), gate) in proof
        .sumcheck_univariates
        .iter()
        .zip(&tp.sumcheck_u_challenges)
        .zip(&tp.gate_challenges)
        .take(log_n)
    {
        if !check_sum(row, &round_target) {
            return Err(VerifyError::SumcheckFailed);
        }
        round_target = match &interpolation {
            RoundInterpolation::NonZk(interpolation) => {
                let row = row.first_chunk().ok_or(VerifyError::SumcheckFailed)?;
                compute_next_target_sum(row, u, interpolation)?
            }
            RoundInterpolation::Zk(interpolation) => {
                compute_next_target_sum(row, u, interpolation)?
            }
        };
        pow_partial_evaluation = partially_evaluate_pow(&one, gate, pow_partial_evaluation, u);
    }

    let mut grand_honk_relation_sum = accumulate_relation_evaluations(
        env,
        &proof.sumcheck_evaluations,
        &tp.rel_params,
        &tp.alphas,
        pow_partial_evaluation,
    );
    if let Some((zk, libra_challenge)) = zk {
        let mut evaluation = one.clone();
        for u in tp.sumcheck_u_challenges.iter().take(log_n).skip(2) {
            evaluation = evaluation * (&one - u);
        }
        grand_honk_relation_sum =
            grand_honk_relation_sum * (&one - &evaluation) + &zk.libra_evaluation * libra_challenge;
    }

    if grand_honk_relation_sum == round_target {
        Ok(())
    } else {
        Err(VerifyError::SumcheckFailed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        test_support::{reference_inputs, zero_inputs},
        types::{Wire, Word},
        Flavour,
    };
    use ultrahonk_test_utils::{circuits, Fixture, Flavour as FixtureFlavour};

    fn non_zk_interpolation(env: &Env) -> Interpolation<BATCHED_RELATION_PARTIAL_LENGTH> {
        Interpolation::new(env, Fr::neg_inv_5040(env))
    }

    fn zk_interpolation(env: &Env) -> Interpolation<ZK_BATCHED_RELATION_PARTIAL_LENGTH> {
        Interpolation::new(env, Fr::inv_40320(env))
    }

    fn full_width_row<const N: usize>(env: &Env) -> [Fr; N] {
        array::from_fn(|i| Fr::from_u64(env, 3 + i as u64).pow(200))
    }

    fn lagrange(env: &Env, values: &[Fr], u: &Fr) -> Fr {
        let point = |i: usize| Fr::from_u64(env, i as u64);
        let mut sum = Fr::zero(env);
        for (k, value) in values.iter().enumerate() {
            let mut term = value.clone();
            for j in (0..values.len()).filter(|&j| j != k) {
                term = term * (u - point(j)) * (point(k) - point(j)).inverse();
            }
            sum = sum + term;
        }
        sum
    }

    #[test]
    fn every_domain_point_is_rejected() {
        fn check<const N: usize>(env: &Env, interpolation: &Interpolation<N>) {
            for u in 0..N as u64 {
                assert_eq!(
                    compute_next_target_sum(
                        &full_width_row(env),
                        &Fr::from_u64(env, u),
                        interpolation
                    ),
                    Err(VerifyError::SumcheckFailed),
                    "{N} values, u = {u}"
                );
            }
        }
        let env = Env::default();
        check(&env, &non_zk_interpolation(&env));
        check(&env, &zk_interpolation(&env));
    }

    fn assert_interpolates<const N: usize>(env: &Env, interpolation: &Interpolation<N>, u: &Fr) {
        let row = full_width_row(env);
        assert_eq!(
            compute_next_target_sum(&row, u, interpolation),
            Ok(lagrange(env, &row, u)),
            "{N} values, u = {u:?}"
        );
    }

    #[test]
    fn the_first_point_outside_the_domain_is_accepted() {
        let env = Env::default();
        assert_interpolates(&env, &non_zk_interpolation(&env), &Fr::from_u64(&env, 8));
        assert_interpolates(&env, &zk_interpolation(&env), &Fr::from_u64(&env, 9));
    }

    #[test]
    fn next_target_equals_lagrange_interpolation() {
        let env = Env::default();
        for u in [Fr::minus_one(&env), Fr::from_u64(&env, 7).pow(300)] {
            assert_interpolates(&env, &non_zk_interpolation(&env), &u);
            assert_interpolates(&env, &zk_interpolation(&env), &u);
        }
    }

    #[test]
    fn interpolation_scales_are_inverse_factorials() {
        let env = Env::default();
        assert_eq!(
            Fr::neg_inv_5040(&env) * -Fr::from_u64(&env, 5040),
            Fr::one(&env)
        );
        assert_eq!(
            Fr::inv_40320(&env) * Fr::from_u64(&env, 40320),
            Fr::one(&env)
        );
    }

    /// Checks every round target and the pow evaluation against bb's, then
    /// runs the stage on bb's inputs, for every circuit.
    fn assert_sumcheck_matches_bb(fixture_flavour: FixtureFlavour) {
        let flavour = fixture_flavour.into();
        for circuit in circuits() {
            let env = Env::default();
            let f = Fixture::load(&circuit, fixture_flavour);
            let r = &f.bb_values;
            let log_n = r.log_n();
            let (proof, tp, vk) = reference_inputs(&env, &f, flavour);
            let fr = |w: &Word| Fr::from_array(&env, w);
            let next_target = |row: &[Fr; ZK_BATCHED_RELATION_PARTIAL_LENGTH], u: &Fr| match flavour
            {
                Flavour::NonZk => {
                    let row = row.first_chunk().unwrap();
                    compute_next_target_sum(row, u, &non_zk_interpolation(&env))
                }
                Flavour::Zk => compute_next_target_sum(row, u, &zk_interpolation(&env)),
            };

            let round_targets = r.words("sumcheck.roundTargets");
            let one = Fr::one(&env);
            let mut pow = one.clone();
            for (round, ((row, u), gate)) in proof
                .sumcheck_univariates
                .iter()
                .zip(&tp.sumcheck_u_challenges)
                .zip(&tp.gate_challenges)
                .take(log_n)
                .enumerate()
            {
                assert_eq!(
                    &row[0] + &row[1],
                    fr(&round_targets[round]),
                    "{circuit} round {round}"
                );
                assert_eq!(
                    next_target(row, u),
                    Ok(fr(&round_targets[round + 1])),
                    "{circuit} round {round}"
                );
                pow = partially_evaluate_pow(&one, gate, pow, u);
            }
            assert_eq!(
                pow,
                fr(&r.word("sumcheck.powPartialEvaluation")),
                "{circuit}"
            );

            assert_eq!(verify_sumcheck(&env, &proof, &tp, &vk), Ok(()), "{circuit}");
        }
    }

    #[test]
    fn non_zk_sumcheck_matches_bb() {
        assert_sumcheck_matches_bb(FixtureFlavour::NonZk);
    }

    #[test]
    fn non_zk_flipped_univariate_fails_round_check() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::NonZk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::NonZk);
        proof.sumcheck_univariates[0][0] = &proof.sumcheck_univariates[0][0] + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn non_zk_changed_coefficient_seven_fails_next_round() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::NonZk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::NonZk);
        proof.sumcheck_univariates[0][BATCHED_RELATION_PARTIAL_LENGTH - 1] =
            &proof.sumcheck_univariates[0][BATCHED_RELATION_PARTIAL_LENGTH - 1] + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn non_zk_final_check_fails() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::NonZk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::NonZk);
        proof.sumcheck_evaluations[Wire::ZPermShift] =
            &proof.sumcheck_evaluations[Wire::ZPermShift] + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn log_n_out_of_range_is_rejected() {
        let env = Env::default();
        for flavour in Flavour::all() {
            let (proof, mut tp, mut vk) = zero_inputs(&env, flavour, CONST_PROOF_SIZE_LOG_N);
            // A zero challenge is the domain point 0, which the stage rejects.
            tp.sumcheck_u_challenges = array::from_fn(|_| Fr::from_u64(&env, 100));

            for (log_circuit_size, expected) in [
                (0, Err(VerifyError::SumcheckFailed)),
                (
                    CONST_PROOF_SIZE_LOG_N as u64 + 1,
                    Err(VerifyError::SumcheckFailed),
                ),
                ((1 << 32) + 5, Err(VerifyError::SumcheckFailed)),
                (1, Ok(())),
                (CONST_PROOF_SIZE_LOG_N as u64, Ok(())),
            ] {
                vk.log_circuit_size = log_circuit_size;
                let result = verify_sumcheck(&env, &proof, &tp, &vk);
                assert_eq!(
                    result, expected,
                    "{flavour:?} log_circuit_size {log_circuit_size}"
                );
            }
        }
    }

    #[test]
    fn zk_sumcheck_matches_bb() {
        assert_sumcheck_matches_bb(FixtureFlavour::Zk);
    }

    #[test]
    fn zk_flipped_univariate_fails_round_check() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::Zk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
        proof.sumcheck_univariates[0][0] = &proof.sumcheck_univariates[0][0] + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_changed_libra_sum_fails_round_check() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::Zk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
        let zk = proof.zk.as_mut().expect("ZK reference inputs");
        zk.libra_sum = &zk.libra_sum + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_changed_ninth_value_fails_next_round() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::Zk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
        proof.sumcheck_univariates[0][ZK_BATCHED_RELATION_PARTIAL_LENGTH - 1] =
            &proof.sumcheck_univariates[0][ZK_BATCHED_RELATION_PARTIAL_LENGTH - 1] + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_final_check_fails() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::Zk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
        proof.sumcheck_evaluations[Wire::ZPermShift] =
            &proof.sumcheck_evaluations[Wire::ZPermShift] + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_changed_libra_evaluation_fails_final_check() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::Zk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
        let zk = proof.zk.as_mut().expect("ZK reference inputs");
        zk.libra_evaluation = &zk.libra_evaluation + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_masking_evaluation_is_not_read() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::Zk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
        let zk = proof.zk.as_mut().expect("ZK reference inputs");
        zk.gemini_masking_eval = &zk.gemini_masking_eval + &Fr::one(&env);

        assert_eq!(verify_sumcheck(&env, &proof, &tp, &vk), Ok(()));
    }

    #[test]
    fn flavour_mismatch_is_rejected() {
        let env = Env::default();
        let (proof, mut tp, vk) = zero_inputs(&env, Flavour::Zk, 5);
        tp.sumcheck_u_challenges = array::from_fn(|_| Fr::from_u64(&env, 100));
        assert_eq!(verify_sumcheck(&env, &proof, &tp, &vk), Ok(()));

        let mut no_libra_challenge = tp.clone();
        no_libra_challenge.libra_challenge = None;
        let result = verify_sumcheck(&env, &proof, &no_libra_challenge, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));

        let mut no_zk_proof = proof.clone();
        no_zk_proof.zk = None;
        let result = verify_sumcheck(&env, &no_zk_proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_row_disabling_at_small_log_n() {
        let env = Env::default();
        let fr = |x: u64| Fr::from_u64(&env, x);
        let half = fr(2).inverse();
        for log_n in 1..=3 {
            let (mut proof, mut tp, vk) = zero_inputs(&env, Flavour::Zk, log_n);
            // γ = 1, every other relation input and α 0: the relation sum is 0, and
            // ZPermShift = 1 below makes it −pow.
            tp.rel_params.gamma = fr(1);
            tp.libra_challenge = Some(fr(3));
            let zk = proof.zk.as_mut().expect("ZK inputs");
            zk.libra_sum = fr(5);
            let mut target = fr(15);
            for (round, (row, u)) in proof
                .sumcheck_univariates
                .iter_mut()
                .zip(&mut tp.sumcheck_u_challenges)
                .take(log_n)
                .enumerate()
            {
                target = target * &half;
                *row = array::from_fn(|_| target.clone());
                *u = fr(10 + round as u64);
            }
            zk.libra_evaluation = target * fr(3).inverse();
            assert_eq!(
                verify_sumcheck(&env, &proof, &tp, &vk),
                Ok(()),
                "log n {log_n}"
            );

            proof.sumcheck_evaluations[Wire::ZPermShift] = fr(1);
            let expected = if log_n <= 2 {
                Ok(())
            } else {
                Err(VerifyError::SumcheckFailed)
            };
            assert_eq!(
                verify_sumcheck(&env, &proof, &tp, &vk),
                expected,
                "log n {log_n}"
            );
        }
    }
}
