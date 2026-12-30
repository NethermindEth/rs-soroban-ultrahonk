//! The sumcheck stage: the checks of `ultrahonk_core::sumcheck` on a parsed proof.
//!
//! Only the tests of this stage use this module: the verifier calls
//! [`ultrahonk_core::verify::verify`], which runs every stage.

use crate::{
    field::{Fr, Plain},
    types::{Proof, Transcript, VerificationKey},
    verifier::VerifyError,
};

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, verifySumcheck
pub(crate) fn verify_sumcheck(
    proof: &Proof,
    tp: &Transcript,
    vk: &VerificationKey,
) -> Result<(), VerifyError> {
    let log_n = usize::try_from(vk.log_circuit_size).map_err(|_| VerifyError::SumcheckFailed)?;
    let zero = Fr::ZERO;
    let plain_zero = Plain::ZERO;
    let (libra_sum, libra_evaluation) = match (&proof.zk, &tp.libra_challenge) {
        (None, None) => (&plain_zero, &zero),
        (Some(zk), Some(_)) => (&zk.libra_sum, &zk.libra_evaluation),
        _ => return Err(VerifyError::SumcheckFailed),
    };
    ultrahonk_core::sumcheck::verify_sumcheck(
        log_n,
        &proof.sumcheck_univariates,
        &proof.sumcheck_evaluations,
        libra_sum,
        libra_evaluation,
        tp,
    )?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        test_support::{reference_inputs, zero_inputs, InverseExt},
        types::{
            Wire, BATCHED_RELATION_PARTIAL_LENGTH, CONST_PROOF_SIZE_LOG_N,
            ZK_BATCHED_RELATION_PARTIAL_LENGTH,
        },
        Flavour,
    };
    use core::array;
    use soroban_sdk::Env;
    use ultrahonk_core::sumcheck::{next_target_sum, next_target_sum_zk, partially_evaluate_pow};
    use ultrahonk_test_utils::{circuits, Fixture, Flavour as FixtureFlavour};

    /// bb's barycentric denominators, the reference for the interpolation.
    // bb v6.1.0: honk_contract.hpp, computeNextTargetSum
    const BARY_BYTES: [[u8; 32]; BATCHED_RELATION_PARTIAL_LENGTH] = [
        [
            0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81,
            0x58, 0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93,
            0xef, 0xff, 0xec, 0x51,
        ],
        [
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x02, 0xd0,
        ],
        [
            0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81,
            0x58, 0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93,
            0xef, 0xff, 0xff, 0x11,
        ],
        [
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x90,
        ],
        [
            0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81,
            0x58, 0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93,
            0xef, 0xff, 0xff, 0x71,
        ],
        [
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0xf0,
        ],
        [
            0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81,
            0x58, 0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93,
            0xef, 0xff, 0xfd, 0x31,
        ],
        [
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x13, 0xb0,
        ],
    ];

    // bb v6.1.0: honk_zk_contract.hpp, computeNextTargetSum
    const ZK_BARY_BYTES: [[u8; 32]; ZK_BATCHED_RELATION_PARTIAL_LENGTH] = [
        [
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x9d, 0x80,
        ],
        [
            0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81,
            0x58, 0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93,
            0xef, 0xff, 0xec, 0x51,
        ],
        [
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x05, 0xa0,
        ],
        [
            0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81,
            0x58, 0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93,
            0xef, 0xff, 0xfd, 0x31,
        ],
        [
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x02, 0x40,
        ],
        [
            0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81,
            0x58, 0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93,
            0xef, 0xff, 0xfd, 0x31,
        ],
        [
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x05, 0xa0,
        ],
        [
            0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81,
            0x58, 0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93,
            0xef, 0xff, 0xec, 0x51,
        ],
        [
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x9d, 0x80,
        ],
    ];
    /// bb's barycentric evaluation, with one inversion per domain point, or `None` at a
    /// domain point.
    fn barycentric<const N: usize>(
        env: &Env,
        y: &[Fr; N],
        u: &Fr,
        table: &[[u8; 32]; N],
    ) -> Option<Fr> {
        let mut b_poly = Fr::ONE;
        let mut sum = Fr::ZERO;
        for (i, (y, denominator)) in y.iter().zip(table).enumerate() {
            let diff = u - &Fr::from_u64(i as u64);
            if diff.is_zero() {
                return None;
            }
            b_poly = b_poly * &diff;
            sum = sum + &(y * &(Fr::from_array(denominator) * &diff).inverse(env));
        }
        Some(b_poly * &sum)
    }

    /// The next round target of `flavour`, from a row of the proof.
    fn next_target(
        flavour: Flavour,
        row: &[Plain; ZK_BATCHED_RELATION_PARTIAL_LENGTH],
        u: &Fr,
    ) -> Option<Plain> {
        match flavour {
            Flavour::NonZk => next_target_sum(row, u),
            Flavour::Zk => next_target_sum_zk(row, u),
        }
    }

    /// Rows of small values and of values just below `r`, the largest canonical ones.
    fn rows() -> [[Fr; ZK_BATCHED_RELATION_PARTIAL_LENGTH]; 2] {
        [
            array::from_fn(|i| Fr::from_u64((100 + i) as u64)),
            array::from_fn(|i| Fr::ZERO - &Fr::from_u64((1 + i) as u64)),
        ]
    }

    #[test]
    fn next_target_sum_rejects_every_domain_point() {
        for row in rows() {
            let row = row.each_ref().map(Fr::to_plain);
            for i in 0..BATCHED_RELATION_PARTIAL_LENGTH as u64 {
                let u = Fr::from_u64(i);
                assert_eq!(next_target(Flavour::NonZk, &row, &u), None, "u = {i}");
            }
            for i in 0..ZK_BATCHED_RELATION_PARTIAL_LENGTH as u64 {
                let u = Fr::from_u64(i);
                assert_eq!(next_target(Flavour::Zk, &row, &u), None, "ZK u = {i}");
            }
        }
    }

    /// Runs every scaled product of both functions against the barycentric formula.
    #[test]
    fn next_target_sum_matches_barycentric_formula() {
        let env = Env::default();
        env.cost_estimate().budget().reset_unlimited();
        let mut us = vec![Fr::from_u64(8), Fr::from_u64(9), -Fr::ONE, -Fr::from_u64(7)];
        let mut u = Fr::from_u64(0x9e37_79b9_7f4a_7c15);
        for _ in 0..40 {
            u = &u * &u + &Fr::ONE;
            us.push(u.clone());
        }
        for row in rows() {
            let row8 = row.first_chunk().unwrap();
            let plain = row.each_ref().map(Fr::to_plain);
            for u in &us {
                let expected = barycentric(&env, row8, u, &BARY_BYTES).map(|e| e.to_plain());
                assert_eq!(next_target(Flavour::NonZk, &plain, u), expected, "{u:?}");
                let expected = barycentric(&env, &row, u, &ZK_BARY_BYTES).map(|e| e.to_plain());
                assert_eq!(next_target(Flavour::Zk, &plain, u), expected, "ZK {u:?}");
            }
        }
    }

    #[test]
    fn barycentric_denominators_match_lagrange_formula() {
        for table in [&BARY_BYTES[..], &ZK_BARY_BYTES[..]] {
            let n = table.len() as i64;
            for (i, bytes) in (0..n).zip(table) {
                let d: i64 = (0..n).filter(|&j| j != i).map(|j| i - j).product();
                assert_ne!(d, 0);
                let magnitude = Fr::from_u64(d.unsigned_abs());
                let expected = if d < 0 {
                    Fr::ZERO - magnitude
                } else {
                    magnitude
                };
                assert_eq!(Fr::from_array(bytes), expected, "{n} points, d_{i} = {d}");
            }
        }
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
            let fr = |w: &[u8; 32]| Fr::from_array(w);

            let round_targets = r.words("sumcheck.roundTargets");
            let one = Fr::ONE;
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
                    fr(&round_targets[round]).to_plain(),
                    "{circuit} round {round}"
                );
                assert_eq!(
                    next_target(flavour, row, u),
                    Some(fr(&round_targets[round + 1]).to_plain()),
                    "{circuit} round {round}"
                );
                pow = partially_evaluate_pow(gate, pow, u);
            }
            assert_eq!(
                pow,
                fr(&r.word("sumcheck.powPartialEvaluation")),
                "{circuit}"
            );

            assert_eq!(verify_sumcheck(&proof, &tp, &vk), Ok(()), "{circuit}");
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
        proof.sumcheck_univariates[0][0] = &proof.sumcheck_univariates[0][0] + &Fr::ONE.to_plain();

        let result = verify_sumcheck(&proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn non_zk_changed_coefficient_seven_fails_next_round() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::NonZk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::NonZk);
        proof.sumcheck_univariates[0][BATCHED_RELATION_PARTIAL_LENGTH - 1] = &proof
            .sumcheck_univariates[0][BATCHED_RELATION_PARTIAL_LENGTH - 1]
            + &Fr::ONE.to_plain();

        let result = verify_sumcheck(&proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn non_zk_final_check_fails() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::NonZk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::NonZk);
        proof.sumcheck_evaluations[Wire::ZPermShift.index()] =
            &proof.sumcheck_evaluations[Wire::ZPermShift.index()] + &Fr::ONE;

        let result = verify_sumcheck(&proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn log_n_out_of_range_is_rejected() {
        let env = Env::default();
        for flavour in Flavour::all() {
            let (proof, mut tp, mut vk) = zero_inputs(&env, flavour, CONST_PROOF_SIZE_LOG_N);
            // A zero challenge is the domain point 0, which the stage rejects.
            tp.sumcheck_u_challenges = array::from_fn(|_| Fr::from_u64(100));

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
                let result = verify_sumcheck(&proof, &tp, &vk);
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
        proof.sumcheck_univariates[0][0] = &proof.sumcheck_univariates[0][0] + &Fr::ONE.to_plain();

        let result = verify_sumcheck(&proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_changed_libra_sum_fails_round_check() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::Zk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
        let zk = proof.zk.as_mut().expect("ZK reference inputs");
        zk.libra_sum = &zk.libra_sum + &Fr::ONE.to_plain();

        let result = verify_sumcheck(&proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_changed_ninth_value_fails_next_round() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::Zk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
        proof.sumcheck_univariates[0][ZK_BATCHED_RELATION_PARTIAL_LENGTH - 1] = &proof
            .sumcheck_univariates[0][ZK_BATCHED_RELATION_PARTIAL_LENGTH - 1]
            + &Fr::ONE.to_plain();

        let result = verify_sumcheck(&proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_final_check_fails() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::Zk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
        proof.sumcheck_evaluations[Wire::ZPermShift.index()] =
            &proof.sumcheck_evaluations[Wire::ZPermShift.index()] + &Fr::ONE;

        let result = verify_sumcheck(&proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_changed_libra_evaluation_fails_final_check() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::Zk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
        let zk = proof.zk.as_mut().expect("ZK reference inputs");
        zk.libra_evaluation = &zk.libra_evaluation + &Fr::ONE;

        let result = verify_sumcheck(&proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_masking_evaluation_is_not_read() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::Zk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
        let zk = proof.zk.as_mut().expect("ZK reference inputs");
        zk.gemini_masking_eval = &zk.gemini_masking_eval + &Fr::ONE;

        assert_eq!(verify_sumcheck(&proof, &tp, &vk), Ok(()));
    }

    #[test]
    fn flavour_mismatch_is_rejected() {
        let env = Env::default();
        let (proof, mut tp, vk) = zero_inputs(&env, Flavour::Zk, 5);
        tp.sumcheck_u_challenges = array::from_fn(|_| Fr::from_u64(100));
        assert_eq!(verify_sumcheck(&proof, &tp, &vk), Ok(()));

        let mut no_libra_challenge = tp.clone();
        no_libra_challenge.libra_challenge = None;
        let result = verify_sumcheck(&proof, &no_libra_challenge, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));

        let mut no_zk_proof = proof.clone();
        no_zk_proof.zk = None;
        let result = verify_sumcheck(&no_zk_proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_row_disabling_at_small_log_n() {
        let env = Env::default();
        let fr = |x: u64| Fr::from_u64(x);
        let half = fr(2).inverse(&env);
        for log_n in 1..=3 {
            let (mut proof, mut tp, vk) = zero_inputs(&env, Flavour::Zk, log_n);
            // γ = 1, every other relation input and α 0: the relation sum is 0, and
            // ZPermShift = 1 below makes it −pow.
            tp.rel_params.gamma = fr(1);
            tp.libra_challenge = Some(fr(3));
            let zk = proof.zk.as_mut().expect("ZK inputs");
            zk.libra_sum = fr(5).to_plain();
            let mut target = fr(15);
            for (round, (row, u)) in proof
                .sumcheck_univariates
                .iter_mut()
                .zip(&mut tp.sumcheck_u_challenges)
                .take(log_n)
                .enumerate()
            {
                target = target * &half;
                *row = array::from_fn(|_| target.to_plain());
                *u = fr(10 + round as u64);
            }
            zk.libra_evaluation = target * fr(3).inverse(&env);
            assert_eq!(verify_sumcheck(&proof, &tp, &vk), Ok(()), "log n {log_n}");

            proof.sumcheck_evaluations[Wire::ZPermShift.index()] = fr(1);
            let expected = if log_n <= 2 {
                Ok(())
            } else {
                Err(VerifyError::SumcheckFailed)
            };
            assert_eq!(verify_sumcheck(&proof, &tp, &vk), expected, "log n {log_n}");
        }
    }
}
