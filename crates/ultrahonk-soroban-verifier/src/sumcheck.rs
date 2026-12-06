//! bb v6.1.0: honk_contract.hpp, verifySumcheck

use core::array;

use crate::{
    field::{batch_inverse, Fr},
    relations::accumulate_relation_evaluations,
    types::{
        Proof, Transcript, VerificationKey, BATCHED_RELATION_PARTIAL_LENGTH,
        CONST_PROOF_SIZE_LOG_N, ZK_BATCHED_RELATION_PARTIAL_LENGTH,
    },
    verifier::VerifyError,
};
use soroban_sdk::Env;

const BARY_BYTES: [[u8; 32]; BATCHED_RELATION_PARTIAL_LENGTH] = [
    [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xef, 0xff,
        0xec, 0x51,
    ],
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x02, 0xd0,
    ],
    [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xef, 0xff,
        0xff, 0x11,
    ],
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x90,
    ],
    [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xef, 0xff,
        0xff, 0x71,
    ],
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0xf0,
    ],
    [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xef, 0xff,
        0xfd, 0x31,
    ],
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x13, 0xb0,
    ],
];

// bb v6.1.0: honk_contract.hpp, checkSum
#[inline(always)]
fn check_sum(
    round_univariate: &[Fr; ZK_BATCHED_RELATION_PARTIAL_LENGTH],
    round_target: &Fr,
) -> bool {
    let total_sum = &round_univariate[0] + &round_univariate[1];
    total_sum == *round_target
}

// bb v6.1.0: honk_contract.hpp, computeNextTargetSum
#[inline(always)]
fn compute_next_target_sum(
    round_univariate: &[Fr; BATCHED_RELATION_PARTIAL_LENGTH],
    round_challenge: &Fr,
    denominators: &[Fr; BATCHED_RELATION_PARTIAL_LENGTH],
    points: &[Fr; BATCHED_RELATION_PARTIAL_LENGTH],
    one: &Fr,
    zero: &Fr,
) -> Result<Fr, VerifyError> {
    // B(u) = ∏ (u - i) for i in 0..8
    // Also collect denominators for batch inversion
    let mut denoms: [Fr; BATCHED_RELATION_PARTIAL_LENGTH] = array::from_fn(|_| zero.clone());
    let mut b_poly = one.clone();
    for i in 0..BATCHED_RELATION_PARTIAL_LENGTH {
        let diff = round_challenge - &points[i];
        b_poly = b_poly * &diff;
        denoms[i] = &denominators[i] * &diff;
    }

    // Batch invert all 8 denominators with a single Fr::inverse()
    let mut inv_denoms: [Fr; BATCHED_RELATION_PARTIAL_LENGTH] = array::from_fn(|_| zero.clone());
    batch_inverse(&denoms, &mut inv_denoms).map_err(|_| VerifyError::SumcheckFailed)?;

    // Σ y_i * inv_denom_i, where y_i are the round univariate's evaluations
    // (the summed values are the y_i; the round challenge `u` is not summed)
    let mut acc = zero.clone();
    for (univariate, inv_denom) in round_univariate.iter().zip(inv_denoms.iter()) {
        acc = acc + (univariate * inv_denom);
    }

    Ok(b_poly * acc)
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

// bb v6.1.0: honk_contract.hpp, verifySumcheck
pub fn verify_sumcheck(
    env: &Env,
    proof: &Proof,
    tp: &Transcript,
    vk: &VerificationKey,
) -> Result<(), VerifyError> {
    if !(1..=CONST_PROOF_SIZE_LOG_N as u64).contains(&vk.log_circuit_size) {
        return Err(VerifyError::SumcheckFailed);
    }
    let log_n = vk.log_circuit_size as usize;
    if proof.zk.is_some() || tp.libra_challenge.is_some() {
        return Err(VerifyError::NotImplemented);
    }
    let zero = Fr::zero(env);
    let one = Fr::one(env);
    let denominators: [Fr; BATCHED_RELATION_PARTIAL_LENGTH] =
        array::from_fn(|i| Fr::from_array(env, &BARY_BYTES[i]));
    let points: [Fr; BATCHED_RELATION_PARTIAL_LENGTH] =
        array::from_fn(|i| Fr::from_u64(env, i as u64));
    let mut round_target = zero.clone();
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
        let row = row
            .first_chunk::<BATCHED_RELATION_PARTIAL_LENGTH>()
            .ok_or(VerifyError::SumcheckFailed)?;
        round_target = compute_next_target_sum(row, u, &denominators, &points, &one, &zero)?;
        pow_partial_evaluation = partially_evaluate_pow(&one, gate, pow_partial_evaluation, u);
    }

    let grand_honk_relation_sum = accumulate_relation_evaluations(
        env,
        &proof.sumcheck_evaluations,
        &tp.rel_params,
        &tp.alphas,
        pow_partial_evaluation,
    );

    if grand_honk_relation_sum == round_target {
        Ok(())
    } else {
        crate::trace!("===== SUMCHECK FINAL CHECK FAILED =====");
        crate::trace!(
            "grand_relation = 0x{}",
            crate::debug::Hex(&grand_honk_relation_sum.to_bytes())
        );
        crate::trace!("target = 0x{}", crate::debug::Hex(&round_target.to_bytes()));
        crate::trace!(
            "difference = 0x{}",
            crate::debug::Hex(&(grand_honk_relation_sum - round_target).to_bytes())
        );
        crate::trace!("======================================");
        Err(VerifyError::SumcheckFailed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{
        G1Point, RelationParameters, Wire, ZkProof, FIELD_ELEMENT_SIZE, GROUP_ELEMENT_SIZE,
        NUMBER_OF_ALPHAS, NUMBER_OF_WITNESS_ENTITIES, PAIRING_POINTS_SIZE,
    };
    use core::cell::Cell;
    use ultrahonk_test_utils::{circuits, Fixture, Flavour as FixtureFlavour};

    fn domain(
        env: &Env,
    ) -> (
        Fr,
        Fr,
        [Fr; BATCHED_RELATION_PARTIAL_LENGTH],
        [Fr; BATCHED_RELATION_PARTIAL_LENGTH],
    ) {
        let denominators = array::from_fn(|i| Fr::from_array(env, &BARY_BYTES[i]));
        let points = array::from_fn(|i| Fr::from_u64(env, i as u64));
        (Fr::zero(env), Fr::one(env), denominators, points)
    }

    #[test]
    fn compute_next_target_sum_rejects_domain_point_zero() {
        let env = Env::default();
        let (zero, one, denominators, points) = domain(&env);
        let round_univariate: [Fr; BATCHED_RELATION_PARTIAL_LENGTH] =
            array::from_fn(|i| Fr::from_u64(&env, (100 + i) as u64));

        let result = compute_next_target_sum(
            &round_univariate,
            &zero,
            &denominators,
            &points,
            &one,
            &zero,
        );
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn compute_next_target_sum_rejects_domain_point_three() {
        let env = Env::default();
        let (zero, one, denominators, points) = domain(&env);
        let round_univariate: [Fr; BATCHED_RELATION_PARTIAL_LENGTH] =
            array::from_fn(|i| Fr::from_u64(&env, (100 + i) as u64));

        let result = compute_next_target_sum(
            &round_univariate,
            &points[3],
            &denominators,
            &points,
            &one,
            &zero,
        );
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn compute_next_target_sum_rejects_zero_denominator() {
        let env = Env::default();
        let (zero, one, mut denominators, points) = domain(&env);
        denominators[0] = zero.clone();
        let round_univariate: [Fr; BATCHED_RELATION_PARTIAL_LENGTH] =
            array::from_fn(|i| Fr::from_u64(&env, (100 + i) as u64));

        let result = compute_next_target_sum(
            &round_univariate,
            &Fr::from_u64(&env, 100),
            &denominators,
            &points,
            &one,
            &zero,
        );
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn barycentric_denominators_match_lagrange_formula() {
        let env = Env::default();
        let n = BATCHED_RELATION_PARTIAL_LENGTH as i64;
        for (i, bytes) in (0..n).zip(&BARY_BYTES) {
            let d: i64 = (0..n).filter(|&j| j != i).map(|j| i - j).product();
            assert_ne!(d, 0);
            let magnitude = Fr::from_u64(&env, d.unsigned_abs());
            let expected = if d < 0 {
                Fr::zero(&env) - magnitude
            } else {
                magnitude
            };
            assert_eq!(Fr::from_array(&env, bytes), expected, "d_{i} = {d}");
        }
    }

    // Non-ZK proof byte offsets, as in bb's `loadProof`.
    const SUMCHECK_UNIVARIATES: usize =
        PAIRING_POINTS_SIZE * FIELD_ELEMENT_SIZE + NUMBER_OF_WITNESS_ENTITIES * GROUP_ELEMENT_SIZE;

    fn sumcheck_univariate(round: usize, j: usize) -> usize {
        SUMCHECK_UNIVARIATES + FIELD_ELEMENT_SIZE * (BATCHED_RELATION_PARTIAL_LENGTH * round + j)
    }

    fn sumcheck_evaluation(log_n: usize, k: usize) -> usize {
        SUMCHECK_UNIVARIATES
            + FIELD_ELEMENT_SIZE * BATCHED_RELATION_PARTIAL_LENGTH * log_n
            + FIELD_ELEMENT_SIZE * k
    }

    fn word(env: &Env, bytes: &[u8], offset: usize) -> Fr {
        Fr::from_array(
            env,
            bytes[offset..offset + FIELD_ELEMENT_SIZE]
                .try_into()
                .unwrap(),
        )
    }

    /// Inputs where every value the stage reads at `log_n` is zero and every
    /// value it must not read (rounds from `log_n` on, slot 8 of each row) is a
    /// distinct non-zero filler, so reading one changes the result.
    fn zero_inputs(env: &Env, log_n: usize) -> (Proof, Transcript, VerificationKey) {
        let filler = Cell::new(0xdead_0000u64);
        let unread = || {
            filler.set(filler.get() + 1);
            Fr::from_u64(env, filler.get())
        };
        let zero = || Fr::zero(env);
        let sumcheck_univariates = array::from_fn(|r| {
            array::from_fn(|j| {
                if r < log_n && j < BATCHED_RELATION_PARTIAL_LENGTH {
                    zero()
                } else {
                    unread()
                }
            })
        });
        let per_round = || -> [Fr; CONST_PROOF_SIZE_LOG_N] {
            array::from_fn(|r| if r < log_n { zero() } else { unread() })
        };
        let proof = Proof {
            pairing_point_object: Fr::zero_array(env),
            w1: G1Point::infinity(env),
            w2: G1Point::infinity(env),
            w3: G1Point::infinity(env),
            w4: G1Point::infinity(env),
            lookup_read_counts: G1Point::infinity(env),
            lookup_read_tags: G1Point::infinity(env),
            lookup_inverses: G1Point::infinity(env),
            z_perm: G1Point::infinity(env),
            sumcheck_univariates,
            sumcheck_evaluations: Fr::zero_array(env),
            gemini_fold_comms: array::from_fn(|_| G1Point::infinity(env)),
            gemini_a_evaluations: Fr::zero_array(env),
            shplonk_q: G1Point::infinity(env),
            kzg_quotient: G1Point::infinity(env),
            zk: None,
        };
        let tp = Transcript {
            rel_params: RelationParameters {
                eta: zero(),
                rom_logup_gamma: zero(),
                beta: zero(),
                gamma: zero(),
                public_inputs_delta: zero(),
            },
            alphas: Fr::zero_array(env),
            gate_challenges: per_round(),
            libra_challenge: None,
            sumcheck_u_challenges: per_round(),
            rho: zero(),
            gemini_r: zero(),
            shplonk_nu: zero(),
            shplonk_z: zero(),
        };
        let vk = VerificationKey {
            log_circuit_size: log_n as u64,
            num_public_inputs: 0,
            pub_inputs_offset: 0,
            commitments: array::from_fn(|_| G1Point::infinity(env)),
        };
        (proof, tp, vk)
    }

    /// `zero_inputs` with the first `log_n` rounds, the evaluations and the
    /// challenges taken from the proof bytes and bb's reference values.
    fn reference_inputs(env: &Env, f: &Fixture) -> (Proof, Transcript, VerificationKey) {
        let r = &f.reference;
        let log_n = r.log_n();
        let (mut proof, mut tp, vk) = zero_inputs(env, log_n);
        let fr = |w: &[u8; 32]| Fr::from_array(env, w);

        for (round, row) in proof
            .sumcheck_univariates
            .iter_mut()
            .take(log_n)
            .enumerate()
        {
            for (j, value) in row
                .iter_mut()
                .take(BATCHED_RELATION_PARTIAL_LENGTH)
                .enumerate()
            {
                *value = word(env, &f.proof, sumcheck_univariate(round, j));
            }
        }
        proof.sumcheck_evaluations =
            array::from_fn(|k| word(env, &f.proof, sumcheck_evaluation(log_n, k)));

        let alphas = r.words("challenges.alphas");
        assert_eq!(alphas.len(), NUMBER_OF_ALPHAS);
        tp.alphas = array::from_fn(|i| fr(&alphas[i]));
        for (slot, w) in tp
            .gate_challenges
            .iter_mut()
            .zip(&r.words("challenges.gateChallenges"))
        {
            *slot = fr(w);
        }
        for (slot, w) in tp
            .sumcheck_u_challenges
            .iter_mut()
            .zip(&r.words("challenges.sumCheckUChallenges"))
        {
            *slot = fr(w);
        }
        tp.rel_params = RelationParameters {
            eta: fr(&r.word("challenges.eta")),
            rom_logup_gamma: fr(&r.word("challenges.romLogupGamma")),
            beta: fr(&r.word("challenges.beta")),
            gamma: fr(&r.word("challenges.gamma")),
            public_inputs_delta: fr(&r.word("publicInputsDelta")),
        };
        (proof, tp, vk)
    }

    #[test]
    fn non_zk_sumcheck_matches_bb() {
        for circuit in circuits() {
            let env = Env::default();
            let f = Fixture::load(&circuit, FixtureFlavour::NonZk);
            let r = &f.reference;
            let log_n = r.log_n();
            let (proof, tp, vk) = reference_inputs(&env, &f);

            let round_targets = r.words("sumcheck.roundTargets");
            assert_eq!(round_targets.len(), log_n + 1, "{circuit}");
            for (round, target) in round_targets.iter().take(log_n).enumerate() {
                let row = &proof.sumcheck_univariates[round];
                assert_eq!(
                    &row[0] + &row[1],
                    Fr::from_array(&env, target),
                    "{circuit} round {round}"
                );
            }

            assert_eq!(verify_sumcheck(&env, &proof, &tp, &vk), Ok(()), "{circuit}");
        }
    }

    #[test]
    fn non_zk_flipped_univariate_fails_round_check() {
        let env = Env::default();
        let f = Fixture::load("simple_circuit", FixtureFlavour::NonZk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f);
        proof.sumcheck_univariates[0][0] = &proof.sumcheck_univariates[0][0] + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn non_zk_changed_coefficient_seven_fails_next_round() {
        let env = Env::default();
        let f = Fixture::load("simple_circuit", FixtureFlavour::NonZk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f);
        proof.sumcheck_univariates[0][7] = &proof.sumcheck_univariates[0][7] + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn non_zk_final_check_fails() {
        let env = Env::default();
        let f = Fixture::load("simple_circuit", FixtureFlavour::NonZk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f);
        proof.sumcheck_evaluations[Wire::ZPermShift] =
            &proof.sumcheck_evaluations[Wire::ZPermShift] + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn log_n_out_of_range_is_rejected() {
        let env = Env::default();
        let (proof, mut tp, mut vk) = zero_inputs(&env, CONST_PROOF_SIZE_LOG_N);
        // A zero challenge is the domain point 0, which the stage rejects.
        tp.sumcheck_u_challenges = array::from_fn(|_| Fr::from_u64(&env, 100));

        for (log_circuit_size, expected) in [
            (0, Err(VerifyError::SumcheckFailed)),
            (26, Err(VerifyError::SumcheckFailed)),
            ((1 << 32) + 5, Err(VerifyError::SumcheckFailed)),
            (1, Ok(())),
            (25, Ok(())),
        ] {
            vk.log_circuit_size = log_circuit_size;
            let result = verify_sumcheck(&env, &proof, &tp, &vk);
            assert_eq!(result, expected, "log_circuit_size {log_circuit_size}");
        }
    }

    #[test]
    fn zk_input_is_not_implemented() {
        let env = Env::default();
        let zk = ZkProof {
            gemini_masking_poly: G1Point::infinity(&env),
            gemini_masking_eval: Fr::zero(&env),
            libra_commitments: array::from_fn(|_| G1Point::infinity(&env)),
            libra_sum: Fr::zero(&env),
            libra_evaluation: Fr::zero(&env),
            libra_poly_evals: Fr::zero_array(&env),
        };
        for (has_zk_proof, has_libra_challenge) in [(true, false), (false, true), (true, true)] {
            let (mut proof, mut tp, vk) = zero_inputs(&env, 5);
            proof.zk = has_zk_proof.then(|| zk.clone());
            tp.libra_challenge = has_libra_challenge.then(|| Fr::one(&env));

            let result = verify_sumcheck(&env, &proof, &tp, &vk);
            assert_eq!(
                result,
                Err(VerifyError::NotImplemented),
                "zk {has_zk_proof}, libra challenge {has_libra_challenge}"
            );
        }
    }
}
