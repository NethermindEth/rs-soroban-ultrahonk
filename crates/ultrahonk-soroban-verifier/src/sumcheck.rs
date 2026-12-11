//! bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, verifySumcheck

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

const ZK_BARY_BYTES: [[u8; 32]; ZK_BATCHED_RELATION_PARTIAL_LENGTH] = [
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x9d, 0x80,
    ],
    [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xef, 0xff,
        0xec, 0x51,
    ],
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x05, 0xa0,
    ],
    [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xef, 0xff,
        0xfd, 0x31,
    ],
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x02, 0x40,
    ],
    [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xef, 0xff,
        0xfd, 0x31,
    ],
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x05, 0xa0,
    ],
    [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xef, 0xff,
        0xec, 0x51,
    ],
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x9d, 0x80,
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

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, computeNextTargetSum
#[inline(always)]
fn compute_next_target_sum<const N: usize>(
    round_univariate: &[Fr; N],
    round_challenge: &Fr,
    denominators: &[Fr; N],
    points: &[Fr; N],
    one: &Fr,
    zero: &Fr,
) -> Result<Fr, VerifyError> {
    // B(u) = ∏ (u - i) over the domain points
    let mut scaled_denominators: [Fr; N] = array::from_fn(|_| zero.clone());
    let mut b_poly = one.clone();
    for ((point, denominator), scaled) in points
        .iter()
        .zip(denominators)
        .zip(&mut scaled_denominators)
    {
        let diff = round_challenge - point;
        b_poly = b_poly * &diff;
        *scaled = denominator * &diff;
    }

    let mut denominator_inverses: [Fr; N] = array::from_fn(|_| zero.clone());
    batch_inverse(&scaled_denominators, &mut denominator_inverses)
        .map_err(|_| VerifyError::SumcheckFailed)?;

    // Σ y_i * inv_denom_i, where y_i are the round univariate's evaluations
    // (the summed values are the y_i; the round challenge `u` is not summed)
    let mut acc = zero.clone();
    for (univariate, inv_denom) in round_univariate.iter().zip(denominator_inverses.iter()) {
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

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, verifySumcheck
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
    let zk = match (&proof.zk, &tp.libra_challenge) {
        (None, None) => None,
        (Some(zk), Some(libra_challenge)) => Some((zk, libra_challenge)),
        _ => return Err(VerifyError::SumcheckFailed),
    };
    let zero = Fr::zero(env);
    let one = Fr::one(env);
    let points: [Fr; ZK_BATCHED_RELATION_PARTIAL_LENGTH] =
        array::from_fn(|i| Fr::from_u64(env, i as u64));
    let points8 = points
        .first_chunk::<BATCHED_RELATION_PARTIAL_LENGTH>()
        .ok_or(VerifyError::SumcheckFailed)?;
    let denominators = BARY_BYTES
        .each_ref()
        .map(|bytes| Fr::from_array(env, bytes));
    let zk_denominators: Option<[Fr; ZK_BATCHED_RELATION_PARTIAL_LENGTH]> =
        zk.is_some().then(|| {
            ZK_BARY_BYTES
                .each_ref()
                .map(|bytes| Fr::from_array(env, bytes))
        });
    let mut round_target = match zk {
        Some((zk, libra_challenge)) => libra_challenge * &zk.libra_sum,
        None => zero.clone(),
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
        round_target = match &zk_denominators {
            None => {
                let row = row
                    .first_chunk::<BATCHED_RELATION_PARTIAL_LENGTH>()
                    .ok_or(VerifyError::SumcheckFailed)?;
                compute_next_target_sum(row, u, &denominators, points8, &one, &zero)?
            }
            Some(zk_denominators) => {
                compute_next_target_sum(row, u, zk_denominators, &points, &one, &zero)?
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
    use crate::{
        types::{
            G1Point, RelationParameters, Wire, ZkProof, FIELD_ELEMENT_SIZE, GROUP_ELEMENT_SIZE,
            NUMBER_OF_ALPHAS, NUMBER_OF_ENTITIES_ZK, NUMBER_OF_WITNESS_ENTITIES,
            NUM_MASKING_POLYNOMIALS, PAIRING_POINTS_SIZE,
        },
        Flavour,
    };
    use core::cell::Cell;
    use ultrahonk_test_utils::{circuits, Fixture, Flavour as FixtureFlavour};

    fn domain<const N: usize>(env: &Env, table: &[[u8; 32]; N]) -> (Fr, Fr, [Fr; N], [Fr; N]) {
        let denominators = array::from_fn(|i| Fr::from_array(env, &table[i]));
        let points = array::from_fn(|i| Fr::from_u64(env, i as u64));
        (Fr::zero(env), Fr::one(env), denominators, points)
    }

    #[test]
    fn compute_next_target_sum_rejects_domain_point_zero() {
        let env = Env::default();
        let (zero, one, denominators, points) = domain(&env, &BARY_BYTES);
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
        let (zero, one, denominators, points) = domain(&env, &BARY_BYTES);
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
        let (zero, one, mut denominators, points) = domain(&env, &BARY_BYTES);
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

        let (zero, one, mut denominators, points) = domain(&env, &ZK_BARY_BYTES);
        denominators[8] = zero.clone();
        let round_univariate: [Fr; ZK_BATCHED_RELATION_PARTIAL_LENGTH] =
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
    fn compute_next_target_sum_rejects_domain_points_of_nine() {
        let env = Env::default();
        let (zero, one, denominators, points) = domain(&env, &ZK_BARY_BYTES);
        let round_univariate: [Fr; ZK_BATCHED_RELATION_PARTIAL_LENGTH] =
            array::from_fn(|i| Fr::from_u64(&env, (100 + i) as u64));

        for u in [&points[0], &points[8]] {
            let result =
                compute_next_target_sum(&round_univariate, u, &denominators, &points, &one, &zero);
            assert_eq!(result, Err(VerifyError::SumcheckFailed));
        }
    }

    #[test]
    fn barycentric_denominators_match_lagrange_formula() {
        let env = Env::default();
        for table in [&BARY_BYTES[..], &ZK_BARY_BYTES[..]] {
            let n = table.len() as i64;
            for (i, bytes) in (0..n).zip(table) {
                let d: i64 = (0..n).filter(|&j| j != i).map(|j| i - j).product();
                assert_ne!(d, 0);
                let magnitude = Fr::from_u64(&env, d.unsigned_abs());
                let expected = if d < 0 {
                    Fr::zero(&env) - magnitude
                } else {
                    magnitude
                };
                assert_eq!(
                    Fr::from_array(&env, bytes),
                    expected,
                    "{n} points, d_{i} = {d}"
                );
            }
        }
    }

    // Proof byte offsets, as in bb's `loadProof`. A ZK proof adds the Gemini masking and
    // Libra[0] commitments, then `libraSum`, ahead of the univariates.
    const LIBRA_SUM: usize = PAIRING_POINTS_SIZE * FIELD_ELEMENT_SIZE
        + (NUMBER_OF_WITNESS_ENTITIES + 2) * GROUP_ELEMENT_SIZE;

    fn sumcheck_univariate(flavour: Flavour, round: usize, j: usize) -> usize {
        let start = match flavour {
            Flavour::NonZk => {
                PAIRING_POINTS_SIZE * FIELD_ELEMENT_SIZE
                    + NUMBER_OF_WITNESS_ENTITIES * GROUP_ELEMENT_SIZE
            }
            Flavour::Zk => LIBRA_SUM + FIELD_ELEMENT_SIZE,
        };
        start + FIELD_ELEMENT_SIZE * (flavour.batched_relation_partial_length() * round + j)
    }

    /// bb's `sumcheckEvaluations[i]`, after the `log_n` rounds. In ZK, index 0 is the masking
    /// evaluation and `libraEvaluation` follows the `NUMBER_OF_ENTITIES_ZK` evaluations.
    fn sumcheck_evaluation(flavour: Flavour, log_n: usize, i: usize) -> usize {
        sumcheck_univariate(flavour, log_n, 0) + FIELD_ELEMENT_SIZE * i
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
    /// value it must not read (rounds from `log_n` on, the slots past the
    /// flavour's row width, the masking and Libra polynomial evaluations) is a
    /// distinct non-zero filler, so reading one changes the result.
    fn zero_inputs(
        env: &Env,
        flavour: Flavour,
        log_n: usize,
    ) -> (Proof, Transcript, VerificationKey) {
        let filler = Cell::new(0xdead_0000u64);
        let unread = || {
            filler.set(filler.get() + 1);
            Fr::from_u64(env, filler.get())
        };
        let zero = || Fr::zero(env);
        let width = flavour.batched_relation_partial_length();
        let sumcheck_univariates = array::from_fn(|r| {
            array::from_fn(|j| {
                if r < log_n && j < width {
                    zero()
                } else {
                    unread()
                }
            })
        });
        let per_round = || -> [Fr; CONST_PROOF_SIZE_LOG_N] {
            array::from_fn(|r| if r < log_n { zero() } else { unread() })
        };
        let zk = match flavour {
            Flavour::NonZk => None,
            Flavour::Zk => Some(ZkProof {
                gemini_masking_poly: G1Point::infinity(env),
                gemini_masking_eval: unread(),
                libra_commitments: array::from_fn(|_| G1Point::infinity(env)),
                libra_sum: zero(),
                libra_evaluation: zero(),
                libra_poly_evals: array::from_fn(|_| unread()),
            }),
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
            zk,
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
            libra_challenge: flavour.is_zk().then(zero),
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

    /// `zero_inputs` with the first `log_n` rounds, the evaluations, the ZK
    /// values and the challenges taken from the proof bytes and bb's reference
    /// values.
    fn reference_inputs(
        env: &Env,
        f: &Fixture,
        flavour: Flavour,
    ) -> (Proof, Transcript, VerificationKey) {
        let r = &f.reference;
        let log_n = r.log_n();
        let (mut proof, mut tp, vk) = zero_inputs(env, flavour, log_n);
        let fr = |w: &[u8; 32]| Fr::from_array(env, w);
        let evaluation = |i| word(env, &f.proof, sumcheck_evaluation(flavour, log_n, i));

        for (round, row) in proof
            .sumcheck_univariates
            .iter_mut()
            .take(log_n)
            .enumerate()
        {
            for (j, value) in row
                .iter_mut()
                .take(flavour.batched_relation_partial_length())
                .enumerate()
            {
                *value = word(env, &f.proof, sumcheck_univariate(flavour, round, j));
            }
        }
        let masking = match flavour {
            Flavour::NonZk => 0,
            Flavour::Zk => NUM_MASKING_POLYNOMIALS,
        };
        proof.sumcheck_evaluations = array::from_fn(|k| evaluation(masking + k));
        if let Some(zk) = &mut proof.zk {
            zk.libra_sum = word(env, &f.proof, LIBRA_SUM);
            zk.gemini_masking_eval = evaluation(0);
            zk.libra_evaluation = evaluation(NUMBER_OF_ENTITIES_ZK);
            tp.libra_challenge = Some(fr(&r.word("challenges.libraChallenge")));
        }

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

    /// Checks every round target and the pow evaluation against bb's, then
    /// runs the stage on bb's inputs, for every circuit.
    fn assert_sumcheck_matches_bb(fixture_flavour: FixtureFlavour) {
        let flavour = fixture_flavour.into();
        for circuit in circuits() {
            let env = Env::default();
            let f = Fixture::load(&circuit, fixture_flavour);
            let r = &f.reference;
            let log_n = r.log_n();
            let (proof, tp, vk) = reference_inputs(&env, &f, flavour);
            let fr = |w: &[u8; 32]| Fr::from_array(&env, w);
            let next_target = |row: &[Fr; ZK_BATCHED_RELATION_PARTIAL_LENGTH], u: &Fr| match flavour
            {
                Flavour::NonZk => {
                    let (zero, one, denominators, points) = domain(&env, &BARY_BYTES);
                    let row = row.first_chunk().unwrap();
                    compute_next_target_sum(row, u, &denominators, &points, &one, &zero)
                }
                Flavour::Zk => {
                    let (zero, one, denominators, points) = domain(&env, &ZK_BARY_BYTES);
                    compute_next_target_sum(row, u, &denominators, &points, &one, &zero)
                }
            };

            let round_targets = r.words("sumcheck.roundTargets");
            assert_eq!(round_targets.len(), log_n + 1, "{circuit}");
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
        let f = Fixture::load("simple_circuit", FixtureFlavour::NonZk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::NonZk);
        proof.sumcheck_univariates[0][0] = &proof.sumcheck_univariates[0][0] + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn non_zk_changed_coefficient_seven_fails_next_round() {
        let env = Env::default();
        let f = Fixture::load("simple_circuit", FixtureFlavour::NonZk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::NonZk);
        proof.sumcheck_univariates[0][7] = &proof.sumcheck_univariates[0][7] + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn non_zk_final_check_fails() {
        let env = Env::default();
        let f = Fixture::load("simple_circuit", FixtureFlavour::NonZk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::NonZk);
        proof.sumcheck_evaluations[Wire::ZPermShift] =
            &proof.sumcheck_evaluations[Wire::ZPermShift] + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn log_n_out_of_range_is_rejected() {
        let env = Env::default();
        for flavour in [Flavour::NonZk, Flavour::Zk] {
            let (proof, mut tp, mut vk) = zero_inputs(&env, flavour, CONST_PROOF_SIZE_LOG_N);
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
        let f = Fixture::load("simple_circuit", FixtureFlavour::Zk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
        proof.sumcheck_univariates[0][0] = &proof.sumcheck_univariates[0][0] + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_changed_libra_sum_fails_round_check() {
        let env = Env::default();
        let f = Fixture::load("simple_circuit", FixtureFlavour::Zk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
        let zk = proof.zk.as_mut().expect("ZK reference inputs");
        zk.libra_sum = &zk.libra_sum + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_changed_ninth_value_fails_next_round() {
        let env = Env::default();
        let f = Fixture::load("simple_circuit", FixtureFlavour::Zk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
        proof.sumcheck_univariates[0][8] = &proof.sumcheck_univariates[0][8] + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_final_check_fails() {
        let env = Env::default();
        let f = Fixture::load("simple_circuit", FixtureFlavour::Zk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
        proof.sumcheck_evaluations[Wire::ZPermShift] =
            &proof.sumcheck_evaluations[Wire::ZPermShift] + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_changed_libra_evaluation_fails_final_check() {
        let env = Env::default();
        let f = Fixture::load("simple_circuit", FixtureFlavour::Zk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
        let zk = proof.zk.as_mut().expect("ZK reference inputs");
        zk.libra_evaluation = &zk.libra_evaluation + &Fr::one(&env);

        let result = verify_sumcheck(&env, &proof, &tp, &vk);
        assert_eq!(result, Err(VerifyError::SumcheckFailed));
    }

    #[test]
    fn zk_masking_evaluation_is_not_read() {
        let env = Env::default();
        let f = Fixture::load("simple_circuit", FixtureFlavour::Zk);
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
