//! bb v6.1.0: honk_contract.hpp, verifyShplemini

use core::array;

use crate::{
    ec::g1_msm,
    field::{batch_inverse, Fr},
    types::{
        G1Point, Proof, Transcript, VerificationKey, Wire, CONST_PROOF_SIZE_LOG_N,
        LIBRA_EVALUATIONS, LIBRA_UNIVARIATES_LENGTH, NUMBER_OF_PRECOMPUTED_ENTITIES,
        NUMBER_TO_BE_SHIFTED, NUMBER_UNSHIFTED, SUBGROUP_SIZE,
    },
    verifier::VerifyError,
    Flavour,
};
use soroban_sdk::Env;

const SHIFTED_COMMITMENTS_START: usize = 1 + Wire::Wl.index();
const MAX_MSM_SIZE: usize = Flavour::NonZk.msm_size(CONST_PROOF_SIZE_LOG_N);
const MAX_INVERSIONS: usize = 3 * CONST_PROOF_SIZE_LOG_N + 1;
const SUBGROUP_GENERATOR_INVERSE: [u8; 32] = [
    0x20, 0x4b, 0xd3, 0x27, 0x74, 0x22, 0xfa, 0xd3, 0x64, 0x75, 0x1a, 0xd9, 0x38, 0xe2, 0xb5, 0xe6,
    0xa5, 0x4c, 0xf8, 0xc6, 0x87, 0x12, 0x84, 0x8a, 0x69, 0x2c, 0x55, 0x3d, 0x03, 0x29, 0xf5, 0xd6,
];

pub struct BatchOpeningClaim {
    commitments: [G1Point; MAX_MSM_SIZE],
    scalars: [Fr; MAX_MSM_SIZE],
    len: usize,
}

// bb v6.1.0: honk_contract.hpp, computeSquares
// squares[i] = r^(2^i), not r^i
fn compute_squares(env: &Env, r: &Fr, log_n: usize) -> [Fr; CONST_PROOF_SIZE_LOG_N] {
    let mut squares = Fr::zero_array(env);
    squares[0] = r.clone();
    for i in 1..log_n {
        squares[i] = &squares[i - 1] * &squares[i - 1];
    }
    squares
}

// bb v6.1.0: honk_contract.hpp, computeFoldPosEvaluations
fn compute_fold_pos_evaluations(
    env: &Env,
    sumcheck_u_challenges: &[Fr; CONST_PROOF_SIZE_LOG_N],
    mut batched_eval_accumulator: Fr,
    gemini_evaluations: &[Fr; CONST_PROOF_SIZE_LOG_N],
    gemini_eval_challenge_powers: &[Fr; CONST_PROOF_SIZE_LOG_N],
    denominator_inverses: &[Fr],
    log_n: usize,
) -> [Fr; CONST_PROOF_SIZE_LOG_N] {
    let one = Fr::one(env);
    let two = Fr::from_u64(env, 2);
    let mut fold_pos_evaluations = Fr::zero_array(env);
    for ((((fold_pos, challenge_power), u), gemini_evaluation), denominator_inverse) in
        fold_pos_evaluations
            .iter_mut()
            .zip(gemini_eval_challenge_powers)
            .zip(sumcheck_u_challenges)
            .zip(gemini_evaluations)
            .zip(denominator_inverses)
            .take(log_n)
            .rev()
    {
        let batched_eval_round_acc = challenge_power * &batched_eval_accumulator * &two
            - &(gemini_evaluation * &(challenge_power * &(&one - u) - u));
        batched_eval_accumulator = batched_eval_round_acc * denominator_inverse;
        *fold_pos = batched_eval_accumulator.clone();
    }
    fold_pos_evaluations
}

// bb v6.1.0: honk_zk_contract.hpp, checkEvalsConsistency
fn check_evals_consistency(
    env: &Env,
    libra_poly_evals: &[Fr; LIBRA_EVALUATIONS],
    gemini_r: &Fr,
    u_challenges: &[Fr; CONST_PROOF_SIZE_LOG_N],
    libra_eval: &Fr,
    log_n: usize,
) -> Result<(), VerifyError> {
    let one = Fr::one(env);
    let vanishing_poly_eval = gemini_r.pow(SUBGROUP_SIZE as u64) - &one;
    if vanishing_poly_eval.is_zero() {
        return Err(VerifyError::GeminiChallengeInSubgroup);
    }

    let mut challenge_poly_lagrange = Fr::zero_array::<SUBGROUP_SIZE>(env);
    challenge_poly_lagrange[0] = one.clone();
    for (chunk, u) in challenge_poly_lagrange[1..]
        .as_chunks_mut::<LIBRA_UNIVARIATES_LENGTH>()
        .0
        .iter_mut()
        .zip(u_challenges)
        .take(log_n)
    {
        chunk[0] = one.clone();
        for idx in 1..LIBRA_UNIVARIATES_LENGTH {
            chunk[idx] = &chunk[idx - 1] * u;
        }
    }

    let generator_inverse = Fr::from_array(env, &SUBGROUP_GENERATOR_INVERSE);
    let mut root_power = one.clone();
    let mut denominators = Fr::zero_array::<SUBGROUP_SIZE>(env);
    for denominator in &mut denominators {
        *denominator = &root_power * gemini_r - &one;
        root_power = root_power * &generator_inverse;
    }
    let mut inverted = Fr::zero_array::<SUBGROUP_SIZE>(env);
    batch_inverse(&denominators, &mut inverted).map_err(|_| VerifyError::ConsistencyCheckFailed)?;
    let mut challenge_poly_eval = Fr::zero(env);
    for (lagrange, inverse) in challenge_poly_lagrange.iter().zip(&inverted) {
        challenge_poly_eval = challenge_poly_eval + &(lagrange * inverse);
    }

    let numerator = &vanishing_poly_eval * &Fr::from_u64(env, SUBGROUP_SIZE as u64).inverse();
    let challenge_poly_eval = challenge_poly_eval * &numerator;
    let lagrange_first = &inverted[0] * &numerator;
    let lagrange_last = &inverted[SUBGROUP_SIZE - 1] * &numerator;

    let mut diff = &lagrange_first * &libra_poly_evals[2];
    diff = diff
        + &((gemini_r - &generator_inverse)
            * &(&libra_poly_evals[1]
                - &libra_poly_evals[2]
                - &(&libra_poly_evals[0] * &challenge_poly_eval)));
    diff = diff + &(&lagrange_last * &(&libra_poly_evals[2] - libra_eval))
        - &(&vanishing_poly_eval * &libra_poly_evals[3]);
    if !diff.is_zero() {
        return Err(VerifyError::ConsistencyCheckFailed);
    }
    Ok(())
}

// bb v6.1.0: honk_contract.hpp, verifyShplemini, up to the batchMul call
pub fn batch_opening_claim(
    env: &Env,
    proof: &Proof,
    vk: &VerificationKey,
    tp: &Transcript,
) -> Result<BatchOpeningClaim, VerifyError> {
    if !(1..=CONST_PROOF_SIZE_LOG_N as u64).contains(&vk.log_circuit_size) {
        return Err(VerifyError::ShpleminiFailed);
    }
    let log_n = vk.log_circuit_size as usize;
    if proof.zk.is_some() || tp.libra_challenge.is_some() {
        return Err(VerifyError::NotImplemented);
    }
    let one = Fr::one(env);

    let squares = compute_squares(env, &tp.gemini_r, log_n);

    let mut scalars = Fr::zero_array::<MAX_MSM_SIZE>(env);
    let mut commitments: [G1Point; MAX_MSM_SIZE] = array::repeat(G1Point::infinity(env));

    let batch_size = 3 * log_n + 1;
    let mut denominators = Fr::zero_array::<MAX_INVERSIONS>(env);
    denominators[0] = &tp.shplonk_z - &squares[0];
    denominators[1] = &tp.shplonk_z + &squares[0];
    denominators[2] = tp.gemini_r.clone();
    for ((denominator, challenge_power), u) in denominators[3..3 + log_n]
        .iter_mut()
        .zip(&squares)
        .zip(&tp.sumcheck_u_challenges)
    {
        *denominator = challenge_power * &(&one - u) + u;
    }
    for ([pos, neg], square) in denominators[3 + log_n..batch_size]
        .as_chunks_mut::<2>()
        .0
        .iter_mut()
        .zip(&squares[1..])
    {
        *pos = &tp.shplonk_z - square;
        *neg = &tp.shplonk_z + square;
    }
    let mut inverted = Fr::zero_array::<MAX_INVERSIONS>(env);
    batch_inverse(&denominators[..batch_size], &mut inverted[..batch_size])
        .map_err(|_| VerifyError::ShpleminiFailed)?;
    if inverted[..batch_size].iter().any(Fr::is_zero) {
        return Err(VerifyError::ShpleminiFailed);
    }

    let pos_inverted_denominator = &inverted[0];
    let neg_inverted_denominator = &inverted[1];
    let unshifted_scalar = pos_inverted_denominator + &(&tp.shplonk_nu * neg_inverted_denominator);
    let shifted_scalar =
        &inverted[2] * &(pos_inverted_denominator - &(&tp.shplonk_nu * neg_inverted_denominator));

    scalars[0] = one.clone();
    commitments[0] = proof.shplonk_q.clone();

    let mut batching_challenge = one;
    let mut batched_evaluation = Fr::zero(env);
    let unshifted_scalar_neg = -&unshifted_scalar;
    let shifted_scalar_neg = -&shifted_scalar;
    for (scalar, evaluation) in scalars[1..=NUMBER_UNSHIFTED]
        .iter_mut()
        .zip(&proof.sumcheck_evaluations)
    {
        *scalar = &unshifted_scalar_neg * &batching_challenge;
        batched_evaluation = batched_evaluation + &(evaluation * &batching_challenge);
        batching_challenge = batching_challenge * &tp.rho;
    }
    for (scalar, evaluation) in scalars
        [SHIFTED_COMMITMENTS_START..SHIFTED_COMMITMENTS_START + NUMBER_TO_BE_SHIFTED]
        .iter_mut()
        .zip(&proof.sumcheck_evaluations[NUMBER_UNSHIFTED..])
    {
        *scalar = &*scalar + &(&shifted_scalar_neg * &batching_challenge);
        batched_evaluation = batched_evaluation + &(evaluation * &batching_challenge);
        batching_challenge = batching_challenge * &tp.rho;
    }

    commitments[1..=NUMBER_OF_PRECOMPUTED_ENTITIES].clone_from_slice(&vk.commitments);
    for (commitment, point) in commitments[1 + Wire::Wl.index()..].iter_mut().zip([
        &proof.w1,
        &proof.w2,
        &proof.w3,
        &proof.w4,
        &proof.z_perm,
        &proof.lookup_inverses,
        &proof.lookup_read_counts,
        &proof.lookup_read_tags,
    ]) {
        *commitment = point.clone();
    }

    let fold_pos_evaluations = compute_fold_pos_evaluations(
        env,
        &tp.sumcheck_u_challenges,
        batched_evaluation,
        &proof.gemini_a_evaluations,
        &squares,
        &inverted[3..3 + log_n],
        log_n,
    );

    let mut constant_term_accumulator = &fold_pos_evaluations[0] * pos_inverted_denominator;
    constant_term_accumulator = constant_term_accumulator
        + &(&proof.gemini_a_evaluations[0] * &tp.shplonk_nu * neg_inverted_denominator);

    batching_challenge = &tp.shplonk_nu * &tp.shplonk_nu;

    for (i, ([pos_inverted_denominator, neg_inverted_denominator], fold_comm)) in inverted
        [3 + log_n..batch_size]
        .as_chunks::<2>()
        .0
        .iter()
        .zip(&proof.gemini_fold_comms[..log_n - 1])
        .enumerate()
    {
        let scaling_factor_pos = &batching_challenge * pos_inverted_denominator;
        let scaling_factor_neg = &batching_challenge * &tp.shplonk_nu * neg_inverted_denominator;
        scalars[NUMBER_UNSHIFTED + 1 + i] = -&scaling_factor_neg + &(-&scaling_factor_pos);

        let accum_contribution = &scaling_factor_neg * &proof.gemini_a_evaluations[i + 1];
        let accum_contribution =
            accum_contribution + &(&scaling_factor_pos * &fold_pos_evaluations[i + 1]);
        constant_term_accumulator = constant_term_accumulator + &accum_contribution;
        batching_challenge = batching_challenge * &tp.shplonk_nu * &tp.shplonk_nu;

        commitments[NUMBER_UNSHIFTED + 1 + i] = fold_comm.clone();
    }

    commitments[NUMBER_UNSHIFTED + log_n] = G1Point::generator(env);
    scalars[NUMBER_UNSHIFTED + log_n] = constant_term_accumulator;

    commitments[NUMBER_UNSHIFTED + log_n + 1] = proof.kzg_quotient.clone();
    scalars[NUMBER_UNSHIFTED + log_n + 1] = tp.shplonk_z.clone();

    Ok(BatchOpeningClaim {
        commitments,
        scalars,
        len: Flavour::NonZk.msm_size(log_n),
    })
}

// bb v6.1.0: honk_contract.hpp, verifyShplemini, the batchMul call and negateInplace
pub fn verify_shplemini(
    env: &Env,
    proof: &Proof,
    vk: &VerificationKey,
    tp: &Transcript,
) -> Result<(G1Point, G1Point), VerifyError> {
    let claim = batch_opening_claim(env, proof, vk, tp)?;
    let p0 = G1Point(
        g1_msm(
            env,
            &claim.commitments[..claim.len],
            &claim.scalars[..claim.len],
        )
        .map_err(|_| VerifyError::ShpleminiFailed)?,
    );
    let p1 = G1Point(-&proof.kzg_quotient.0);
    Ok((p0, p1))
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use crate::{
        ec::pairing_check,
        test_support::{reference_inputs, sumcheck_evaluation, word, zero_inputs},
        types::{
            ZkProof, FIELD_ELEMENT_SIZE, GROUP_ELEMENT_SIZE, NUMBER_OF_ENTITIES,
            NUMBER_OF_ENTITIES_ZK, NUMBER_OF_WITNESS_ENTITIES, NUM_MASKING_POLYNOMIALS,
            PAIRING_POINTS_SIZE,
        },
        vk::load_vk_from_bytes,
    };
    use soroban_sdk::Bytes;
    use std::vec::Vec;
    use ultrahonk_test_utils::{circuits, Fixture, Flavour as FixtureFlavour};

    /// `reference_inputs` with bb's key, the opening part of the proof and the
    /// opening challenges.
    fn opening_inputs(env: &Env, f: &Fixture) -> (Proof, Transcript, VerificationKey) {
        let r = &f.reference;
        let log_n = r.log_n();
        let flavour = if f.proof.len() == Flavour::Zk.proof_bytes(log_n) {
            Flavour::Zk
        } else {
            Flavour::NonZk
        };
        let (mut proof, mut tp, _) = reference_inputs(env, f, flavour);
        let vk = load_vk_from_bytes(env, &Bytes::from_slice(env, &f.vk)).expect("bb's key");
        let point = |offset: usize| {
            let bytes = f.proof[offset..offset + GROUP_ELEMENT_SIZE]
                .try_into()
                .unwrap();
            G1Point::try_from_bytes(env, bytes).expect("proof point")
        };

        let masking = match flavour {
            Flavour::NonZk => 0,
            Flavour::Zk => NUM_MASKING_POLYNOMIALS,
        };
        let witness = PAIRING_POINTS_SIZE * FIELD_ELEMENT_SIZE + masking * GROUP_ELEMENT_SIZE;
        [
            proof.w1,
            proof.w2,
            proof.w3,
            proof.lookup_read_counts,
            proof.lookup_read_tags,
            proof.w4,
            proof.lookup_inverses,
            proof.z_perm,
        ] = array::from_fn(|k| point(witness + GROUP_ELEMENT_SIZE * k));

        let fold_comms = match &mut proof.zk {
            None => sumcheck_evaluation(flavour, log_n, NUMBER_OF_ENTITIES),
            Some(zk) => {
                let libra_commitments =
                    sumcheck_evaluation(flavour, log_n, NUMBER_OF_ENTITIES_ZK + 1);
                zk.gemini_masking_poly = point(PAIRING_POINTS_SIZE * FIELD_ELEMENT_SIZE);
                zk.libra_commitments = [
                    point(witness + NUMBER_OF_WITNESS_ENTITIES * GROUP_ELEMENT_SIZE),
                    point(libra_commitments),
                    point(libra_commitments + GROUP_ELEMENT_SIZE),
                ];
                libra_commitments + 2 * GROUP_ELEMENT_SIZE
            }
        };
        for (k, comm) in proof
            .gemini_fold_comms
            .iter_mut()
            .take(log_n - 1)
            .enumerate()
        {
            *comm = point(fold_comms + GROUP_ELEMENT_SIZE * k);
        }
        let a_evaluations = fold_comms + GROUP_ELEMENT_SIZE * (log_n - 1);
        for (k, a) in proof
            .gemini_a_evaluations
            .iter_mut()
            .take(log_n)
            .enumerate()
        {
            *a = word(env, &f.proof, a_evaluations + FIELD_ELEMENT_SIZE * k);
        }
        let mut shplonk_q = a_evaluations + FIELD_ELEMENT_SIZE * log_n;
        if let Some(zk) = &mut proof.zk {
            zk.libra_poly_evals =
                array::from_fn(|k| word(env, &f.proof, shplonk_q + FIELD_ELEMENT_SIZE * k));
            shplonk_q += FIELD_ELEMENT_SIZE * LIBRA_EVALUATIONS;
        }
        proof.shplonk_q = point(shplonk_q);
        proof.kzg_quotient = point(shplonk_q + GROUP_ELEMENT_SIZE);
        assert_eq!(shplonk_q + 2 * GROUP_ELEMENT_SIZE, f.proof.len());

        let fr = |path| Fr::from_array(env, &r.word(path));
        tp.rho = fr("challenges.rho");
        tp.gemini_r = fr("challenges.geminiR");
        tp.shplonk_nu = fr("challenges.shplonkNu");
        tp.shplonk_z = fr("challenges.shplonkZ");
        (proof, tp, vk)
    }

    /// `zero_inputs` with r = 3, z = 5 and u_i = 7 for the first `log_n`
    /// rounds, so that no denominator is zero.
    fn synthetic_inputs(env: &Env, log_n: usize) -> (Proof, Transcript, VerificationKey) {
        let (proof, mut tp, vk) = zero_inputs(env, Flavour::NonZk, log_n);
        tp.gemini_r = Fr::from_u64(env, 3);
        tp.shplonk_z = Fr::from_u64(env, 5);
        for u in tp.sumcheck_u_challenges.iter_mut().take(log_n) {
            *u = Fr::from_u64(env, 7);
        }
        (proof, tp, vk)
    }

    /// The values bb inverts, in bb's call order: z − r, z + r, r, the fold
    /// denominators from round `log_n` down to 1, then z ∓ r^(2^(i+1)).
    fn denominators(env: &Env, tp: &Transcript, log_n: usize) -> Vec<Fr> {
        let one = Fr::one(env);
        let z = &tp.shplonk_z;
        let power = |i: usize| tp.gemini_r.pow(1 << i);
        let mut values = Vec::from([z - &power(0), z + &power(0), tp.gemini_r.clone()]);
        for i in (1..=log_n).rev() {
            let u = &tp.sumcheck_u_challenges[i - 1];
            values.push(&power(i - 1) * &(&one - u) + u);
        }
        for i in 0..log_n - 1 {
            values.push(z - &power(i + 1));
            values.push(z + &power(i + 1));
        }
        values
    }

    #[test]
    fn non_zk_opening_claim_matches_bb() {
        for circuit in circuits() {
            let env = Env::default();
            let f = Fixture::load(&circuit, FixtureFlavour::NonZk);
            let r = &f.reference;
            let log_n = r.log_n();
            let fr = |w: &[u8; 32]| Fr::from_array(&env, w);
            let (proof, tp, vk) = opening_inputs(&env, &f);

            let powers = r.words("shplemini.powersOfEvaluationChallenge");
            assert_eq!(powers.len(), log_n, "{circuit}");
            let squares = compute_squares(&env, &tp.gemini_r, log_n);
            for (k, power) in powers.iter().enumerate() {
                assert_eq!(squares[k], fr(power), "{circuit} square {k}");
            }

            let claim = batch_opening_claim(&env, &proof, &vk, &tp)
                .unwrap_or_else(|e| panic!("{circuit}: {e:?}"));
            let scalars = r.words("shplemini.scalars");
            let commitments = r.points("shplemini.commitments");
            assert_eq!(claim.len, NUMBER_UNSHIFTED + log_n + 2, "{circuit}");
            assert_eq!(claim.len, scalars.len(), "{circuit}");
            assert_eq!(claim.len, commitments.len(), "{circuit}");
            for (k, (scalar, commitment)) in scalars.iter().zip(&commitments).enumerate() {
                assert_eq!(claim.scalars[k], fr(scalar), "{circuit} scalar {k}");
                assert_eq!(
                    claim.commitments[k].to_bytes(),
                    *commitment,
                    "{circuit} commitment {k}"
                );
            }
            assert_eq!(
                claim.scalars[1],
                -fr(&r.word("shplemini.unshiftedScalar")),
                "{circuit}"
            );
            assert_eq!(
                claim.scalars[NUMBER_UNSHIFTED + log_n],
                fr(&r.word("shplemini.constantTermAccumulator")),
                "{circuit}"
            );
        }
    }

    #[test]
    fn log_n_out_of_range_is_rejected() {
        let env = Env::default();
        let (proof, tp, mut vk) = synthetic_inputs(&env, CONST_PROOF_SIZE_LOG_N);
        for (log_circuit_size, expected) in [
            (0, Err(VerifyError::ShpleminiFailed)),
            (26, Err(VerifyError::ShpleminiFailed)),
            ((1 << 32) + 5, Err(VerifyError::ShpleminiFailed)),
            (1, Ok(())),
            (25, Ok(())),
        ] {
            vk.log_circuit_size = log_circuit_size;
            let result = batch_opening_claim(&env, &proof, &vk, &tp).map(|_| ());
            assert_eq!(result, expected, "log_circuit_size {log_circuit_size}");
        }
    }

    /// At log n 1 there is no fold round, and the generator carries
    /// A₀(r)/(z − r) + ν·A₀(−r)/(z + r), where
    /// A₀(r) = (2rE − A₀(−r)·(r(1 − u) − u)) / (r(1 − u) + u).
    #[test]
    fn log_n_one_has_no_fold_round() {
        let env = Env::default();
        let fr = |x: u64| Fr::from_u64(&env, x);
        let (mut proof, mut tp, vk) = synthetic_inputs(&env, 1);
        proof.sumcheck_evaluations[0] = fr(13);
        proof.gemini_a_evaluations[0] = fr(17);
        tp.shplonk_nu = fr(11);
        // r = 3, z = 5, u = 7, E = 13: A₀(r) = (78 + 17·25) / −11.
        let fold_pos = -fr(503) * fr(11).inverse();
        let expected = fold_pos * fr(2).inverse() + fr(17) * fr(11) * fr(8).inverse();

        let claim = batch_opening_claim(&env, &proof, &vk, &tp).expect("log n 1");
        assert_eq!(claim.len, NUMBER_UNSHIFTED + 3);
        assert_eq!(
            claim.commitments[NUMBER_UNSHIFTED + 1],
            G1Point::generator(&env)
        );
        assert_eq!(claim.scalars[NUMBER_UNSHIFTED + 1], expected);
    }

    #[test]
    fn zero_denominator_is_rejected() {
        let env = Env::default();
        let log_n = 5;
        let fr = |x: u64| Fr::from_u64(&env, x);
        // r^(2^4) for r = 3, the last fold power at log n 5.
        let c = fr(3).pow(1 << 4);
        // (case, r, z, one changed u challenge)
        let cases = [
            ("z = r", fr(3), fr(3), None),
            ("z = -r", fr(3), -fr(3), None),
            ("r = 0", fr(0), fr(5), None),
            ("r = 2, u_0 = 2", fr(2), fr(5), Some((0, fr(2)))),
            (
                "u_4 = c/(c - 1)",
                fr(3),
                fr(5),
                Some((4, &c * &(&c - &fr(1)).inverse())),
            ),
            ("r = 2, z = 4", fr(2), fr(4), None),
            ("z = r^(2^4)", fr(3), c.clone(), None),
            ("z = -r^(2^4)", fr(3), -&c, None),
            ("r = 2, z = -4", fr(2), -fr(4), None),
        ];
        for (name, r, z, u) in cases {
            let (proof, mut tp, vk) = synthetic_inputs(&env, log_n);
            tp.gemini_r = r;
            tp.shplonk_z = z;
            if let Some((i, u)) = u {
                tp.sumcheck_u_challenges[i] = u;
            }
            let values = denominators(&env, &tp, log_n);
            assert_eq!(values.len(), 3 * log_n + 1, "{name}");
            assert_eq!(values.iter().filter(|v| v.is_zero()).count(), 1, "{name}");

            let result = batch_opening_claim(&env, &proof, &vk, &tp).map(|_| ());
            assert_eq!(result, Err(VerifyError::ShpleminiFailed), "{name}");
        }
    }

    #[test]
    fn zk_data_is_not_implemented() {
        let env = Env::default();
        let (proof, tp, vk) = synthetic_inputs(&env, 5);
        assert_eq!(
            batch_opening_claim(&env, &proof, &vk, &tp).map(|_| ()),
            Ok(())
        );

        let mut zk_proof = proof.clone();
        zk_proof.zk = zero_inputs(&env, Flavour::Zk, 5).0.zk;
        let result = batch_opening_claim(&env, &zk_proof, &vk, &tp).map(|_| ());
        assert_eq!(result, Err(VerifyError::NotImplemented));

        let mut zk_tp = tp.clone();
        zk_tp.libra_challenge = Some(Fr::one(&env));
        let result = batch_opening_claim(&env, &proof, &vk, &zk_tp).map(|_| ());
        assert_eq!(result, Err(VerifyError::NotImplemented));
    }

    #[test]
    fn non_zk_pairing_points_match_bb() {
        let mut branches = [false; 2];
        for circuit in circuits() {
            let env = Env::default();
            let f = Fixture::load(&circuit, FixtureFlavour::NonZk);
            let r = &f.reference;
            let default = r.flag("shplemini.pairingPointsDefault");
            branches[usize::from(default)] = true;
            let (p0_path, p1_path) = if default {
                ("shplemini.P0", "shplemini.P1")
            } else {
                ("shplemini.fold.P0BeforeFold", "shplemini.fold.P1BeforeFold")
            };
            let (proof, tp, vk) = opening_inputs(&env, &f);

            let (p0, p1) = verify_shplemini(&env, &proof, &vk, &tp)
                .unwrap_or_else(|e| panic!("{circuit}: {e:?}"));
            assert_eq!(p0.to_bytes(), r.point(p0_path), "{circuit} P0");
            assert_eq!(p1.to_bytes(), r.point(p1_path), "{circuit} P1");
            assert!(
                pairing_check(&env, p0.as_bn254(), p1.as_bn254()),
                "{circuit} pairing"
            );
        }
        assert_eq!(branches, [true; 2], "[folded, default] circuits seen");
    }

    #[test]
    fn shifted_kzg_quotient_fails_pairing() {
        for circuit in ["simple_circuit", "coverage"] {
            let env = Env::default();
            let f = Fixture::load(circuit, FixtureFlavour::NonZk);
            let (mut proof, tp, vk) = opening_inputs(&env, &f);
            proof.kzg_quotient = G1Point(proof.kzg_quotient.0 + G1Point::generator(&env).0);

            let (p0, p1) = verify_shplemini(&env, &proof, &vk, &tp).expect(circuit);
            assert!(
                !pairing_check(&env, p0.as_bn254(), p1.as_bn254()),
                "{circuit}"
            );
        }
    }

    #[test]
    fn negated_last_fold_commitment_fails_pairing() {
        for circuit in ["simple_circuit", "coverage"] {
            let env = Env::default();
            let f = Fixture::load(circuit, FixtureFlavour::NonZk);
            let (mut proof, tp, vk) = opening_inputs(&env, &f);
            let last = &mut proof.gemini_fold_comms[f.reference.log_n() - 2];
            *last = G1Point(-&last.0);

            let (p0, p1) = verify_shplemini(&env, &proof, &vk, &tp).expect(circuit);
            assert!(
                !pairing_check(&env, p0.as_bn254(), p1.as_bn254()),
                "{circuit}: with r fixed the pairing fails; in a full verify r changes \
                 too, and the result is still ShpleminiFailed"
            );
        }
    }

    #[test]
    fn kzg_quotient_at_infinity_gives_p1_at_infinity() {
        let env = Env::default();
        let f = Fixture::load("simple_circuit", FixtureFlavour::NonZk);
        let (mut proof, tp, vk) = opening_inputs(&env, &f);
        proof.kzg_quotient = G1Point::infinity(&env);

        let (_, p1) = verify_shplemini(&env, &proof, &vk, &tp).expect("kzg = O");
        assert_eq!(p1.to_bytes(), [0; 64]);
    }

    fn consistency(
        env: &Env,
        zk: &ZkProof,
        tp: &Transcript,
        log_n: usize,
    ) -> Result<(), VerifyError> {
        check_evals_consistency(
            env,
            &zk.libra_poly_evals,
            &tp.gemini_r,
            &tp.sumcheck_u_challenges,
            &zk.libra_evaluation,
            log_n,
        )
    }

    /// `check_evals_consistency` with zero Libra values and u_i = 7 for the
    /// first `log_n` rounds.
    fn zero_libra_consistency(env: &Env, r: Fr, log_n: usize) -> Result<(), VerifyError> {
        let u = array::from_fn(|i| Fr::from_u64(env, if i < log_n { 7 } else { 0 }));
        check_evals_consistency(env, &Fr::zero_array(env), &r, &u, &Fr::zero(env), log_n)
    }

    #[test]
    fn subgroup_generator_inverse_has_order_256() {
        let env = Env::default();
        let h = Fr::from_array(&env, &SUBGROUP_GENERATOR_INVERSE);
        assert_eq!(h.pow(SUBGROUP_SIZE as u64), Fr::one(&env));
        assert_eq!(h.pow(SUBGROUP_SIZE as u64 / 2), Fr::minus_one(&env));
    }

    #[test]
    fn evals_consistency_holds_for_bb_proofs() {
        for circuit in circuits() {
            let env = Env::default();
            let f = Fixture::load(&circuit, FixtureFlavour::Zk);
            let (proof, tp, _) = opening_inputs(&env, &f);
            let zk = proof.zk.as_ref().expect("ZK proof");
            assert_eq!(
                consistency(&env, zk, &tp, f.reference.log_n()),
                Ok(()),
                "{circuit}"
            );
        }
    }

    #[test]
    fn tampered_libra_value_fails_consistency() {
        let failed = Err(VerifyError::ConsistencyCheckFailed);
        for circuit in circuits() {
            let env = Env::default();
            let f = Fixture::load(&circuit, FixtureFlavour::Zk);
            let log_n = f.reference.log_n();
            let (proof, tp, _) = opening_inputs(&env, &f);
            let zk = proof.zk.expect("ZK proof");
            let bump = |x: &Fr| x + &Fr::one(&env);
            assert_eq!(consistency(&env, &zk, &tp, log_n), Ok(()), "{circuit}");

            for k in 0..LIBRA_EVALUATIONS {
                let mut tampered = zk.clone();
                tampered.libra_poly_evals[k] = bump(&zk.libra_poly_evals[k]);
                let result = consistency(&env, &tampered, &tp, log_n);
                assert_eq!(result, failed, "{circuit} libra_poly_evals[{k}]");
            }
            let mut tampered = zk.clone();
            tampered.libra_evaluation = bump(&zk.libra_evaluation);
            let result = consistency(&env, &tampered, &tp, log_n);
            assert_eq!(result, failed, "{circuit} libra_evaluation");

            let mut tampered = tp.clone();
            tampered.gemini_r = bump(&tp.gemini_r);
            let result = consistency(&env, &zk, &tampered, log_n);
            assert_eq!(result, failed, "{circuit} gemini_r");

            let mut tampered = tp.clone();
            tampered.sumcheck_u_challenges[log_n - 1] = bump(&tp.sumcheck_u_challenges[log_n - 1]);
            let result = consistency(&env, &zk, &tampered, log_n);
            assert_eq!(result, failed, "{circuit} u[log_n - 1]");
        }
    }

    #[test]
    fn gemini_challenge_in_subgroup_is_rejected() {
        let env = Env::default();
        let h = Fr::from_array(&env, &SUBGROUP_GENERATOR_INVERSE);
        for (name, r) in [
            ("1", Fr::one(&env)),
            ("g", h.inverse()),
            ("g^-1", h),
            ("-1", Fr::minus_one(&env)),
        ] {
            assert_eq!(
                zero_libra_consistency(&env, r, 5),
                Err(VerifyError::GeminiChallengeInSubgroup),
                "r = {name}"
            );
        }
    }

    /// bb accepts r = 0 here: Z_H(0) = −1 and every denominator is −1. The
    /// opening claim rejects it at the r⁻¹ inversion.
    #[test]
    fn consistency_check_bounds() {
        let env = Env::default();
        let fr = |x: u64| Fr::from_u64(&env, x);
        for (r, log_n) in [(fr(3), 1), (fr(3), CONST_PROOF_SIZE_LOG_N), (fr(0), 5)] {
            assert_eq!(
                zero_libra_consistency(&env, r, log_n),
                Ok(()),
                "log n {log_n}"
            );
        }
    }
}
