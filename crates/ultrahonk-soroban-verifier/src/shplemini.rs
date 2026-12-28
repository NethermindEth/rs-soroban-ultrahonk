use core::array;

use crate::{
    ec::g1_msm,
    field::{batch_inverse, Fr},
    types::{
        G1Point, Proof, Transcript, VerificationKey, Wire, Word, CONST_PROOF_SIZE_LOG_N,
        LIBRA_COMMITMENTS, LIBRA_EVALUATIONS, LIBRA_UNIVARIATES_LENGTH,
        NUMBER_OF_PRECOMPUTED_ENTITIES, NUMBER_TO_BE_SHIFTED, NUMBER_UNSHIFTED,
        NUM_MASKING_POLYNOMIALS, NUM_SMALL_IPA_OPENING_CLAIMS, SMALL_IPA_BOUNDARY_OPENING_IDX,
        SUBGROUP_SIZE,
    },
    verifier::VerifyError,
    Flavour,
};
use soroban_sdk::Env;

const MAX_MSM_SIZE: usize = Flavour::Zk.msm_size(CONST_PROOF_SIZE_LOG_N);
const MAX_INVERSIONS: usize = 2 * CONST_PROOF_SIZE_LOG_N + 3;
const MAX_CHALLENGE_POLY_TERMS: usize = challenge_poly_terms(CONST_PROOF_SIZE_LOG_N);
// bb v6.1.0: honk_zk_contract.hpp, SUBGROUP_GENERATOR and SUBGROUP_GENERATOR_INVERSE
const SUBGROUP_GENERATOR: Word = [
    0x07, 0xb0, 0xc5, 0x61, 0xa6, 0x14, 0x84, 0x04, 0xf0, 0x86, 0x20, 0x4a, 0x9f, 0x36, 0xff, 0xb0,
    0x61, 0x79, 0x42, 0x54, 0x67, 0x50, 0xf2, 0x30, 0xc8, 0x93, 0x61, 0x91, 0x74, 0xa5, 0x7a, 0x76,
];
const SUBGROUP_GENERATOR_INVERSE: Word = [
    0x20, 0x4b, 0xd3, 0x27, 0x74, 0x22, 0xfa, 0xd3, 0x64, 0x75, 0x1a, 0xd9, 0x38, 0xe2, 0xb5, 0xe6,
    0xa5, 0x4c, 0xf8, 0xc6, 0x87, 0x12, 0x84, 0x8a, 0x69, 0x2c, 0x55, 0x3d, 0x03, 0x29, 0xf5, 0xd6,
];

pub(crate) struct BatchOpeningClaim {
    commitments: [G1Point; MAX_MSM_SIZE],
    scalars: [Fr; MAX_MSM_SIZE],
    len: usize,
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, computeSquares
// squares[i] = r^(2^i), not r^i
fn compute_squares(env: &Env, r: &Fr, log_n: usize) -> [Fr; CONST_PROOF_SIZE_LOG_N + 1] {
    let mut squares = Fr::zero_array(env);
    squares[0] = r.clone();
    for i in 1..=log_n {
        squares[i] = &squares[i - 1] * &squares[i - 1];
    }
    squares
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, computeFoldPosEvaluations
fn compute_fold_pos_evaluations(
    env: &Env,
    sumcheck_u_challenges: &[Fr; CONST_PROOF_SIZE_LOG_N],
    mut batched_eval_accumulator: Fr,
    gemini_evaluations: &[Fr; CONST_PROOF_SIZE_LOG_N],
    gemini_eval_challenge_powers: &[Fr; CONST_PROOF_SIZE_LOG_N + 1],
    power_one_minus_u: &[Fr; CONST_PROOF_SIZE_LOG_N],
    denominator_inverses: &[Fr],
) -> [Fr; CONST_PROOF_SIZE_LOG_N] {
    let mut fold_pos_evaluations = Fr::zero_array(env);
    for (
        ((((fold_pos, challenge_power), u), gemini_evaluation), power_one_minus_u),
        denominator_inverse,
    ) in fold_pos_evaluations
        .iter_mut()
        .zip(gemini_eval_challenge_powers)
        .zip(sumcheck_u_challenges)
        .zip(gemini_evaluations)
        .zip(power_one_minus_u)
        .zip(denominator_inverses)
        .rev()
    {
        let product = challenge_power * &batched_eval_accumulator;
        let batched_eval_round_acc =
            &product + &product - &(gemini_evaluation * &(power_one_minus_u - u));
        batched_eval_accumulator = batched_eval_round_acc * denominator_inverse;
        *fold_pos = batched_eval_accumulator.clone();
    }
    fold_pos_evaluations
}

/// Non-zero Lagrange coefficients of the challenge polynomial: a leading one, then the
/// powers of each round's challenge. The other coefficients, up to `SUBGROUP_SIZE`, are zero.
const fn challenge_poly_terms(log_n: usize) -> usize {
    1 + LIBRA_UNIVARIATES_LENGTH * log_n
}

/// Evaluations at `gemini_r` that the consistency check combines, under bb's names.
#[derive(Debug, PartialEq)]
struct ConsistencyEvals {
    vanishing_poly_eval: Fr,
    challenge_poly_eval: Fr,
    lagrange_first: Fr,
    lagrange_last: Fr,
}

/// Computes the evaluations at `gemini_r`. Rejects a `gemini_r` in the subgroup, so no
/// denominator is zero.
// bb v6.1.0: honk_zk_contract.hpp, checkEvalsConsistency, up to lagrangeLast
fn consistency_evals(
    env: &Env,
    gemini_r: &Fr,
    u_challenges: &[Fr; CONST_PROOF_SIZE_LOG_N],
    log_n: usize,
) -> Result<ConsistencyEvals, VerifyError> {
    let one = Fr::one(env);
    let vanishing_poly_eval = gemini_r.pow(SUBGROUP_SIZE as u64) - &one;
    if vanishing_poly_eval.is_zero() {
        return Err(VerifyError::GeminiChallengeInSubgroup);
    }

    let terms = challenge_poly_terms(log_n.min(CONST_PROOF_SIZE_LOG_N));
    let mut challenge_poly_lagrange = Fr::zero_array::<MAX_CHALLENGE_POLY_TERMS>(env);
    challenge_poly_lagrange[0] = one.clone();
    for (chunk, u) in challenge_poly_lagrange[1..terms]
        .as_chunks_mut::<LIBRA_UNIVARIATES_LENGTH>()
        .0
        .iter_mut()
        .zip(u_challenges)
    {
        chunk[0] = one.clone();
        for idx in 1..LIBRA_UNIVARIATES_LENGTH {
            chunk[idx] = &chunk[idx - 1] * u;
        }
    }

    // The last denominator follows the others, at index `terms`. The subgroup's order is
    // SUBGROUP_SIZE, so its root power g^-(SUBGROUP_SIZE - 1) is g.
    let generator_inverse = Fr::from_array(env, &SUBGROUP_GENERATOR_INVERSE);
    let mut root_power = one.clone();
    let mut denominators = Fr::zero_array::<{ MAX_CHALLENGE_POLY_TERMS + 1 }>(env);
    for denominator in &mut denominators[..terms] {
        *denominator = &root_power * gemini_r - &one;
        root_power = root_power * &generator_inverse;
    }
    denominators[terms] = Fr::from_array(env, &SUBGROUP_GENERATOR) * gemini_r - &one;
    let mut inverted = Fr::zero_array::<{ MAX_CHALLENGE_POLY_TERMS + 1 }>(env);
    batch_inverse(&denominators[..=terms], &mut inverted[..=terms])
        .map_err(|_| VerifyError::ConsistencyCheckFailed)?;
    let mut challenge_poly_eval = Fr::zero(env);
    for (lagrange, inverse) in challenge_poly_lagrange[..terms].iter().zip(&inverted) {
        challenge_poly_eval = challenge_poly_eval + &(lagrange * inverse);
    }

    let numerator = &vanishing_poly_eval * &Fr::from_u64(env, SUBGROUP_SIZE as u64).inverse();
    Ok(ConsistencyEvals {
        challenge_poly_eval: challenge_poly_eval * &numerator,
        lagrange_first: &inverted[0] * &numerator,
        lagrange_last: &inverted[terms] * &numerator,
        vanishing_poly_eval,
    })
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
    let ConsistencyEvals {
        vanishing_poly_eval,
        challenge_poly_eval,
        lagrange_first,
        lagrange_last,
    } = consistency_evals(env, gemini_r, u_challenges, log_n)?;

    let generator_inverse = Fr::from_array(env, &SUBGROUP_GENERATOR_INVERSE);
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

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, verifyShplemini, up to the batchMul call
pub(crate) fn batch_opening_claim(
    env: &Env,
    proof: &Proof,
    vk: &VerificationKey,
    tp: &Transcript,
) -> Result<BatchOpeningClaim, VerifyError> {
    let log_n = usize::try_from(vk.log_circuit_size).map_err(|_| VerifyError::ShpleminiFailed)?;
    if !(1..=CONST_PROOF_SIZE_LOG_N).contains(&log_n) {
        return Err(VerifyError::ShpleminiFailed);
    }
    let zk = proof.zk.as_ref();
    let (flavour, masking) = match zk {
        None => (Flavour::NonZk, 0),
        Some(_) => (Flavour::Zk, NUM_MASKING_POLYNOMIALS),
    };
    let one = Fr::one(env);

    let squares = compute_squares(env, &tp.gemini_r, log_n);

    let mut scalars = Fr::zero_array::<MAX_MSM_SIZE>(env);
    let mut commitments: [G1Point; MAX_MSM_SIZE] = array::repeat(G1Point::infinity(env));

    // 1/(z - a) and 1/(z + a) come from the one inverse of z^2 - a^2, for each a = r^(2^i).
    let z = &tp.shplonk_z;
    let z_squared = z * z;
    let fold_end = 2 * log_n + 1;
    let mut denominators = Fr::zero_array::<MAX_INVERSIONS>(env);
    denominators[0] = tp.gemini_r.clone();
    let mut power_one_minus_u = Fr::zero_array(env);
    for (((denominator, product), challenge_power), u) in denominators[1..1 + log_n]
        .iter_mut()
        .zip(&mut power_one_minus_u)
        .zip(&squares)
        .zip(&tp.sumcheck_u_challenges)
    {
        *product = challenge_power * &(&one - u);
        *denominator = &*product + u;
    }
    for (denominator, square) in denominators[1 + log_n..fold_end]
        .iter_mut()
        .zip(&squares[1..])
    {
        *denominator = &z_squared - square;
    }
    let batch_size = match zk {
        None => fold_end,
        Some(_) => {
            let generator = Fr::from_array(env, &SUBGROUP_GENERATOR);
            denominators[fold_end] = z - &(&generator * &tp.gemini_r);
            denominators[fold_end + 1] = z - &one;
            fold_end + 2
        }
    };
    let mut inverted = Fr::zero_array::<MAX_INVERSIONS>(env);
    batch_inverse(&denominators[..batch_size], &mut inverted[..batch_size])
        .map_err(|_| VerifyError::ShpleminiFailed)?;
    if inverted[..batch_size].iter().any(Fr::is_zero) {
        return Err(VerifyError::ShpleminiFailed);
    }

    let pair_inverses = &inverted[1 + log_n..fold_end];
    let pos_inverted_denominator = &pair_inverses[0] * (z + &squares[0]);
    let neg_inverted_denominator = &pair_inverses[0] * (z - &squares[0]);
    let nu_neg = &tp.shplonk_nu * &neg_inverted_denominator;
    let unshifted_scalar = &pos_inverted_denominator + &nu_neg;
    let shifted_scalar = &inverted[0] * &(&pos_inverted_denominator - &nu_neg);

    scalars[0] = one.clone();
    commitments[0] = proof.shplonk_q.clone();

    let mut batching_challenge = one;
    let mut batched_evaluation = Fr::zero(env);
    let unshifted_scalar_neg = -&unshifted_scalar;
    let shifted_scalar_neg = -&shifted_scalar;
    let evaluations = zk
        .map(|zk| &zk.gemini_masking_eval)
        .into_iter()
        .chain(&proof.sumcheck_evaluations[..NUMBER_UNSHIFTED]);
    for (scalar, evaluation) in scalars[1..=flavour.number_unshifted()]
        .iter_mut()
        .zip(evaluations)
    {
        *scalar = &unshifted_scalar_neg * &batching_challenge;
        batched_evaluation = batched_evaluation + &(evaluation * &batching_challenge);
        batching_challenge = batching_challenge * &tp.rho;
    }
    let shifted_commitments_start = 1 + masking + Wire::Wl.index();
    for (scalar, evaluation) in scalars
        [shifted_commitments_start..shifted_commitments_start + NUMBER_TO_BE_SHIFTED]
        .iter_mut()
        .zip(&proof.sumcheck_evaluations[NUMBER_UNSHIFTED..])
    {
        *scalar = &*scalar + &(&shifted_scalar_neg * &batching_challenge);
        batched_evaluation = batched_evaluation + &(evaluation * &batching_challenge);
        batching_challenge = batching_challenge * &tp.rho;
    }

    if let Some(zk) = zk {
        commitments[1] = zk.gemini_masking_poly.clone();
    }
    commitments[1 + masking..=masking + NUMBER_OF_PRECOMPUTED_ENTITIES]
        .clone_from_slice(&vk.commitments);
    for (commitment, point) in commitments[1 + masking + Wire::Wl.index()..]
        .iter_mut()
        .zip([
            &proof.w1,
            &proof.w2,
            &proof.w3,
            &proof.w4,
            &proof.z_perm,
            &proof.lookup_inverses,
            &proof.lookup_read_counts,
            &proof.lookup_read_tags,
        ])
    {
        *commitment = point.clone();
    }

    let fold_pos_evaluations = compute_fold_pos_evaluations(
        env,
        &tp.sumcheck_u_challenges,
        batched_evaluation,
        &proof.gemini_a_evaluations,
        &squares,
        &power_one_minus_u,
        &inverted[1..1 + log_n],
    );

    let mut constant_term_accumulator = &fold_pos_evaluations[0] * &pos_inverted_denominator;
    constant_term_accumulator =
        constant_term_accumulator + &(&proof.gemini_a_evaluations[0] * &nu_neg);

    let nu_squared = &tp.shplonk_nu * &tp.shplonk_nu;
    batching_challenge = nu_squared.clone();

    for (i, ((pair_inverse, square), fold_comm)) in pair_inverses[1..]
        .iter()
        .zip(&squares[1..])
        .zip(&proof.gemini_fold_comms[..log_n - 1])
        .enumerate()
    {
        let scaling_factor = &batching_challenge * pair_inverse;
        let scaling_factor_pos = &scaling_factor * (z + square);
        let scaling_factor_neg = &scaling_factor * &tp.shplonk_nu * (z - square);
        scalars[flavour.number_unshifted() + 1 + i] =
            -&scaling_factor_neg + &(-&scaling_factor_pos);

        let accum_contribution = &scaling_factor_neg * &proof.gemini_a_evaluations[i + 1];
        let accum_contribution =
            accum_contribution + &(&scaling_factor_pos * &fold_pos_evaluations[i + 1]);
        constant_term_accumulator = constant_term_accumulator + &accum_contribution;
        batching_challenge = batching_challenge * &nu_squared;

        commitments[flavour.number_unshifted() + 1 + i] = fold_comm.clone();
    }

    let mut boundary = flavour.number_unshifted() + log_n;
    if let Some(zk) = zk {
        let claims: [(&Fr, Option<&Fr>); NUM_SMALL_IPA_OPENING_CLAIMS] = [
            (&pos_inverted_denominator, Some(&zk.libra_poly_evals[0])),
            (&inverted[fold_end], Some(&zk.libra_poly_evals[1])),
            (&pos_inverted_denominator, Some(&zk.libra_poly_evals[2])),
            (&inverted[fold_end + 1], None),
            (&pos_inverted_denominator, Some(&zk.libra_poly_evals[3])),
        ];
        let batching_scalars = claims.map(|(denominator, evaluation)| {
            let scaling_factor = denominator * &batching_challenge;
            batching_challenge = &batching_challenge * &tp.shplonk_nu;
            if let Some(evaluation) = evaluation {
                constant_term_accumulator =
                    &constant_term_accumulator + &(&scaling_factor * evaluation);
            }
            -&scaling_factor
        });

        scalars[boundary] = batching_scalars[0].clone();
        scalars[boundary + 1] = &batching_scalars[1]
            + &batching_scalars[2]
            + &batching_scalars[SMALL_IPA_BOUNDARY_OPENING_IDX];
        scalars[boundary + 2] = batching_scalars[NUM_SMALL_IPA_OPENING_CLAIMS - 1].clone();

        commitments[boundary..boundary + LIBRA_COMMITMENTS].clone_from_slice(&zk.libra_commitments);
        boundary += LIBRA_COMMITMENTS;
    }

    commitments[boundary] = G1Point::generator(env);
    scalars[boundary] = constant_term_accumulator;

    if let Some(zk) = zk {
        check_evals_consistency(
            env,
            &zk.libra_poly_evals,
            &tp.gemini_r,
            &tp.sumcheck_u_challenges,
            &zk.libra_evaluation,
            log_n,
        )?;
    }

    commitments[boundary + 1] = proof.kzg_quotient.clone();
    scalars[boundary + 1] = z.clone();

    Ok(BatchOpeningClaim {
        commitments,
        scalars,
        len: flavour.msm_size(log_n),
    })
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, verifyShplemini,
// the batchMul call and negateInplace
pub(crate) fn verify_shplemini(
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
    use super::*;
    use crate::{
        pairing::fold_and_check_pairing,
        test_support::{reference_inputs, zero_inputs},
        types::ZkProof,
    };
    use ultrahonk_test_utils::{circuits, Fixture, Flavour as FixtureFlavour};

    /// bb's MSM has `msm_size` scalars, each with the commitment it
    /// multiplies, for every circuit and flavour.
    #[test]
    fn bbs_msm_has_msm_size_terms() {
        for circuit in circuits() {
            for flavour in Flavour::all() {
                let bb_values = Fixture::load(&circuit, flavour.into()).bb_values;
                let msm_size = flavour.msm_size(bb_values.log_n());
                let name = format!("{circuit} {flavour:?}");
                assert_eq!(
                    bb_values.words("shplemini.scalars").len(),
                    msm_size,
                    "{name}"
                );
                assert_eq!(
                    bb_values.points("shplemini.commitments").len(),
                    msm_size,
                    "{name}"
                );
            }
        }
    }

    /// `zero_inputs` with r = 3, z = 5 and u_i = 7 for the first `log_n`
    /// rounds, so that no denominator is zero, and zero Libra polynomial
    /// evaluations, so that the consistency check holds.
    fn synthetic_inputs(
        env: &Env,
        flavour: Flavour,
        log_n: usize,
    ) -> (Proof, Transcript, VerificationKey) {
        let (mut proof, mut tp, vk) = zero_inputs(env, flavour, log_n);
        if let Some(zk) = &mut proof.zk {
            zk.libra_poly_evals = Fr::zero_array(env);
        }
        tp.gemini_r = Fr::from_u64(env, 3);
        tp.shplonk_z = Fr::from_u64(env, 5);
        for u in tp.sumcheck_u_challenges.iter_mut().take(log_n) {
            *u = Fr::from_u64(env, 7);
        }
        (proof, tp, vk)
    }

    /// The values bb inverts, in bb's call order: z − r, z + r, r, the fold
    /// denominators from round `log_n` down to 1, z ∓ r^(2^(i+1)), then in ZK
    /// z − g·r and z − 1.
    fn denominators(env: &Env, tp: &Transcript, flavour: Flavour, log_n: usize) -> Vec<Fr> {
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
        if flavour.is_zk() {
            let g = Fr::from_array(env, &SUBGROUP_GENERATOR);
            values.push(z - &(&g * &tp.gemini_r));
            values.push(z - &one);
        }
        values
    }

    #[test]
    fn opening_claim_matches_bb() {
        for (fixture_flavour, circuit) in FixtureFlavour::all()
            .into_iter()
            .flat_map(|flavour| circuits().into_iter().map(move |c| (flavour, c)))
        {
            let env = Env::default();
            let f = Fixture::load(&circuit, fixture_flavour);
            let r = &f.bb_values;
            let log_n = r.log_n();
            let name = format!("{fixture_flavour:?} {circuit}");
            let fr = |w: &Word| Fr::from_array(&env, w);
            let (proof, tp, vk) = reference_inputs(&env, &f, fixture_flavour.into());

            let powers = r.words("shplemini.powersOfEvaluationChallenge");
            let squares = compute_squares(&env, &tp.gemini_r, log_n);
            for (k, power) in powers.iter().enumerate() {
                assert_eq!(squares[k], fr(power), "{name} square {k}");
            }

            let claim = batch_opening_claim(&env, &proof, &vk, &tp)
                .unwrap_or_else(|e| panic!("{name}: {e:?}"));
            let scalars = r.words("shplemini.scalars");
            let commitments = r.points("shplemini.commitments");
            assert_eq!(claim.len, scalars.len(), "{name}");
            assert_eq!(claim.len, commitments.len(), "{name}");
            assert_eq!(
                claim.scalars[1],
                -fr(&r.word("shplemini.unshiftedScalar")),
                "{name}"
            );
            assert_eq!(
                claim.scalars[claim.len - 2],
                fr(&r.word("shplemini.constantTermAccumulator")),
                "{name}"
            );
            if fixture_flavour == FixtureFlavour::Zk {
                let s = r.words("shplemini.batchingScalars");
                assert_eq!(s.len(), NUM_SMALL_IPA_OPENING_CLAIMS, "{name}");
                assert_eq!(
                    r.words("shplemini.denominators").len(),
                    NUM_SMALL_IPA_OPENING_CLAIMS,
                    "{name}"
                );
                let s: Vec<Fr> = s.iter().map(fr).collect();
                assert_eq!(claim.scalars[37 + log_n], s[0], "{name} [G]");
                assert_eq!(
                    claim.scalars[38 + log_n],
                    &s[1] + &s[2] + &s[3],
                    "{name} [A]"
                );
                assert_eq!(claim.scalars[39 + log_n], s[4], "{name} [Q]");
            }
            for (k, (scalar, commitment)) in scalars.iter().zip(&commitments).enumerate() {
                assert_eq!(claim.scalars[k], fr(scalar), "{name} scalar {k}");
                assert_eq!(
                    claim.commitments[k].to_bytes(),
                    *commitment,
                    "{name} commitment {k}"
                );
            }
        }
    }

    #[test]
    fn fold_evaluations_match_bb() {
        for (fixture_flavour, circuit) in FixtureFlavour::all()
            .into_iter()
            .flat_map(|flavour| circuits().into_iter().map(move |c| (flavour, c)))
        {
            let env = Env::default();
            let f = Fixture::load(&circuit, fixture_flavour);
            let r = &f.bb_values;
            let log_n = r.log_n();
            let name = format!("{fixture_flavour:?} {circuit}");
            let fr = |w: &Word| Fr::from_array(&env, w);
            let (proof, tp, _) = reference_inputs(&env, &f, fixture_flavour.into());

            let one = Fr::one(&env);
            let u = &tp.sumcheck_u_challenges;
            let squares = compute_squares(&env, &tp.gemini_r, log_n);
            let power_one_minus_u = array::from_fn(|i| &squares[i] * &(&one - &u[i]));
            let inverses: Vec<Fr> = (0..log_n)
                .map(|i| (&power_one_minus_u[i] + &u[i]).inverse())
                .collect();
            let fold_pos = compute_fold_pos_evaluations(
                &env,
                u,
                fr(&r.word("shplemini.batchedEvaluation")),
                &proof.gemini_a_evaluations,
                &squares,
                &power_one_minus_u,
                &inverses,
            );

            let expected = r.words("shplemini.foldPosEvaluations");
            assert_eq!(expected.len(), log_n, "{name}");
            for (k, expected) in expected.iter().enumerate() {
                assert_eq!(fold_pos[k], fr(expected), "{name} fold {k}");
            }
        }
    }

    #[test]
    fn log_n_out_of_range_is_rejected() {
        let env = Env::default();
        for flavour in Flavour::all() {
            let (proof, tp, mut vk) = synthetic_inputs(&env, flavour, CONST_PROOF_SIZE_LOG_N);
            for (log_circuit_size, expected) in [
                (0, Err(VerifyError::ShpleminiFailed)),
                (
                    CONST_PROOF_SIZE_LOG_N as u64 + 1,
                    Err(VerifyError::ShpleminiFailed),
                ),
                ((1 << 32) + 5, Err(VerifyError::ShpleminiFailed)),
                (1, Ok(())),
                (CONST_PROOF_SIZE_LOG_N as u64, Ok(())),
            ] {
                vk.log_circuit_size = log_circuit_size;
                let result = batch_opening_claim(&env, &proof, &vk, &tp).map(|_| ());
                assert_eq!(
                    result, expected,
                    "{flavour:?} log_circuit_size {log_circuit_size}"
                );
            }
        }
    }

    /// At log n 1 there is no fold round, and the generator carries
    /// A₀(r)/(z − r) + ν·A₀(−r)/(z + r), where
    /// A₀(r) = (2rE − A₀(−r)·(r(1 − u) − u)) / (r(1 − u) + u).
    #[test]
    fn log_n_one_has_no_fold_round() {
        let env = Env::default();
        let fr = |x: u64| Fr::from_u64(&env, x);
        let (mut proof, mut tp, vk) = synthetic_inputs(&env, Flavour::NonZk, 1);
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

    /// At log n 1 the claims start at ν², not ν⁴, and take ν², …, ν⁶ at the
    /// points r, g·r, r, 1 and r.
    #[test]
    fn zk_log_n_one_opens_libra_claims_with_nu_squared() {
        let env = Env::default();
        let fr = |x: u64| Fr::from_u64(&env, x);
        let (mut proof, mut tp, vk) = synthetic_inputs(&env, Flavour::Zk, 1);
        tp.libra_challenge = None;
        let nu = fr(11);
        tp.shplonk_nu = nu.clone();
        let kzg_quotient = G1Point(G1Point::generator(&env).0 + G1Point::generator(&env).0);
        proof.kzg_quotient = kzg_quotient.clone();
        let g = Fr::from_array(&env, &SUBGROUP_GENERATOR);
        let (r, z) = (fr(3), fr(5));
        let at_r = (&z - &r).inverse();
        let at_gr = (&z - &(&g * &r)).inverse();
        let at_one = (&z - &fr(1)).inverse();

        let claim = batch_opening_claim(&env, &proof, &vk, &tp).expect("ZK log n 1");
        assert_eq!(claim.len, 43);
        assert_eq!(claim.scalars[38], -(nu.pow(2) * &at_r));
        assert_eq!(
            claim.scalars[39],
            -(nu.pow(3) * &at_gr) - &(nu.pow(4) * &at_r) - &(nu.pow(5) * &at_one)
        );
        assert_eq!(claim.scalars[40], -(nu.pow(6) * &at_r));
        assert_eq!(claim.commitments[41], G1Point::generator(&env));
        assert_eq!(claim.commitments[42], kzg_quotient);
    }

    #[test]
    fn zero_denominator_is_rejected() {
        let env = Env::default();
        let log_n = 5;
        let fr = |x: u64| Fr::from_u64(&env, x);
        let g = Fr::from_array(&env, &SUBGROUP_GENERATOR);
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
        let zk_cases = [
            ("z = g·r", fr(3), &g * &fr(3), None),
            ("z = 1", fr(3), fr(1), None),
        ];
        for flavour in Flavour::all() {
            let zk_cases: &[_] = if flavour.is_zk() { &zk_cases } else { &[] };
            for (name, r, z, u) in cases.iter().chain(zk_cases).cloned() {
                let (proof, mut tp, vk) = synthetic_inputs(&env, flavour, log_n);
                tp.gemini_r = r;
                tp.shplonk_z = z;
                if let Some((i, u)) = u {
                    tp.sumcheck_u_challenges[i] = u;
                }
                let values = denominators(&env, &tp, flavour, log_n);
                let batch_size = 3 * log_n + if flavour.is_zk() { 3 } else { 1 };
                assert_eq!(values.len(), batch_size, "{flavour:?} {name}");
                let zeros = values.iter().filter(|v| v.is_zero()).count();
                assert_eq!(zeros, 1, "{flavour:?} {name}");

                let result = batch_opening_claim(&env, &proof, &vk, &tp).map(|_| ());
                assert_eq!(
                    result,
                    Err(VerifyError::ShpleminiFailed),
                    "{flavour:?} {name}"
                );
            }
        }

        let (proof, mut tp, vk) = synthetic_inputs(&env, Flavour::NonZk, log_n);
        tp.shplonk_z = fr(1);
        let result = batch_opening_claim(&env, &proof, &vk, &tp).map(|_| ());
        assert_eq!(result, Ok(()), "the claim at 1 is ZK only");
    }

    /// Every z = ±r^(2^i) with i below log n is rejected, for every circuit size.
    #[test]
    fn every_z_at_a_fold_point_is_rejected() {
        let env = Env::default();
        env.cost_estimate().budget().reset_unlimited();
        for flavour in Flavour::all() {
            for log_n in 1..=CONST_PROOF_SIZE_LOG_N {
                let (proof, mut tp, vk) = synthetic_inputs(&env, flavour, log_n);
                let name = format!("{flavour:?} log n {log_n}");
                let claim =
                    |tp: &Transcript| batch_opening_claim(&env, &proof, &vk, tp).map(|_| ());
                assert_eq!(claim(&tp), Ok(()), "{name} z = 5");
                for i in 0..log_n {
                    let power = tp.gemini_r.pow(1 << i);
                    for (sign, z) in [("", power.clone()), ("-", -power)] {
                        tp.shplonk_z = z;
                        assert_eq!(
                            claim(&tp),
                            Err(VerifyError::ShpleminiFailed),
                            "{name} z = {sign}r^(2^{i})"
                        );
                    }
                }
            }
        }
    }

    /// The scalars of bb's `verifyShplemini`, with one inversion for each denominator and
    /// explicit powers of rho and nu.
    fn bb_scalars(env: &Env, proof: &Proof, tp: &Transcript, log_n: usize) -> Vec<Fr> {
        let one = Fr::one(env);
        let (z, r, nu, rho) = (&tp.shplonk_z, &tp.gemini_r, &tp.shplonk_nu, &tp.rho);
        let power = |i: usize| r.pow(1 << i);
        let pos_inverse = |i: usize| (z - &power(i)).inverse();
        let neg_inverse = |i: usize| (z + &power(i)).inverse();

        let masking = usize::from(proof.zk.is_some());
        let unshifted = NUMBER_UNSHIFTED + masking;
        let unshifted_scalar = pos_inverse(0) + nu * &neg_inverse(0);
        let shifted_scalar = r.inverse() * (pos_inverse(0) - nu * &neg_inverse(0));
        let mut scalars = Vec::from([one.clone()]);
        let mut batched_evaluation = Fr::zero(env);
        let evaluations = proof.zk.iter().map(|zk| &zk.gemini_masking_eval);
        for (i, evaluation) in evaluations.chain(&proof.sumcheck_evaluations).enumerate() {
            let rho_power = rho.pow(i as u64);
            batched_evaluation = batched_evaluation + evaluation * &rho_power;
            if i < unshifted {
                scalars.push(-(&unshifted_scalar * &rho_power));
            } else {
                let slot = 1 + masking + Wire::Wl.index() + i - unshifted;
                scalars[slot] = &scalars[slot] - &(&shifted_scalar * &rho_power);
            }
        }

        let mut fold_pos = Fr::zero_array::<CONST_PROOF_SIZE_LOG_N>(env);
        for i in (0..log_n).rev() {
            let (power, u) = (power(i), &tp.sumcheck_u_challenges[i]);
            let numerator = &power * &batched_evaluation * Fr::from_u64(env, 2)
                - &proof.gemini_a_evaluations[i] * &(&power * &(&one - u) - u);
            batched_evaluation = numerator * (&power * &(&one - u) + u).inverse();
            fold_pos[i] = batched_evaluation.clone();
        }

        let mut constant_term = Fr::zero(env);
        for (i, (pos_evaluation, neg_evaluation)) in fold_pos[..log_n]
            .iter()
            .zip(&proof.gemini_a_evaluations)
            .enumerate()
        {
            let pos = nu.pow(2 * i as u64) * pos_inverse(i);
            let neg = nu.pow(2 * i as u64 + 1) * neg_inverse(i);
            constant_term = constant_term + &pos * pos_evaluation + &neg * neg_evaluation;
            if i > 0 {
                scalars.push(-(pos + neg));
            }
        }
        if let Some(zk) = &proof.zk {
            let g = Fr::from_array(env, &SUBGROUP_GENERATOR);
            let [s0, s1, s2, s3, s4] = {
                let points = [r.clone(), &g * r, r.clone(), one, r.clone()];
                array::from_fn(|i| nu.pow((2 * log_n + i) as u64) * (z - &points[i]).inverse())
            };
            for (scalar, evaluation) in [&s0, &s1, &s2, &s4].into_iter().zip(&zk.libra_poly_evals) {
                constant_term = constant_term + scalar * evaluation;
            }
            scalars.extend([-s0, -(s1 + s2 + s3), -s4]);
        }
        scalars.extend([constant_term, z.clone()]);
        scalars
    }

    /// The evaluations past log n are not zero, so a read past the end changes a scalar.
    #[test]
    fn opening_claim_equals_bbs_formula_for_every_log_n() {
        let env = Env::default();
        env.cost_estimate().budget().reset_unlimited();
        // Powers of 5 with large exponents, which spread over the whole field.
        let mut exponent = 1 << 60;
        let mut next = || {
            exponent += 1;
            Fr::from_u64(&env, 5).pow(exponent)
        };
        let generator = G1Point::generator(&env);
        let mut point = generator.clone();
        let mut next_point = || {
            point = G1Point(point.0.clone() + generator.0.clone());
            point.clone()
        };
        let [zero, one, minus_one] = [Fr::zero(&env), Fr::one(&env), Fr::minus_one(&env)];
        for flavour in Flavour::all() {
            for log_n in 1..=CONST_PROOF_SIZE_LOG_N {
                let (mut proof, mut tp, vk) = synthetic_inputs(&env, flavour, log_n);
                proof.sumcheck_evaluations = array::from_fn(|_| next());
                proof.gemini_a_evaluations = array::from_fn(|_| next());
                proof.gemini_fold_comms = array::from_fn(|_| next_point());
                proof.kzg_quotient = next_point();
                if let Some(zk) = &mut proof.zk {
                    zk.gemini_masking_eval = next();
                    zk.libra_evaluation = next();
                    zk.libra_commitments = array::from_fn(|_| next_point());
                }
                tp.gemini_r = next();
                tp.shplonk_z = next();
                tp.shplonk_nu = next();
                tp.rho = next();
                tp.sumcheck_u_challenges = array::from_fn(|_| next());

                let mut cases = Vec::from([("random", tp.clone())]);
                if [1, 2, CONST_PROOF_SIZE_LOG_N].contains(&log_n) {
                    let mut add = |name, change: &dyn Fn(&mut Transcript)| {
                        let mut tp = tp.clone();
                        change(&mut tp);
                        cases.push((name, tp));
                    };
                    add("rho = 0", &|tp| tp.rho = zero.clone());
                    add("rho = 1", &|tp| tp.rho = one.clone());
                    add("nu = 0", &|tp| tp.shplonk_nu = zero.clone());
                    add("nu = 1", &|tp| tp.shplonk_nu = one.clone());
                    add("nu = -1", &|tp| tp.shplonk_nu = minus_one.clone());
                    add("u = 0", &|tp| tp.sumcheck_u_challenges.fill(zero.clone()));
                    add("u = 1", &|tp| tp.sumcheck_u_challenges.fill(one.clone()));
                    add("u = -1", &|tp| {
                        tp.sumcheck_u_challenges.fill(minus_one.clone())
                    });
                    add("z = 0", &|tp| tp.shplonk_z = zero.clone());
                }
                for (case, tp) in cases {
                    let name = format!("{flavour:?} log n {log_n} {case}");
                    if let Some(zk) = &mut proof.zk {
                        zk.libra_poly_evals = solved_libra_evals(
                            &env,
                            &tp.gemini_r,
                            &tp.sumcheck_u_challenges,
                            &zk.libra_evaluation,
                            log_n,
                        );
                    }
                    let claim = batch_opening_claim(&env, &proof, &vk, &tp)
                        .unwrap_or_else(|e| panic!("{name}: {e:?}"));
                    let expected = bb_scalars(&env, &proof, &tp, log_n);
                    assert_eq!(claim.len, expected.len(), "{name}");
                    for (k, expected) in expected.iter().enumerate() {
                        assert_eq!(&claim.scalars[k], expected, "{name} scalar {k}");
                    }
                    let mut expected = proof.gemini_fold_comms[..log_n - 1].to_vec();
                    if let Some(zk) = &proof.zk {
                        expected.extend_from_slice(&zk.libra_commitments);
                    }
                    expected.extend([generator.clone(), proof.kzg_quotient.clone()]);
                    let first_fold = flavour.number_unshifted() + 1;
                    assert_eq!(
                        claim.commitments[first_fold..claim.len],
                        expected,
                        "{name} commitments"
                    );
                }
            }
        }
    }

    #[test]
    fn zk_rejections_follow_bb_order() {
        let env = Env::default();
        let log_n = 5;
        let fr = |x: u64| Fr::from_u64(&env, x);
        let g = Fr::from_array(&env, &SUBGROUP_GENERATOR);
        // (case, r, z, libra_poly_evals[0], zero denominators, expected)
        for (name, r, z, e0, zeros, expected) in [
            (
                "r = g",
                g.clone(),
                fr(5),
                0,
                0,
                VerifyError::GeminiChallengeInSubgroup,
            ),
            ("r = g, z = 1", g, fr(1), 0, 1, VerifyError::ShpleminiFailed),
            (
                "e0 = 1",
                fr(3),
                fr(5),
                1,
                0,
                VerifyError::ConsistencyCheckFailed,
            ),
            (
                "e0 = 1, z = 1",
                fr(3),
                fr(1),
                1,
                1,
                VerifyError::ShpleminiFailed,
            ),
        ] {
            let (mut proof, mut tp, vk) = synthetic_inputs(&env, Flavour::Zk, log_n);
            tp.gemini_r = r;
            tp.shplonk_z = z;
            proof.zk.as_mut().expect("ZK").libra_poly_evals[0] = fr(e0);
            let values = denominators(&env, &tp, Flavour::Zk, log_n);
            let count = values.iter().filter(|v| v.is_zero()).count();
            assert_eq!(count, zeros, "{name}");

            let result = batch_opening_claim(&env, &proof, &vk, &tp).map(|_| ());
            assert_eq!(result, Err(expected), "{name}");
        }
    }

    #[test]
    fn pairing_points_match_bb() {
        for flavour in FixtureFlavour::all() {
            let mut branches = [false; 2];
            for circuit in circuits() {
                let env = Env::default();
                let f = Fixture::load(&circuit, flavour);
                let r = &f.bb_values;
                let default = r.flag("shplemini.pairingPointsDefault");
                branches[usize::from(default)] = true;
                let (p0_path, p1_path) = if default {
                    ("shplemini.P0", "shplemini.P1")
                } else {
                    ("shplemini.fold.P0BeforeFold", "shplemini.fold.P1BeforeFold")
                };
                let (proof, tp, vk) = reference_inputs(&env, &f, flavour.into());

                let (p0, p1) = verify_shplemini(&env, &proof, &vk, &tp)
                    .unwrap_or_else(|e| panic!("{flavour:?} {circuit}: {e:?}"));
                assert_eq!(p0.to_bytes(), r.point(p0_path), "{flavour:?} {circuit} P0");
                assert_eq!(p1.to_bytes(), r.point(p1_path), "{flavour:?} {circuit} P1");
                assert_eq!(
                    fold_and_check_pairing(&env, &Fr::zero_array(&env), &p0, &p1),
                    Ok(()),
                    "{flavour:?} {circuit} pairing"
                );
            }
            assert_eq!(
                branches, [true; 2],
                "{flavour:?} [folded, default] circuits seen"
            );
        }
    }

    #[test]
    fn shifted_kzg_quotient_fails_pairing() {
        for flavour in FixtureFlavour::all() {
            for circuit in ["simple_circuit", "coverage"] {
                let env = Env::default();
                let f = Fixture::load(circuit, flavour);
                let (mut proof, tp, vk) = reference_inputs(&env, &f, flavour.into());
                proof.kzg_quotient = G1Point(proof.kzg_quotient.0 + G1Point::generator(&env).0);

                let (p0, p1) = verify_shplemini(&env, &proof, &vk, &tp).expect(circuit);
                assert_eq!(
                    fold_and_check_pairing(&env, &Fr::zero_array(&env), &p0, &p1),
                    Err(VerifyError::ShpleminiFailed),
                    "{flavour:?} {circuit}"
                );
            }
        }
    }

    #[test]
    fn negated_zk_commitment_fails_pairing() {
        for circuit in ["simple_circuit", "coverage"] {
            let env = Env::default();
            let f = Fixture::load(circuit, FixtureFlavour::Zk);
            let (proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
            for k in 0..=LIBRA_COMMITMENTS {
                let mut tampered = proof.clone();
                let zk = tampered.zk.as_mut().expect("ZK proof");
                let commitment = match k {
                    0 => &mut zk.gemini_masking_poly,
                    _ => &mut zk.libra_commitments[k - 1],
                };
                *commitment = G1Point(-&commitment.0);

                let (p0, p1) = verify_shplemini(&env, &tampered, &vk, &tp).expect(circuit);
                assert_eq!(
                    fold_and_check_pairing(&env, &Fr::zero_array(&env), &p0, &p1),
                    Err(VerifyError::ShpleminiFailed),
                    "{circuit} commitment {k}"
                );
            }
        }
    }

    #[test]
    fn tampered_libra_value_fails_opening_claim() {
        for circuit in ["simple_circuit", "coverage"] {
            let env = Env::default();
            let f = Fixture::load(circuit, FixtureFlavour::Zk);
            let (proof, tp, vk) = reference_inputs(&env, &f, Flavour::Zk);
            let claim = |proof: &Proof, tp: &Transcript| {
                batch_opening_claim(&env, proof, &vk, tp).map(|_| ())
            };
            assert_eq!(claim(&proof, &tp), Ok(()), "{circuit}");

            for k in 0..=LIBRA_EVALUATIONS {
                let mut tampered = proof.clone();
                let zk = tampered.zk.as_mut().expect("ZK proof");
                let value = match k {
                    LIBRA_EVALUATIONS => &mut zk.libra_evaluation,
                    _ => &mut zk.libra_poly_evals[k],
                };
                *value = &*value + &Fr::one(&env);
                assert_eq!(
                    claim(&tampered, &tp),
                    Err(VerifyError::ConsistencyCheckFailed),
                    "{circuit} value {k}"
                );
            }

            let mut tampered = tp.clone();
            tampered.gemini_r = &tp.gemini_r + &Fr::one(&env);
            assert_eq!(
                claim(&proof, &tampered),
                Err(VerifyError::ConsistencyCheckFailed),
                "{circuit} gemini_r"
            );
        }
    }

    #[test]
    fn negated_last_fold_commitment_fails_pairing() {
        for circuit in ["simple_circuit", "coverage"] {
            let env = Env::default();
            let f = Fixture::load(circuit, FixtureFlavour::NonZk);
            let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::NonZk);
            let last = &mut proof.gemini_fold_comms[f.bb_values.log_n() - 2];
            *last = G1Point(-&last.0);

            let (p0, p1) = verify_shplemini(&env, &proof, &vk, &tp).expect(circuit);
            assert_eq!(
                fold_and_check_pairing(&env, &Fr::zero_array(&env), &p0, &p1),
                Err(VerifyError::ShpleminiFailed),
                "{circuit}: with r fixed the pairing fails; in a full verify r changes \
                 too, and the result is still ShpleminiFailed"
            );
        }
    }

    #[test]
    fn kzg_quotient_at_infinity_gives_p1_at_infinity() {
        let env = Env::default();
        let f = Fixture::load_default(FixtureFlavour::NonZk);
        let (mut proof, tp, vk) = reference_inputs(&env, &f, Flavour::NonZk);
        proof.kzg_quotient = G1Point::infinity(&env);

        let (_, p1) = verify_shplemini(&env, &proof, &vk, &tp).expect("kzg = O");
        assert_eq!(p1, G1Point::infinity(&env));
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

    /// Libra evaluations 11, 13, 17 and the fourth that solves bb's identity
    /// for the first `log_n` rounds of `u`, with the Lagrange basis of H
    /// written as L_i(r) = gⁱ·Z_H(r) / (|H|·(r − gⁱ)).
    fn solved_libra_evals(
        env: &Env,
        r: &Fr,
        u: &[Fr; CONST_PROOF_SIZE_LOG_N],
        libra_eval: &Fr,
        log_n: usize,
    ) -> [Fr; LIBRA_EVALUATIONS] {
        let g = Fr::from_array(env, &SUBGROUP_GENERATOR_INVERSE).inverse();
        let vanishing = r.pow(SUBGROUP_SIZE as u64) - &Fr::one(env);
        let scale = &vanishing * &Fr::from_u64(env, SUBGROUP_SIZE as u64).inverse();
        let lagrange = |i: usize| {
            let root = g.pow(i as u64);
            &root * &scale * &(r - &root).inverse()
        };
        let mut challenge_poly = lagrange(0);
        for (round, u) in u[..log_n].iter().enumerate() {
            for k in 0..LIBRA_UNIVARIATES_LENGTH {
                let i = 1 + LIBRA_UNIVARIATES_LENGTH * round + k;
                challenge_poly = challenge_poly + &(u.pow(k as u64) * &lagrange(i));
            }
        }

        let [e0, e1, e2] = [11, 13, 17].map(|x| Fr::from_u64(env, x));
        let e3 = (&lagrange(0) * &e2
            + &((r - &g.pow(SUBGROUP_SIZE as u64 - 1)) * &(&e1 - &e2 - &(&e0 * &challenge_poly)))
            + &(&lagrange(SUBGROUP_SIZE - 1) * &(&e2 - libra_eval)))
            * &vanishing.inverse();
        [e0, e1, e2, e3]
    }

    #[test]
    fn subgroup_generator_inverse_has_order_256() {
        let env = Env::default();
        let h = Fr::from_array(&env, &SUBGROUP_GENERATOR_INVERSE);
        assert_eq!(h.pow(SUBGROUP_SIZE as u64), Fr::one(&env));
        assert_eq!(h.pow(SUBGROUP_SIZE as u64 / 2), Fr::minus_one(&env));
        let g = Fr::from_array(&env, &SUBGROUP_GENERATOR);
        assert_eq!(g * &h, Fr::one(&env));
    }

    /// bb's `checkEvalsConsistency` up to `lagrangeLast`, over the whole subgroup and with
    /// one inversion for each denominator.
    fn consistency_evals_over_subgroup(
        env: &Env,
        r: &Fr,
        u: &[Fr; CONST_PROOF_SIZE_LOG_N],
        log_n: usize,
    ) -> ConsistencyEvals {
        let one = Fr::one(env);
        let mut coefficients = Fr::zero_array::<SUBGROUP_SIZE>(env);
        coefficients[0] = one.clone();
        for (round, u) in u[..log_n].iter().enumerate() {
            let first = 1 + LIBRA_UNIVARIATES_LENGTH * round;
            coefficients[first] = one.clone();
            for i in first + 1..first + LIBRA_UNIVARIATES_LENGTH {
                coefficients[i] = &coefficients[i - 1] * u;
            }
        }

        let generator_inverse = Fr::from_array(env, &SUBGROUP_GENERATOR_INVERSE);
        let mut root_power = one.clone();
        let mut sum = Fr::zero(env);
        let inverses: [Fr; SUBGROUP_SIZE] = array::from_fn(|i| {
            let inverse = (&root_power * r - &one).inverse();
            sum = &sum + &(&coefficients[i] * &inverse);
            root_power = &root_power * &generator_inverse;
            inverse
        });

        let vanishing_poly_eval = r.pow(SUBGROUP_SIZE as u64) - &one;
        let numerator = &vanishing_poly_eval * &Fr::from_u64(env, SUBGROUP_SIZE as u64).inverse();
        ConsistencyEvals {
            challenge_poly_eval: sum * &numerator,
            lagrange_first: &inverses[0] * &numerator,
            lagrange_last: &inverses[SUBGROUP_SIZE - 1] * &numerator,
            vanishing_poly_eval,
        }
    }

    /// The denominators that `consistency_evals` leaves out change none of its results, for
    /// every circuit size.
    #[test]
    fn consistency_evals_equal_those_over_the_whole_subgroup() {
        let env = Env::default();
        env.cost_estimate().budget().reset_unlimited();
        // Powers of 5 with large exponents, which spread over the whole field.
        let mut exponent = 1 << 60;
        let mut next = || {
            exponent += 1;
            Fr::from_u64(&env, 5).pow(exponent)
        };
        let small = |x: u64| Fr::from_u64(&env, x);
        for log_n in 1..=CONST_PROOF_SIZE_LOG_N {
            let random_u: [Fr; CONST_PROOF_SIZE_LOG_N] = array::from_fn(|_| next());
            for (r, u) in [
                (next(), random_u.clone()),
                (small(0), random_u.clone()),
                (small(2), random_u),
                (next(), Fr::zero_array(&env)),
                (next(), array::from_fn(|_| small(1))),
            ] {
                assert_eq!(
                    consistency_evals(&env, &r, &u, log_n),
                    Ok(consistency_evals_over_subgroup(&env, &r, &u, log_n)),
                    "log n {log_n}, r {r:?}"
                );
            }
        }
    }

    #[test]
    fn consistency_evals_match_bb() {
        for circuit in circuits() {
            let env = Env::default();
            let f = Fixture::load(&circuit, FixtureFlavour::Zk);
            let (_, tp, _) = reference_inputs(&env, &f, Flavour::Zk);
            let bb = |name: &str| {
                let word = f.bb_values.word(&format!("shplemini.consistency.{name}"));
                Fr::from_array(&env, &word)
            };
            let log_n = f.bb_values.log_n();
            assert_eq!(
                consistency_evals(&env, &tp.gemini_r, &tp.sumcheck_u_challenges, log_n),
                Ok(ConsistencyEvals {
                    vanishing_poly_eval: bb("vanishingPolyEval"),
                    challenge_poly_eval: bb("challengePolyEval"),
                    lagrange_first: bb("lagrangeFirst"),
                    lagrange_last: bb("lagrangeLast"),
                }),
                "{circuit}"
            );
        }
    }

    #[test]
    fn evals_consistency_holds_for_bb_proofs() {
        for circuit in circuits() {
            let env = Env::default();
            let f = Fixture::load(&circuit, FixtureFlavour::Zk);
            let (proof, tp, _) = reference_inputs(&env, &f, Flavour::Zk);
            let zk = proof.zk.as_ref().expect("ZK proof");
            assert_eq!(
                consistency(&env, zk, &tp, f.bb_values.log_n()),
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
            let log_n = f.bb_values.log_n();
            let (proof, tp, _) = reference_inputs(&env, &f, Flavour::Zk);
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
        env.cost_estimate().budget().reset_unlimited();
        let g = Fr::from_array(&env, &SUBGROUP_GENERATOR);
        let zero = Fr::zero_array(&env);
        // With log n 5 the check leaves out the denominators of most of these.
        for i in 0..SUBGROUP_SIZE {
            let r = g.pow(i as u64);
            assert_eq!(
                check_evals_consistency(&env, &zero, &r, &Fr::zero_array(&env), &zero[0], 5),
                Err(VerifyError::GeminiChallengeInSubgroup),
                "r = g^{i}"
            );
        }
    }

    /// The check reads u_0 to u_{log n − 1} and no other round. bb accepts
    /// r = 0 here: Z_H(0) = −1 and every denominator is −1. The opening claim
    /// rejects it at the r⁻¹ inversion.
    #[test]
    fn consistency_reads_exactly_log_n_rounds() {
        let env = Env::default();
        env.cost_estimate().budget().reset_unlimited();
        let fr = |x: u64| Fr::from_u64(&env, x);
        let u: [Fr; CONST_PROOF_SIZE_LOG_N] = array::from_fn(|i| fr(23 + i as u64));
        let libra_eval = fr(19);
        for (r, log_n) in [(fr(3), 1), (fr(3), CONST_PROOF_SIZE_LOG_N), (fr(0), 5)] {
            let evals = solved_libra_evals(&env, &r, &u, &libra_eval, log_n);
            let check = |u: &[Fr; CONST_PROOF_SIZE_LOG_N]| {
                check_evals_consistency(&env, &evals, &r, u, &libra_eval, log_n)
            };
            assert_eq!(check(&u), Ok(()), "log n {log_n}");
            for round in 0..CONST_PROOF_SIZE_LOG_N {
                let mut tampered = u.clone();
                tampered[round] = &u[round] + &fr(1);
                let expected = if round < log_n {
                    Err(VerifyError::ConsistencyCheckFailed)
                } else {
                    Ok(())
                };
                assert_eq!(check(&tampered), expected, "log n {log_n}, u[{round}]");
            }
        }
    }
}
