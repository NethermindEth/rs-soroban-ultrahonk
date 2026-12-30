//! The Shplemini batch opening of `ultrahonk_core::shplemini` on the Soroban host, and `P1`,
//! the negated KZG quotient.
//!
//! Only the tests of this stage use this module: the verifier calls
//! [`ultrahonk_core::verify::verify`], which runs every stage.

use crate::{
    host::SorobanHost,
    types::{G1Point, Proof, Transcript, VerificationKey},
    verifier::VerifyError,
};
use soroban_sdk::Env;
use ultrahonk_core::shplemini;

/// `(P0, P1)` of the final pairing check: the batch opening MSM, and the negated KZG quotient.
///
/// # Errors
///
/// The errors of [`shplemini::verify_shplemini`], mapped by name.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, verifyShplemini,
// the batchMul call and negateInplace
pub(crate) fn verify_shplemini(
    env: &Env,
    proof: &Proof,
    vk: &VerificationKey,
    tp: &Transcript,
) -> Result<(G1Point, G1Point), VerifyError> {
    let p0 = shplemini::verify_shplemini(
        &mut SorobanHost(env, ()),
        proof,
        vk.log_circuit_size,
        &vk.commitments,
        tp,
        &G1Point::generator(env),
    )?;
    let p1 = proof.kzg_quotient.negate(env);
    Ok((p0, p1))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{Fr, Plain};
    use crate::types::{CONST_PROOF_SIZE_LOG_N, LIBRA_COMMITMENTS};
    use crate::Flavour;
    use core::array;
    use ultrahonk_core::consistency::check_evals_consistency;
    use ultrahonk_core::shplemini::{compute_squares, BatchOpeningClaim};
    use ultrahonk_core::types::NUM_SMALL_IPA_OPENING_CLAIMS;

    /// The core's batch opening claim on the Soroban host.
    fn batch_opening_claim(
        env: &Env,
        proof: &Proof,
        vk: &VerificationKey,
        tp: &Transcript,
    ) -> Result<BatchOpeningClaim<G1Point>, VerifyError> {
        shplemini::batch_opening_claim(
            &mut SorobanHost(env, ()),
            proof,
            vk.log_circuit_size,
            &vk.commitments,
            tp,
            &G1Point::generator(env),
        )
        .map_err(VerifyError::from)
    }
    use crate::types::NUMBER_UNSHIFTED;
    use crate::{
        pairing::fold_and_check_pairing,
        test_support::{reference_inputs, zero_inputs, InverseExt},
        types::{ZkProof, LIBRA_EVALUATIONS},
    };
    use ultrahonk_core::consistency::{SUBGROUP_GENERATOR, SUBGROUP_GENERATOR_INVERSE};
    use ultrahonk_core::types::{LIBRA_UNIVARIATES_LENGTH, SUBGROUP_SIZE};
    use ultrahonk_core::CheckError;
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
            zk.libra_poly_evals = Fr::zero_array();
        }
        tp.gemini_r = Fr::from_u64(3);
        tp.shplonk_z = Fr::from_u64(5);
        for u in tp.sumcheck_u_challenges.iter_mut().take(log_n) {
            *u = Fr::from_u64(7);
        }
        (proof, tp, vk)
    }

    /// The values bb inverts, in bb's call order: z − r, z + r, r, the fold
    /// denominators from round `log_n` down to 1, z ∓ r^(2^(i+1)), then in ZK
    /// z − g·r and z − 1.
    fn denominators(tp: &Transcript, flavour: Flavour, log_n: usize) -> Vec<Fr> {
        let one = Fr::ONE;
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
            let g = Fr::from_array(&SUBGROUP_GENERATOR);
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
            let fr = |w: &[u8; 32]| Fr::from_array(w);
            let (proof, tp, vk) = reference_inputs(&env, &f, fixture_flavour.into());

            let powers = r.words("shplemini.powersOfEvaluationChallenge");
            let squares = compute_squares(&tp.gemini_r, log_n);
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
                (-fr(&r.word("shplemini.unshiftedScalar"))).to_plain(),
                "{name}"
            );
            assert_eq!(
                claim.scalars[claim.len - 2],
                fr(&r.word("shplemini.constantTermAccumulator")).to_plain(),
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
                let s: Vec<Plain> = s.iter().map(|w| fr(w).to_plain()).collect();
                assert_eq!(claim.scalars[37 + log_n], s[0], "{name} [G]");
                assert_eq!(
                    claim.scalars[38 + log_n],
                    &s[1] + &s[2] + &s[3],
                    "{name} [A]"
                );
                assert_eq!(claim.scalars[39 + log_n], s[4], "{name} [Q]");
            }
            for (k, (scalar, commitment)) in scalars.iter().zip(&commitments).enumerate() {
                assert_eq!(claim.scalars[k], fr(scalar).to_plain(), "{name} scalar {k}");
                assert_eq!(
                    claim.commitments[k].to_bytes(),
                    *commitment,
                    "{name} commitment {k}"
                );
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
        let fr = |x: u64| Fr::from_u64(x);
        let (mut proof, mut tp, vk) = synthetic_inputs(&env, Flavour::NonZk, 1);
        proof.sumcheck_evaluations[0] = fr(13);
        proof.gemini_a_evaluations[0] = fr(17);
        tp.shplonk_nu = fr(11);
        // r = 3, z = 5, u = 7, E = 13: A₀(r) = (78 + 17·25) / −11.
        let fold_pos = -fr(503) * fr(11).inverse(&env);
        let expected = fold_pos * fr(2).inverse(&env) + fr(17) * fr(11) * fr(8).inverse(&env);

        let claim = batch_opening_claim(&env, &proof, &vk, &tp).expect("log n 1");
        assert_eq!(claim.len, NUMBER_UNSHIFTED + 3);
        assert_eq!(
            claim.commitments[NUMBER_UNSHIFTED + 1],
            G1Point::generator(&env)
        );
        assert_eq!(claim.scalars[NUMBER_UNSHIFTED + 1], expected.to_plain());
    }

    /// At log n 1 the claims start at ν², not ν⁴, and take ν², …, ν⁶ at the
    /// points r, g·r, r, 1 and r.
    #[test]
    fn zk_log_n_one_opens_libra_claims_with_nu_squared() {
        let env = Env::default();
        let fr = |x: u64| Fr::from_u64(x);
        let (mut proof, mut tp, vk) = synthetic_inputs(&env, Flavour::Zk, 1);
        tp.libra_challenge = None;
        let nu = fr(11);
        tp.shplonk_nu = nu.clone();
        let kzg_quotient = G1Point::from(
            G1Point::generator(&env).as_bn254().clone()
                + G1Point::generator(&env).as_bn254().clone(),
        );
        proof.kzg_quotient = kzg_quotient.clone();
        let g = Fr::from_array(&SUBGROUP_GENERATOR);
        let (r, z) = (fr(3), fr(5));
        let at_r = (&z - &r).inverse(&env);
        let at_gr = (&z - &(&g * &r)).inverse(&env);
        let at_one = (&z - &fr(1)).inverse(&env);

        let claim = batch_opening_claim(&env, &proof, &vk, &tp).expect("ZK log n 1");
        assert_eq!(claim.len, 43);
        assert_eq!(claim.scalars[38], (-(nu.pow(2) * &at_r)).to_plain());
        assert_eq!(
            claim.scalars[39],
            (-(nu.pow(3) * &at_gr) - &(nu.pow(4) * &at_r) - &(nu.pow(5) * &at_one)).to_plain()
        );
        assert_eq!(claim.scalars[40], (-(nu.pow(6) * &at_r)).to_plain());
        assert_eq!(claim.commitments[41], G1Point::generator(&env));
        assert_eq!(claim.commitments[42], kzg_quotient);
    }

    #[test]
    fn zero_denominator_is_rejected() {
        let env = Env::default();
        let log_n = 5;
        let fr = |x: u64| Fr::from_u64(x);
        let g = Fr::from_array(&SUBGROUP_GENERATOR);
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
                Some((4, &c * &(&c - &fr(1)).inverse(&env))),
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
                let values = denominators(&tp, flavour, log_n);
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

    #[test]
    fn zk_rejections_follow_bb_order() {
        let env = Env::default();
        let log_n = 5;
        let fr = |x: u64| Fr::from_u64(x);
        let g = Fr::from_array(&SUBGROUP_GENERATOR);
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
            let values = denominators(&tp, Flavour::Zk, log_n);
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
                    fold_and_check_pairing(&env, &Fr::zero_array(), &p0, &p1),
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
                proof.kzg_quotient = G1Point::from(
                    proof.kzg_quotient.as_bn254().clone()
                        + G1Point::generator(&env).as_bn254().clone(),
                );

                let (p0, p1) = verify_shplemini(&env, &proof, &vk, &tp).expect(circuit);
                assert_eq!(
                    fold_and_check_pairing(&env, &Fr::zero_array(), &p0, &p1),
                    Err(VerifyError::ShpleminiFailed),
                    "{flavour:?} {circuit}"
                );
            }
        }
    }

    /// The Shplonk quotient joins `P0` by a host addition, not as an MSM term: a shifted
    /// quotient and one at infinity both fail the pairing.
    #[test]
    fn changed_shplonk_quotient_fails_pairing() {
        for flavour in FixtureFlavour::all() {
            for circuit in ["simple_circuit", "recursive"] {
                let env = Env::default();
                let f = Fixture::load(circuit, flavour);
                let (proof, tp, vk) = reference_inputs(&env, &f, flavour.into());
                let shifted = G1Point::from(
                    proof.shplonk_q.as_bn254().clone()
                        + G1Point::generator(&env).as_bn254().clone(),
                );
                for (name, shplonk_q) in [
                    ("shifted", shifted),
                    ("at infinity", G1Point::infinity(&env)),
                ] {
                    let mut proof = proof.clone();
                    proof.shplonk_q = shplonk_q;
                    let (p0, p1) = verify_shplemini(&env, &proof, &vk, &tp).expect(circuit);
                    assert_eq!(
                        fold_and_check_pairing(&env, &proof.pairing_point_object, &p0, &p1),
                        Err(VerifyError::ShpleminiFailed),
                        "{flavour:?} {circuit} {name}"
                    );
                }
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
                *commitment = G1Point::from(-commitment.as_bn254());

                let (p0, p1) = verify_shplemini(&env, &tampered, &vk, &tp).expect(circuit);
                assert_eq!(
                    fold_and_check_pairing(&env, &Fr::zero_array(), &p0, &p1),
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
                *value = &*value + &Fr::ONE;
                assert_eq!(
                    claim(&tampered, &tp),
                    Err(VerifyError::ConsistencyCheckFailed),
                    "{circuit} value {k}"
                );
            }

            let mut tampered = tp.clone();
            tampered.gemini_r = &tp.gemini_r + &Fr::ONE;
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
            *last = G1Point::from(-last.as_bn254());

            let (p0, p1) = verify_shplemini(&env, &proof, &vk, &tp).expect(circuit);
            assert_eq!(
                fold_and_check_pairing(&env, &Fr::zero_array(), &p0, &p1),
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

    fn consistency(zk: &ZkProof, tp: &Transcript, log_n: usize) -> Result<(), VerifyError> {
        check_evals_consistency(
            &zk.libra_poly_evals,
            &tp.gemini_r,
            &tp.sumcheck_u_challenges,
            &zk.libra_evaluation,
            log_n,
        )
        .map_err(VerifyError::from)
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
        let g = Fr::from_array(&SUBGROUP_GENERATOR_INVERSE).inverse(env);
        let vanishing = r.pow(SUBGROUP_SIZE as u64) - &Fr::ONE;
        let scale = &vanishing * &Fr::from_u64(SUBGROUP_SIZE as u64).inverse(env);
        let lagrange = |i: usize| {
            let root = g.pow(i as u64);
            &root * &scale * &(r - &root).inverse(env)
        };
        let mut challenge_poly = lagrange(0);
        for (round, u) in u[..log_n].iter().enumerate() {
            for k in 0..LIBRA_UNIVARIATES_LENGTH {
                let i = 1 + LIBRA_UNIVARIATES_LENGTH * round + k;
                challenge_poly = challenge_poly + &(u.pow(k as u64) * &lagrange(i));
            }
        }

        let [e0, e1, e2] = [11, 13, 17].map(Fr::from_u64);
        let e3 = (&lagrange(0) * &e2
            + &((r - &g.pow(SUBGROUP_SIZE as u64 - 1)) * &(&e1 - &e2 - &(&e0 * &challenge_poly)))
            + &(&lagrange(SUBGROUP_SIZE - 1) * &(&e2 - libra_eval)))
            * &vanishing.inverse(env);
        [e0, e1, e2, e3]
    }

    #[test]
    fn subgroup_generator_inverse_has_order_256() {
        let h = Fr::from_array(&SUBGROUP_GENERATOR_INVERSE);
        assert_eq!(h.pow(SUBGROUP_SIZE as u64), Fr::ONE);
        assert_eq!(h.pow(SUBGROUP_SIZE as u64 / 2), -Fr::ONE);
        let g = Fr::from_array(&SUBGROUP_GENERATOR);
        assert_eq!(g * &h, Fr::ONE);
    }

    #[test]
    fn evals_consistency_holds_for_bb_proofs() {
        for circuit in circuits() {
            let env = Env::default();
            let f = Fixture::load(&circuit, FixtureFlavour::Zk);
            let (proof, tp, _) = reference_inputs(&env, &f, Flavour::Zk);
            let zk = proof.zk.as_ref().expect("ZK proof");
            assert_eq!(
                consistency(zk, &tp, f.bb_values.log_n()),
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
            let bump = |x: &Fr| x + &Fr::ONE;
            assert_eq!(consistency(&zk, &tp, log_n), Ok(()), "{circuit}");

            for k in 0..LIBRA_EVALUATIONS {
                let mut tampered = zk.clone();
                tampered.libra_poly_evals[k] = bump(&zk.libra_poly_evals[k]);
                let result = consistency(&tampered, &tp, log_n);
                assert_eq!(result, failed, "{circuit} libra_poly_evals[{k}]");
            }
            let mut tampered = zk.clone();
            tampered.libra_evaluation = bump(&zk.libra_evaluation);
            let result = consistency(&tampered, &tp, log_n);
            assert_eq!(result, failed, "{circuit} libra_evaluation");

            let mut tampered = tp.clone();
            tampered.gemini_r = bump(&tp.gemini_r);
            let result = consistency(&zk, &tampered, log_n);
            assert_eq!(result, failed, "{circuit} gemini_r");

            let mut tampered = tp.clone();
            tampered.sumcheck_u_challenges[log_n - 1] = bump(&tp.sumcheck_u_challenges[log_n - 1]);
            let result = consistency(&zk, &tampered, log_n);
            assert_eq!(result, failed, "{circuit} u[log_n - 1]");
        }
    }

    #[test]
    fn gemini_challenge_in_subgroup_is_rejected() {
        let env = Env::default();
        let h = Fr::from_array(&SUBGROUP_GENERATOR_INVERSE);
        for (name, r) in [
            ("1", Fr::ONE),
            ("g", h.inverse(&env)),
            ("g^-1", h),
            ("-1", -Fr::ONE),
        ] {
            let zero = Fr::zero_array();
            assert_eq!(
                check_evals_consistency(&zero, &r, &Fr::zero_array(), &zero[0], 5),
                Err(CheckError::GeminiChallengeInSubgroup),
                "r = {name}"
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
        let fr = |x: u64| Fr::from_u64(x);
        let u: [Fr; CONST_PROOF_SIZE_LOG_N] = array::from_fn(|i| fr(23 + i as u64));
        let libra_eval = fr(19);
        for (r, log_n) in [(fr(3), 1), (fr(3), CONST_PROOF_SIZE_LOG_N), (fr(0), 5)] {
            let evals = solved_libra_evals(&env, &r, &u, &libra_eval, log_n);
            let check = |u: &[Fr; CONST_PROOF_SIZE_LOG_N]| {
                check_evals_consistency(&evals, &r, u, &libra_eval, log_n)
            };
            assert_eq!(check(&u), Ok(()), "log n {log_n}");
            for round in 0..CONST_PROOF_SIZE_LOG_N {
                let mut tampered = u.clone();
                tampered[round] = &u[round] + &fr(1);
                let expected = if round < log_n {
                    Err(CheckError::ConsistencyCheckFailed)
                } else {
                    Ok(())
                };
                assert_eq!(check(&tampered), expected, "log n {log_n}, u[{round}]");
            }
        }
    }
}
