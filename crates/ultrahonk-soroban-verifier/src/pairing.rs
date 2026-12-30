//! The final pairing check, after the fold of a proof's pairing points:
//! [`ultrahonk_core::pairing`] on the Soroban host.
//!
//! Only the tests of this stage use this module: the verifier calls
//! [`ultrahonk_core::verify::verify`], which runs every stage.

use crate::field::Fr;
use crate::host::SorobanHost;
use crate::types::{G1Point, PAIRING_POINTS_SIZE};
use crate::verifier::VerifyError;
use soroban_sdk::Env;
use ultrahonk_core::pairing as core_pairing;

/// Runs one pairing check that covers both `p0` and `p1`, the pair
/// `verify_shplemini` returns, and the pair a recursive proof carries:
/// [`core_pairing::fold_and_check_pairing`].
///
/// # Errors
///
/// The errors of the fold, and [`VerifyError::ShpleminiFailed`] when the
/// pairing check fails.
// bb v6.1.0: honk_contract.hpp, verifyShplemini, arePairingPointsDefault to pairing; honk_zk_contract.hpp, verifyShplemini, arePairingPointsDefault to pairing
pub(crate) fn fold_and_check_pairing(
    env: &Env,
    pairing_point_object: &[Fr; PAIRING_POINTS_SIZE],
    p0: &G1Point,
    p1: &G1Point,
) -> Result<(), VerifyError> {
    let host = &mut SorobanHost(env, ());
    if core_pairing::fold_and_check_pairing(host, pairing_point_object, p0, p1)? {
        Ok(())
    } else {
        Err(VerifyError::ShpleminiFailed)
    }
}

#[cfg(test)]
mod tests {
    //! Compared with the values bb's own verifier computed for the same proofs.
    //!
    //! `recursive` is the one circuit that verifies another proof, so its proofs
    //! are the ones with pairing points to fold.

    use super::*;
    use crate::host::pairing_check;
    use crate::{
        shplemini::verify_shplemini,
        test_support::{split_limbs, HarnessExt},
        types::Proof,
        Flavour,
    };
    use ruint::aliases::U256;
    use soroban_sdk::xdr::ContractCostType;
    use ultrahonk_test_utils::{
        circuits, Fixture, Harness, BN254_FP_MODULUS, DEFAULT_CIRCUIT, RECURSIVE_CIRCUIT,
    };

    fn pairing_points_are_default(object: &[Fr; PAIRING_POINTS_SIZE]) -> bool {
        core_pairing::pairing_points_are_default(object)
    }

    /// The object's two points: [`ultrahonk_core::proof::pairing_points`] of its canonical
    /// limbs.
    fn pairing_points_to_g1(
        env: &Env,
        object: &[Fr; PAIRING_POINTS_SIZE],
    ) -> Result<(G1Point, G1Point), VerifyError> {
        let words = object.each_ref().map(Fr::to_bytes);
        let [p0, p1] = ultrahonk_core::proof::pairing_points(&SorobanHost(env, ()), &words)?;
        Ok((p0, p1))
    }

    fn recursion_separator(
        env: &Env,
        proof_p0: &G1Point,
        proof_p1: &G1Point,
        p0: &G1Point,
        p1: &G1Point,
    ) -> Fr {
        core_pairing::recursion_separator(&mut SorobanHost(env, ()), proof_p0, proof_p1, p0, p1)
    }

    /// The pair for the pairing check: `p0` and `p1` themselves for the default object,
    /// [`core_pairing::fold_pairing_points`] otherwise.
    fn fold_pairing_points(
        env: &Env,
        object: &[Fr; PAIRING_POINTS_SIZE],
        p0: &G1Point,
        p1: &G1Point,
    ) -> Result<(G1Point, G1Point), VerifyError> {
        if pairing_points_are_default(object) {
            return Ok((p0.clone(), p1.clone()));
        }
        Ok(core_pairing::fold_pairing_points(
            &mut SorobanHost(env, ()),
            object,
            p0,
            p1,
        )?)
    }

    /// A proof's pairing-point object, and the pairs bb had before and after the fold.
    struct BbFold {
        harness: Harness,
        object: [Fr; PAIRING_POINTS_SIZE],
        before: (G1Point, G1Point),
        after: (G1Point, G1Point),
    }

    impl BbFold {
        fn of(circuit: &str, flavour: Flavour) -> Self {
            let harness = Harness::of(circuit, flavour.into());
            let values = &harness.fixture.bb_values;
            let point = |name: &str| {
                let bytes = values.point(&format!("shplemini.{name}"));
                G1Point::try_from_bytes(&harness.env, &bytes).unwrap()
            };
            let after = (point("P0"), point("P1"));
            let before = if values.flag("shplemini.pairingPointsDefault") {
                after.clone()
            } else {
                (point("fold.P0BeforeFold"), point("fold.P1BeforeFold"))
            };
            let object = harness.proof().pairing_point_object;
            Self {
                harness,
                object,
                before,
                after,
            }
        }

        /// `object` folded into the pair bb's opening check ended with.
        fn fold(
            &self,
            object: &[Fr; PAIRING_POINTS_SIZE],
        ) -> Result<(G1Point, G1Point), VerifyError> {
            fold_pairing_points(&self.harness.env, object, &self.before.0, &self.before.1)
        }
    }

    /// The recursive circuit's fold in every flavour.
    fn recursive_cases() -> impl Iterator<Item = BbFold> {
        Flavour::all()
            .into_iter()
            .map(|flavour| BbFold::of(RECURSIVE_CIRCUIT, flavour))
    }

    fn pairing_holds(env: &Env, (p0, p1): &(G1Point, G1Point)) -> bool {
        pairing_check(env, p0.as_bn254(), p1.as_bn254())
    }

    fn hashes(env: &Env) -> u64 {
        env.cost_estimate()
            .budget()
            .tracker(ContractCostType::ComputeKeccak256Hash)
            .iterations
    }

    fn fr(word: U256) -> Fr {
        Fr::from_array(&word.to_be_bytes())
    }

    /// The proof as `load_proof` reads it, and the pair its opening check
    /// ends with. The challenges come from the transcript, not from bb's
    /// values, so the proof bytes are the only input.
    fn opening(harness: &Harness) -> (Proof, G1Point, G1Point) {
        let proof = harness.proof();
        let (p0, p1) = verify_shplemini(&harness.env, &proof, &harness.vk(), &harness.transcript())
            .unwrap_or_else(|e| panic!("{e:?}"));
        (proof, p0, p1)
    }

    #[test]
    fn every_proof_passes() {
        for flavour in Flavour::all() {
            for circuit in circuits() {
                let harness = Harness::of(&circuit, flavour.into());
                let (proof, p0, p1) = opening(&harness);
                assert_eq!(
                    fold_and_check_pairing(&harness.env, &proof.pairing_point_object, &p0, &p1),
                    Ok(()),
                    "{flavour:?} {circuit}"
                );
            }
        }
    }

    /// From the proof bytes to the pair bb gives to its pairing check.
    #[test]
    fn the_opening_pair_folds_to_bbs_final_pair() {
        for case in recursive_cases() {
            let flavour = case.harness.verifier.flavour();
            let (proof, p0, p1) = opening(&case.harness);
            let folded =
                fold_pairing_points(&case.harness.env, &proof.pairing_point_object, &p0, &p1)
                    .unwrap();
            assert_ne!(folded, (p0, p1), "{flavour:?}");
            assert_eq!(folded, case.after, "{flavour:?}");
        }
    }

    /// Each change leaves two valid points on the curve, so the fold runs and
    /// the pairing check is what rejects the proof. The verifier's own pair
    /// is unchanged and passes alone.
    #[test]
    fn a_carried_pair_that_fails_its_own_check_is_rejected() {
        for case in recursive_cases() {
            let env = &case.harness.env;
            let flavour = case.harness.verifier.flavour();
            let (_, p0, p1) = opening(&case.harness);
            assert!(pairing_holds(env, &(p0.clone(), p1.clone())), "{flavour:?}");
            let carried = &case.object;
            let mut swapped = carried.clone();
            swapped.rotate_left(4);
            let mut p0_twice = carried.clone();
            p0_twice[4..].clone_from_slice(&carried[..4]);
            let mut p1_twice = carried.clone();
            p1_twice[..4].clone_from_slice(&carried[4..]);

            for (name, object) in [
                ("P0' and P1' swapped", swapped),
                ("P0' in both places", p0_twice),
                ("P1' in both places", p1_twice),
            ] {
                assert_eq!(
                    fold_and_check_pairing(env, &object, &p0, &p1),
                    Err(VerifyError::ShpleminiFailed),
                    "{flavour:?} {name}"
                );
            }
        }
    }

    /// The carried pair cannot make up for a failing pair of the verifier's
    /// own, and the default object, which skips the fold, cannot either.
    #[test]
    fn a_failing_opening_pair_is_rejected_with_or_without_a_fold() {
        for flavour in Flavour::all() {
            for circuit in [RECURSIVE_CIRCUIT, DEFAULT_CIRCUIT] {
                let harness = Harness::of(circuit, flavour.into());
                let env = &harness.env;
                let (proof, p0, p1) = opening(&harness);
                let shifted = |p: &G1Point| {
                    G1Point::from(p.as_bn254().clone() + G1Point::generator(env).as_bn254().clone())
                };

                for (name, p0, p1) in [
                    ("P0 shifted", &shifted(&p0), &p1),
                    ("P1 shifted", &p0, &shifted(&p1)),
                ] {
                    assert_eq!(
                        fold_and_check_pairing(env, &proof.pairing_point_object, p0, p1),
                        Err(VerifyError::ShpleminiFailed),
                        "{flavour:?} {circuit} {name}"
                    );
                }
            }
        }
    }

    #[test]
    fn errors_of_the_fold_are_returned() {
        for case in recursive_cases() {
            let env = &case.harness.env;
            let flavour = case.harness.verifier.flavour();
            let (_, p0, p1) = opening(&case.harness);
            let mut too_wide = case.object.clone();
            too_wide[0] = fr(U256::ONE << 136);
            let mut off_curve = case.object.clone();
            off_curve[2] = &off_curve[2] + &Fr::ONE;
            let mut one_at_infinity = case.object.clone();
            one_at_infinity[4..].fill(Fr::ZERO);

            for (name, object, expected) in [
                ("limb 0 of 137 bits", too_wide, VerifyError::LimbOutOfRange),
                ("P0' off the curve", off_curve, VerifyError::InvalidPoint),
                (
                    "P1' at infinity",
                    one_at_infinity,
                    VerifyError::PointAtInfinity,
                ),
            ] {
                assert_eq!(
                    fold_and_check_pairing(env, &object, &p0, &p1),
                    Err(expected),
                    "{flavour:?} {name}"
                );
            }
        }
    }

    /// The proof's two points, the separator and the folded pair all equal
    /// bb's, and the folded pair passes the pairing check.
    #[test]
    fn the_fold_of_a_recursive_proof_equals_bbs() {
        for case in recursive_cases() {
            let env = &case.harness.env;
            let values = &case.harness.fixture.bb_values;
            let flavour = case.harness.verifier.flavour();
            let bb_point = |name: &str| G1Point::try_from_bytes(env, &values.point(name)).unwrap();
            assert!(!values.flag("shplemini.pairingPointsDefault"));
            assert!(!pairing_points_are_default(&case.object));

            let (proof_p0, proof_p1) = pairing_points_to_g1(env, &case.object).unwrap();
            assert_eq!(proof_p0, bb_point("shplemini.fold.P0Other"), "{flavour:?}");
            assert_eq!(proof_p1, bb_point("shplemini.fold.P1Other"), "{flavour:?}");

            let (p0, p1) = &case.before;
            let separator = recursion_separator(env, &proof_p0, &proof_p1, p0, p1);
            assert_eq!(
                hex::encode(separator.to_bytes()),
                hex::encode(values.word("shplemini.fold.recursionSeparator")),
                "{flavour:?}"
            );

            let before = hashes(env);
            let folded = case.fold(&case.object).unwrap();
            assert_eq!(hashes(env) - before, 1, "{flavour:?}");
            assert_eq!(folded, case.after, "{flavour:?}");
            assert!(pairing_holds(env, &folded), "{flavour:?}");
        }
    }

    /// A recursive proof stands for two pairing checks: its own and the one of
    /// the proof its circuit verified. Each holds by itself, and the fold makes
    /// one check of them.
    #[test]
    fn both_checks_of_a_recursive_proof_hold_before_the_fold() {
        for case in recursive_cases() {
            let env = &case.harness.env;
            let flavour = case.harness.verifier.flavour();
            assert!(pairing_holds(env, &case.before), "{flavour:?}");
            let inner = pairing_points_to_g1(env, &case.object).unwrap();
            assert!(pairing_holds(env, &inner), "{flavour:?}");
        }
    }

    /// Every other circuit verifies no proof. Its object is eight zero limbs,
    /// bb skips the fold, and the pair stays as the opening check left it.
    #[test]
    fn a_proof_without_pairing_points_is_left_as_it_is() {
        let names = circuits();
        assert!(names.iter().any(|n| n == RECURSIVE_CIRCUIT));
        for name in names.iter().filter(|n| *n != RECURSIVE_CIRCUIT) {
            for flavour in Flavour::all() {
                let case = BbFold::of(name, flavour);
                let env = &case.harness.env;
                assert!(
                    case.harness
                        .fixture
                        .bb_values
                        .flag("shplemini.pairingPointsDefault"),
                    "{name}"
                );
                assert!(pairing_points_are_default(&case.object), "{name}");

                let before = hashes(env);
                let folded = case.fold(&case.object).unwrap();
                assert_eq!(hashes(env) - before, 0, "{name} {flavour:?}");
                assert_eq!(folded, case.after, "{name} {flavour:?}");
                assert!(pairing_holds(env, &folded), "{name} {flavour:?}");
            }
        }
    }

    /// One limb that is not zero is enough for the object not to be the default.
    #[test]
    fn one_nonzero_limb_makes_the_object_not_the_default() {
        let harness = Harness::default(Flavour::NonZk.into());
        for i in 0..PAIRING_POINTS_SIZE {
            let mut object = harness.proof().pairing_point_object;
            object[i] = Fr::from_u64(1);
            assert!(!pairing_points_are_default(&object), "limb {i}");
        }
    }

    /// Changing any limb of a recursive proof's object makes a coordinate that
    /// no longer belongs to a point on the curve.
    #[test]
    fn a_changed_limb_is_rejected() {
        for case in recursive_cases() {
            let flavour = case.harness.verifier.flavour();
            let one = Fr::ONE;
            for i in 0..PAIRING_POINTS_SIZE {
                let mut object = case.object.clone();
                object[i] = &object[i] + &one;
                assert_eq!(
                    case.fold(&object),
                    Err(VerifyError::InvalidPoint),
                    "{flavour:?}, limb {i}"
                );
            }
        }
    }

    /// A coordinate at or above q is rejected, while its limbs still fit their
    /// widths.
    #[test]
    fn a_coordinate_at_or_above_q_is_rejected() {
        for case in recursive_cases() {
            let flavour = case.harness.verifier.flavour();
            let (q_lo, q_hi) = split_limbs(BN254_FP_MODULUS);

            for point in 0..2 {
                for coordinate in 0..2 {
                    for (lo, hi) in [
                        (q_lo, q_hi),
                        split_limbs(BN254_FP_MODULUS + U256::ONE),
                        (q_lo, q_hi + U256::ONE),
                    ] {
                        let mut object = case.object.clone();
                        let base = 4 * point + 2 * coordinate;
                        object[base] = fr(lo);
                        object[base + 1] = fr(hi);
                        assert_eq!(
                            case.fold(&object),
                            Err(VerifyError::InvalidPoint),
                            "{flavour:?}, point {point}, coordinate {coordinate}"
                        );
                    }
                }
            }
        }
    }

    /// bb rejects an object with a point at infinity unless it is the default,
    /// which has both.
    #[test]
    fn a_single_point_at_infinity_is_rejected() {
        for case in recursive_cases() {
            let flavour = case.harness.verifier.flavour();
            for point in 0..2 {
                let mut object = case.object.clone();
                for limb in &mut object[4 * point..4 * point + 4] {
                    *limb = Fr::ZERO;
                }
                assert_eq!(
                    case.fold(&object),
                    Err(VerifyError::PointAtInfinity),
                    "{flavour:?}, point {point}"
                );
            }
        }
    }

    /// Points that are well formed but are not the ones the inner proof left
    /// pass every check on the object. The pairing check is what rejects them.
    #[test]
    fn other_valid_points_fail_the_pairing_check() {
        for case in recursive_cases() {
            let env = &case.harness.env;
            let flavour = case.harness.verifier.flavour();
            // The generator (1, 2) in the place of each point in turn.
            for point in 0..2 {
                let mut object = case.object.clone();
                for (limb, value) in object[4 * point..].iter_mut().zip([1, 0, 2, 0]) {
                    *limb = Fr::from_u64(value);
                }
                let folded = case.fold(&object).unwrap();
                assert_ne!(folded.0, case.after.0, "{flavour:?}, point {point}");
                assert_ne!(folded.1, case.after.1, "{flavour:?}, point {point}");
                assert!(!pairing_holds(env, &folded), "{flavour:?}, point {point}");
            }
        }
    }

    /// The separator depends on all four points, so a pair that moved cannot be
    /// folded with the separator of another pair.
    #[test]
    fn the_separator_depends_on_every_point() {
        let case = BbFold::of(RECURSIVE_CIRCUIT, Flavour::NonZk);
        let env = &case.harness.env;
        let (proof_p0, proof_p1) = pairing_points_to_g1(env, &case.object).unwrap();
        let (p0, p1) = case.before.clone();
        let points = [proof_p0, proof_p1, p0, p1];
        let separator = |p: &[G1Point; 4]| recursion_separator(env, &p[0], &p[1], &p[2], &p[3]);
        let original = separator(&points);
        for i in 0..4 {
            let mut changed = points.clone();
            changed[i] = G1Point::generator(env);
            assert_ne!(separator(&changed), original, "point {i}");
            // The order matters as well.
            let mut swapped = points.clone();
            swapped.swap(i, (i + 1) % 4);
            assert_ne!(separator(&swapped), original, "point {i}");
        }
    }

    /// The host adds and multiplies the point at infinity like any other point.
    #[test]
    fn a_pair_at_infinity_folds_to_the_proofs_points() {
        let case = BbFold::of(RECURSIVE_CIRCUIT, Flavour::NonZk);
        let env = &case.harness.env;
        let infinity = G1Point::infinity(env);
        let folded = fold_pairing_points(env, &case.object, &infinity, &infinity).unwrap();
        assert_eq!(folded, pairing_points_to_g1(env, &case.object).unwrap());
    }

    #[test]
    fn pairing_check_on_identity_is_true() {
        let env = Env::default();
        let o = G1Point::infinity(&env);
        assert!(pairing_check(&env, o.as_bn254(), o.as_bn254()));
    }

    #[test]
    fn pairing_check_on_generator_pair_is_false() {
        let env = Env::default();
        let g = G1Point::generator(&env);
        assert!(!pairing_check(&env, g.as_bn254(), g.as_bn254()));
    }

    /// bb's (P0, P1) passes and (P1, P0) does not, so the two G1 inputs and the two
    /// G2 points are each paired in bb's order. The identity and generator pairs
    /// above cannot show this: they give the same result in either order.
    #[test]
    fn pairing_check_takes_bbs_pair_in_order() {
        let env = Env::default();
        for flavour in Flavour::all() {
            let bb_values = Fixture::load("identity", flavour.into()).bb_values;
            let point = |name| G1Point::try_from_bytes(&env, &bb_values.point(name)).unwrap();
            let (p0, p1) = (point("shplemini.P0"), point("shplemini.P1"));
            assert!(
                pairing_check(&env, p0.as_bn254(), p1.as_bn254()),
                "{flavour:?}"
            );
            assert!(
                !pairing_check(&env, p1.as_bn254(), p0.as_bn254()),
                "{flavour:?}"
            );
        }
    }
}
