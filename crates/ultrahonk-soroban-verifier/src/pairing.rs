//! The fold of a proof's pairing points into the final pairing check.
//!
//! A circuit that verifies another proof does not run that proof's pairing
//! check, which is too expensive inside a circuit. It hands the two points
//! the check would take to its own verifier, as the pairing-point object at
//! the front of the proof. The verifier owes that check. It pays it together
//! with its own: both pairs go into one pairing check, with the verifier's
//! pair multiplied by a challenge first, so that the two checks cannot cancel
//! each other out.
//!
//! A circuit that verifies no proof has an object of eight zero limbs, and
//! there is nothing to fold.

use crate::ec::{LHS_G2_BYTES, RHS_G2_BYTES};
use crate::field::Fr;
use crate::hash::hash32;
use crate::proof::pairing_points;
use crate::types::{G1Point, GROUP_ELEMENT_SIZE, PAIRING_POINTS_SIZE};
use crate::verifier::VerifyError;
use soroban_sdk::{
    crypto::bn254::{Bn254G1Affine, Bn254G2Affine},
    Bytes, Env, Vec,
};

/// Whether the pairing-point object is the default one, eight zero limbs,
/// which a proof has when its circuit verifies no other proof.
// bb v6.1.0: honk_contract.hpp, arePairingPointsDefault; honk_zk_contract.hpp, arePairingPointsDefault
pub(crate) fn pairing_points_are_default(pairing_point_object: &[Fr; PAIRING_POINTS_SIZE]) -> bool {
    pairing_point_object.iter().all(Fr::is_zero)
}

/// The two points of a pairing-point object, `P0` then `P1`. The limbs are
/// `x_lo, x_hi, y_lo, y_hi` of each point in turn, and a coordinate is
/// `lo + hi * 2^136`.
///
/// [`load_proof`](crate::proof::load_proof) makes the same checks when it
/// reads the object, so they cannot fail for a proof it returned. They are
/// made again because this function takes any eight scalars.
///
/// # Errors
///
/// - [`VerifyError::LimbOutOfRange`] when a low limb is wider than 136 bits
///   or a high limb is wider than 120.
/// - [`VerifyError::InvalidPoint`] when a coordinate is at or above the
///   base-field modulus or a point is not on the curve.
// bb v6.1.0: honk_contract.hpp, convertPairingPointsToG1; honk_zk_contract.hpp, convertPairingPointsToG1
pub(crate) fn pairing_points_to_g1(
    env: &Env,
    pairing_point_object: &[Fr; PAIRING_POINTS_SIZE],
) -> Result<(G1Point, G1Point), VerifyError> {
    let bytes = pairing_point_object.each_ref().map(Fr::to_bytes);
    let [p0, p1] = pairing_points(env, bytes.each_ref())?;
    Ok((p0, p1))
}

/// The challenge that multiplies the verifier's own pair in the fold: the
/// Keccak hash of the proof's two points and then the verifier's two, each as
/// `x || y`, reduced modulo the scalar-field modulus.
///
/// `p1` is the point that goes into the pairing check, which is the negated
/// KZG quotient commitment.
// bb v6.1.0: honk_contract.hpp, generateRecursionSeparator; honk_zk_contract.hpp, generateRecursionSeparator
pub(crate) fn recursion_separator(
    env: &Env,
    proof_p0: &G1Point,
    proof_p1: &G1Point,
    p0: &G1Point,
    p1: &G1Point,
) -> Fr {
    let mut elements = [0u8; 4 * GROUP_ELEMENT_SIZE];
    for (chunk, point) in elements
        .as_chunks_mut::<GROUP_ELEMENT_SIZE>()
        .0
        .iter_mut()
        .zip([proof_p0, proof_p1, p0, p1])
    {
        *chunk = point.to_bytes();
    }
    let digest = hash32(&Bytes::from_array(env, &elements));
    Fr::from_array(env, &digest.to_array())
}

/// Folds the pairing points a proof carries into `p0` and `p1`, the pair its
/// own opening check ends with, and returns the pair for the pairing check.
///
/// With the default object the pair is returned as it is. Otherwise, with
/// the proof's points `P0'` and `P1'` and the separator `s` of
/// [`recursion_separator`], the result is `s * p0 + P0'` and `s * p1 + P1'`.
///
/// `p0` and `p1` must be on the curve, as the results of the host's MSM and
/// of a negation are.
///
/// # Errors
///
/// What [`pairing_points_to_g1`] gives, and
/// [`VerifyError::PointAtInfinity`] when one of the proof's two points is the
/// point at infinity.
// bb v6.1.0: honk_contract.hpp, verifyShplemini; honk_zk_contract.hpp, verifyShplemini
fn fold_pairing_points(
    env: &Env,
    pairing_point_object: &[Fr; PAIRING_POINTS_SIZE],
    p0: &G1Point,
    p1: &G1Point,
) -> Result<(G1Point, G1Point), VerifyError> {
    if pairing_points_are_default(pairing_point_object) {
        return Ok((p0.clone(), p1.clone()));
    }
    let (proof_p0, proof_p1) = pairing_points_to_g1(env, pairing_point_object)?;
    let infinity = G1Point::infinity(env);
    if proof_p0 == infinity || proof_p1 == infinity {
        return Err(VerifyError::PointAtInfinity);
    }
    let separator = recursion_separator(env, &proof_p0, &proof_p1, p0, p1);

    let bn254 = env.crypto().bn254();
    let fold = |point: &G1Point, other: &G1Point| {
        G1Point(bn254.g1_add(&bn254.g1_mul(&point.0, &separator.0), &other.0))
    };
    Ok((fold(p0, &proof_p0), fold(p1, &proof_p1)))
}

/// Pairing product check e(P0, rhs_g2) * e(P1, lhs_g2) == 1
///
/// bb v6.1.0: honk_contract.hpp, pairing
fn pairing_check(env: &Env, p0: &Bn254G1Affine, p1: &Bn254G1Affine) -> bool {
    let mut g1s: Vec<Bn254G1Affine> = Vec::new(env);
    g1s.push_back(p0.clone());
    g1s.push_back(p1.clone());
    let mut g2s: Vec<Bn254G2Affine> = Vec::new(env);
    g2s.push_back(Bn254G2Affine::from_array(env, &RHS_G2_BYTES));
    g2s.push_back(Bn254G2Affine::from_array(env, &LHS_G2_BYTES));
    env.crypto().bn254().pairing_check(g1s, g2s)
}

/// Runs one pairing check that covers both `p0` and `p1`, the pair
/// `verify_shplemini` returns, and the pair a recursive proof carries.
// bb v6.1.0: honk_contract.hpp, verifyShplemini, arePairingPointsDefault to pairing; honk_zk_contract.hpp, verifyShplemini, arePairingPointsDefault to pairing
pub(crate) fn fold_and_check_pairing(
    env: &Env,
    pairing_point_object: &[Fr; PAIRING_POINTS_SIZE],
    p0: &G1Point,
    p1: &G1Point,
) -> Result<(), VerifyError> {
    let (p0, p1) = fold_pairing_points(env, pairing_point_object, p0, p1)?;
    if pairing_check(env, p0.as_bn254(), p1.as_bn254()) {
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

    type PairingObject = [Fr; PAIRING_POINTS_SIZE];

    /// The proof's pairing-point object as `load_proof` reads it.
    fn pairing_object_of(harness: &Harness) -> PairingObject {
        harness.proof().pairing_point_object
    }

    /// A point bb wrote down, by its name under `shplemini`.
    fn bb_shplemini_point(harness: &Harness, name: &str) -> G1Point {
        let bytes = harness
            .fixture
            .bb_values
            .point(&format!("shplemini.{name}"));
        G1Point::try_from_bytes(&harness.env, &bytes).unwrap()
    }

    /// The pair bb's opening check ended with, before any fold.
    fn before_fold(harness: &Harness) -> (G1Point, G1Point) {
        if harness
            .fixture
            .bb_values
            .flag("shplemini.pairingPointsDefault")
        {
            (
                bb_shplemini_point(harness, "P0"),
                bb_shplemini_point(harness, "P1"),
            )
        } else {
            (
                bb_shplemini_point(harness, "fold.P0BeforeFold"),
                bb_shplemini_point(harness, "fold.P1BeforeFold"),
            )
        }
    }

    /// `object` folded into the pair bb's opening check ended with.
    fn fold(harness: &Harness, object: &PairingObject) -> Result<(G1Point, G1Point), VerifyError> {
        let (p0, p1) = before_fold(harness);
        fold_pairing_points(&harness.env, object, &p0, &p1)
    }

    /// The proof's object with one limb replaced by a small number.
    fn with_limb(harness: &Harness, index: usize, value: u64) -> PairingObject {
        let mut object = pairing_object_of(harness);
        object[index] = Fr::from_u64(&harness.env, value);
        object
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

    fn fr(env: &Env, word: U256) -> Fr {
        Fr::from_array(env, &word.to_be_bytes())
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
        for flavour in Flavour::all() {
            let harness = Harness::of(RECURSIVE_CIRCUIT, flavour.into());
            let (proof, p0, p1) = opening(&harness);
            let folded =
                fold_pairing_points(&harness.env, &proof.pairing_point_object, &p0, &p1).unwrap();
            assert_ne!(folded, (p0, p1), "{flavour:?}");
            assert_eq!(
                folded.0,
                bb_shplemini_point(&harness, "P0"),
                "{flavour:?} P0"
            );
            assert_eq!(
                folded.1,
                bb_shplemini_point(&harness, "P1"),
                "{flavour:?} P1"
            );
        }
    }

    /// Each change leaves two valid points on the curve, so the fold runs and
    /// the pairing check is what rejects the proof. The verifier's own pair
    /// is unchanged and passes alone.
    #[test]
    fn a_carried_pair_that_fails_its_own_check_is_rejected() {
        for flavour in Flavour::all() {
            let harness = Harness::of(RECURSIVE_CIRCUIT, flavour.into());
            let env = &harness.env;
            let (proof, p0, p1) = opening(&harness);
            assert!(pairing_holds(env, &(p0.clone(), p1.clone())));
            let carried = &proof.pairing_point_object;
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
                let shifted = |p: &G1Point| G1Point(p.0.clone() + G1Point::generator(env).0);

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
        for flavour in Flavour::all() {
            let harness = Harness::of(RECURSIVE_CIRCUIT, flavour.into());
            let env = &harness.env;
            let (proof, p0, p1) = opening(&harness);
            let mut too_wide = proof.pairing_point_object.clone();
            too_wide[0] = fr(env, U256::ONE << 136);
            let mut off_curve = proof.pairing_point_object.clone();
            off_curve[2] = &off_curve[2] + &Fr::one(env);
            let mut one_at_infinity = proof.pairing_point_object.clone();
            one_at_infinity[4..].fill(Fr::zero(env));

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
        for flavour in Flavour::all() {
            let harness = Harness::of(RECURSIVE_CIRCUIT, flavour.into());
            assert!(!harness
                .fixture
                .bb_values
                .flag("shplemini.pairingPointsDefault"));
            assert!(!pairing_points_are_default(&pairing_object_of(&harness)));

            let (proof_p0, proof_p1) =
                pairing_points_to_g1(&harness.env, &pairing_object_of(&harness)).unwrap();
            assert_eq!(
                proof_p0,
                bb_shplemini_point(&harness, "fold.P0Other"),
                "{flavour:?}"
            );
            assert_eq!(
                proof_p1,
                bb_shplemini_point(&harness, "fold.P1Other"),
                "{flavour:?}"
            );

            let (p0, p1) = before_fold(&harness);
            let separator = recursion_separator(&harness.env, &proof_p0, &proof_p1, &p0, &p1);
            assert_eq!(
                hex::encode(separator.to_bytes()),
                hex::encode(
                    harness
                        .fixture
                        .bb_values
                        .word("shplemini.fold.recursionSeparator")
                ),
                "{flavour:?}"
            );

            let object = pairing_object_of(&harness);

            let before = hashes(&harness.env);
            let folded = fold(&harness, &object).unwrap();
            assert_eq!(hashes(&harness.env) - before, 1, "{flavour:?}");
            assert_eq!(folded.0, bb_shplemini_point(&harness, "P0"), "{flavour:?}");
            assert_eq!(folded.1, bb_shplemini_point(&harness, "P1"), "{flavour:?}");
            assert!(pairing_holds(&harness.env, &folded), "{flavour:?}");
        }
    }

    /// A recursive proof stands for two pairing checks: its own and the one of
    /// the proof its circuit verified. Each holds by itself, and the fold makes
    /// one check of them.
    #[test]
    fn both_checks_of_a_recursive_proof_hold_before_the_fold() {
        for flavour in Flavour::all() {
            let harness = Harness::of(RECURSIVE_CIRCUIT, flavour.into());
            assert!(
                pairing_holds(&harness.env, &before_fold(&harness)),
                "{flavour:?}"
            );
            let inner = pairing_points_to_g1(&harness.env, &pairing_object_of(&harness)).unwrap();
            assert!(pairing_holds(&harness.env, &inner), "{flavour:?}");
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
                let harness = Harness::of(name, flavour.into());
                assert!(
                    harness
                        .fixture
                        .bb_values
                        .flag("shplemini.pairingPointsDefault"),
                    "{name}"
                );
                let object = pairing_object_of(&harness);
                assert!(pairing_points_are_default(&object), "{name}");

                let before = hashes(&harness.env);
                let folded = fold(&harness, &object).unwrap();
                assert_eq!(hashes(&harness.env) - before, 0, "{name} {flavour:?}");
                assert_eq!(
                    folded,
                    (
                        bb_shplemini_point(&harness, "P0"),
                        bb_shplemini_point(&harness, "P1")
                    ),
                    "{name} {flavour:?}"
                );
                assert!(pairing_holds(&harness.env, &folded), "{name} {flavour:?}");
            }
        }
    }

    /// One limb that is not zero is enough for the object not to be the default.
    #[test]
    fn one_nonzero_limb_makes_the_object_not_the_default() {
        let harness = Harness::default(Flavour::NonZk.into());
        for i in 0..PAIRING_POINTS_SIZE {
            assert!(
                !pairing_points_are_default(&with_limb(&harness, i, 1)),
                "limb {i}"
            );
        }
    }

    /// Changing any limb of a recursive proof's object makes a coordinate that
    /// no longer belongs to a point on the curve.
    #[test]
    fn a_changed_limb_is_rejected() {
        for flavour in Flavour::all() {
            let harness = Harness::of(RECURSIVE_CIRCUIT, flavour.into());
            let one = Fr::one(&harness.env);
            for i in 0..PAIRING_POINTS_SIZE {
                let mut object = pairing_object_of(&harness);
                object[i] = &object[i] + &one;
                assert_eq!(
                    fold(&harness, &object),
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
        for flavour in Flavour::all() {
            let harness = Harness::of(RECURSIVE_CIRCUIT, flavour.into());
            let (q_lo, q_hi) = split_limbs(BN254_FP_MODULUS);

            for point in 0..2 {
                for coordinate in 0..2 {
                    for (lo, hi) in [
                        (q_lo, q_hi),
                        split_limbs(BN254_FP_MODULUS + U256::ONE),
                        (q_lo, q_hi + U256::ONE),
                    ] {
                        let mut object = pairing_object_of(&harness);
                        let base = 4 * point + 2 * coordinate;
                        object[base] = fr(&harness.env, lo);
                        object[base + 1] = fr(&harness.env, hi);
                        assert_eq!(
                            fold(&harness, &object),
                            Err(VerifyError::InvalidPoint),
                            "{flavour:?}, point {point}, coordinate {coordinate}"
                        );
                    }
                }
            }
        }
    }

    /// A low limb has 136 bits and a high limb 120. One bit more is rejected
    /// before the limbs are put together.
    #[test]
    fn a_limb_that_is_too_wide_is_rejected() {
        let harness = Harness::of(RECURSIVE_CIRCUIT, Flavour::NonZk.into());
        for i in 0..PAIRING_POINTS_SIZE {
            let bits = if i % 2 == 0 { 136 } else { 120 };
            let mut object = pairing_object_of(&harness);
            object[i] = fr(&harness.env, U256::ONE << bits);

            assert_eq!(
                fold(&harness, &object),
                Err(VerifyError::LimbOutOfRange),
                "limb {i}"
            );
        }
    }

    /// bb rejects an object with a point at infinity unless it is the default,
    /// which has both.
    #[test]
    fn a_single_point_at_infinity_is_rejected() {
        for flavour in Flavour::all() {
            let harness = Harness::of(RECURSIVE_CIRCUIT, flavour.into());
            for point in 0..2 {
                let mut object = pairing_object_of(&harness);
                for limb in &mut object[4 * point..4 * point + 4] {
                    *limb = Fr::zero(&harness.env);
                }
                assert_eq!(
                    fold(&harness, &object),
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
        for flavour in Flavour::all() {
            let harness = Harness::of(RECURSIVE_CIRCUIT, flavour.into());
            // The generator (1, 2) in the place of each point in turn.
            for point in 0..2 {
                let mut object = pairing_object_of(&harness);
                for (limb, value) in object[4 * point..].iter_mut().zip([1, 0, 2, 0]) {
                    *limb = Fr::from_u64(&harness.env, value);
                }
                let folded = fold(&harness, &object).unwrap();
                assert_ne!(
                    folded.0,
                    bb_shplemini_point(&harness, "P0"),
                    "{flavour:?}, point {point}"
                );
                assert_ne!(
                    folded.1,
                    bb_shplemini_point(&harness, "P1"),
                    "{flavour:?}, point {point}"
                );
                assert!(
                    !pairing_holds(&harness.env, &folded),
                    "{flavour:?}, point {point}"
                );
            }
        }
    }

    /// The separator depends on all four points, so a pair that moved cannot be
    /// folded with the separator of another pair.
    #[test]
    fn the_separator_depends_on_every_point() {
        let harness = Harness::of(RECURSIVE_CIRCUIT, Flavour::NonZk.into());
        let (proof_p0, proof_p1) =
            pairing_points_to_g1(&harness.env, &pairing_object_of(&harness)).unwrap();
        let (p0, p1) = before_fold(&harness);
        let points = [proof_p0, proof_p1, p0, p1];
        let separator =
            |p: &[G1Point; 4]| recursion_separator(&harness.env, &p[0], &p[1], &p[2], &p[3]);
        let original = separator(&points);
        for i in 0..4 {
            let mut changed = points.clone();
            changed[i] = G1Point::generator(&harness.env);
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
        let harness = Harness::of(RECURSIVE_CIRCUIT, Flavour::NonZk.into());
        let infinity = G1Point::infinity(&harness.env);
        let folded = fold_pairing_points(
            &harness.env,
            &pairing_object_of(&harness),
            &infinity,
            &infinity,
        )
        .unwrap();
        assert_eq!(
            folded,
            pairing_points_to_g1(&harness.env, &pairing_object_of(&harness)).unwrap()
        );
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
