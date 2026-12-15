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

use crate::field::Fr;
use crate::hash::hash32;
use crate::proof::pairing_points;
use crate::types::{G1Point, GROUP_ELEMENT_SIZE, PAIRING_POINTS_SIZE};
use crate::verifier::VerifyError;
use soroban_sdk::{Bytes, Env};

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
pub(crate) fn fold_pairing_points(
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

#[cfg(test)]
mod tests {
    //! Compared with the values bb's own verifier computed for the same proofs.
    //!
    //! `recursive` is the one circuit that verifies another proof, so its proofs
    //! are the ones with pairing points to fold. The opening check that produces
    //! the pair to fold them into is not ported yet, so the tests take that pair
    //! from bb's reference values.

    extern crate std;

    use super::*;
    use crate::{
        ec::pairing_check, proof::load_proof, types::BN254_FP_MODULUS_BE, UltraHonkVerifier,
    };
    use ruint::aliases::U256;
    use soroban_sdk::testutils::Ledger;
    use soroban_sdk::xdr::ContractCostType;
    use std::{format, string::String};
    use ultrahonk_test_utils::{circuits, Fixture, Flavour as FixtureFlavour, Reference};

    const FLAVOURS: [FixtureFlavour; 2] = [FixtureFlavour::NonZk, FixtureFlavour::Zk];
    const RECURSIVE: &str = "recursive";

    /// BN254 base-field modulus, `Q` in bb's Solidity verifier.
    const Q: U256 = U256::from_be_bytes(BN254_FP_MODULUS_BE);

    type Object = [Fr; PAIRING_POINTS_SIZE];

    fn test_env() -> Env {
        let env = Env::default();
        env.ledger().set_protocol_version(28);
        env.cost_estimate().budget().reset_unlimited();
        env
    }

    /// A proof's pairing-point object as `load_proof` reads it, with bb's
    /// reference values for the proof.
    struct Case {
        env: Env,
        object: Object,
        reference: Reference,
    }

    impl Case {
        fn of(name: &str, fixture_flavour: FixtureFlavour) -> Self {
            let env = test_env();
            let fixture = Fixture::load(name, fixture_flavour);
            let flavour = fixture_flavour.into();
            let verifier =
                UltraHonkVerifier::new(&env, flavour, &Bytes::from_slice(&env, &fixture.vk))
                    .unwrap();
            let proof = load_proof(
                &env,
                flavour,
                verifier.vk().log_circuit_size as usize,
                &Bytes::from_slice(&env, &fixture.proof),
            )
            .unwrap();
            Self {
                object: proof.pairing_point_object,
                reference: fixture.reference,
                env,
            }
        }

        /// A point bb wrote down, by its name under `shplemini`.
        fn point(&self, name: &str) -> G1Point {
            let bytes = self.reference.point(&format!("shplemini.{name}"));
            G1Point::try_from_bytes(&self.env, &bytes).unwrap()
        }

        /// The pair bb's opening check ended with, before any fold.
        fn before_fold(&self) -> (G1Point, G1Point) {
            if self.reference.flag("shplemini.pairingPointsDefault") {
                (self.point("P0"), self.point("P1"))
            } else {
                (
                    self.point("fold.P0BeforeFold"),
                    self.point("fold.P1BeforeFold"),
                )
            }
        }

        fn fold(&self, object: &Object) -> Result<(G1Point, G1Point), VerifyError> {
            let (p0, p1) = self.before_fold();
            fold_pairing_points(&self.env, object, &p0, &p1)
        }

        /// The object with one limb replaced by a small number.
        fn with_limb(&self, index: usize, value: u64) -> Object {
            let mut object = self.object.clone();
            object[index] = Fr::from_u64(&self.env, value);
            object
        }

        fn pairing_holds(&self, (p0, p1): &(G1Point, G1Point)) -> bool {
            pairing_check(&self.env, p0.as_bn254(), p1.as_bn254())
        }

        fn hashes(&self) -> u64 {
            self.env
                .cost_estimate()
                .budget()
                .tracker(ContractCostType::ComputeKeccak256Hash)
                .iterations
        }
    }

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    /// A coordinate's low 136-bit limb and high limb.
    fn split_coordinate(coordinate: U256) -> (U256, U256) {
        (
            coordinate & ((U256::ONE << 136) - U256::ONE),
            coordinate >> 136,
        )
    }

    fn fr(env: &Env, word: U256) -> Fr {
        Fr::from_array(env, &word.to_be_bytes())
    }

    /// The proof's two points, the separator and the folded pair all equal
    /// bb's, and the folded pair passes the pairing check.
    #[test]
    fn the_fold_of_a_recursive_proof_equals_bbs() {
        for flavour in FLAVOURS {
            let case = Case::of(RECURSIVE, flavour);
            assert!(!case.reference.flag("shplemini.pairingPointsDefault"));
            assert!(!pairing_points_are_default(&case.object));

            let (proof_p0, proof_p1) = pairing_points_to_g1(&case.env, &case.object).unwrap();
            assert_eq!(proof_p0, case.point("fold.P0Other"), "{flavour:?}");
            assert_eq!(proof_p1, case.point("fold.P1Other"), "{flavour:?}");

            let (p0, p1) = case.before_fold();
            let separator = recursion_separator(&case.env, &proof_p0, &proof_p1, &p0, &p1);
            assert_eq!(
                hex(&separator.to_bytes()),
                hex(&case.reference.word("shplemini.fold.recursionSeparator")),
                "{flavour:?}"
            );

            let before = case.hashes();
            let folded = case.fold(&case.object).unwrap();
            assert_eq!(case.hashes() - before, 1, "{flavour:?}");
            assert_eq!(folded.0, case.point("P0"), "{flavour:?}");
            assert_eq!(folded.1, case.point("P1"), "{flavour:?}");
            assert!(case.pairing_holds(&folded), "{flavour:?}");
        }
    }

    /// A recursive proof stands for two pairing checks: its own and the one of
    /// the proof its circuit verified. Each holds by itself, and the fold makes
    /// one check of them.
    #[test]
    fn both_checks_of_a_recursive_proof_hold_before_the_fold() {
        for flavour in FLAVOURS {
            let case = Case::of(RECURSIVE, flavour);
            assert!(case.pairing_holds(&case.before_fold()), "{flavour:?}");
            let inner = pairing_points_to_g1(&case.env, &case.object).unwrap();
            assert!(case.pairing_holds(&inner), "{flavour:?}");
        }
    }

    /// Every other circuit verifies no proof. Its object is eight zero limbs,
    /// bb skips the fold, and the pair stays as the opening check left it.
    #[test]
    fn a_proof_without_pairing_points_is_left_as_it_is() {
        let names = circuits();
        assert!(names.iter().any(|n| n == RECURSIVE));
        for name in names.iter().filter(|n| *n != RECURSIVE) {
            for flavour in FLAVOURS {
                let case = Case::of(name, flavour);
                assert!(
                    case.reference.flag("shplemini.pairingPointsDefault"),
                    "{name}"
                );
                assert!(pairing_points_are_default(&case.object), "{name}");

                let before = case.hashes();
                let folded = case.fold(&case.object).unwrap();
                assert_eq!(case.hashes() - before, 0, "{name} {flavour:?}");
                assert_eq!(
                    folded,
                    (case.point("P0"), case.point("P1")),
                    "{name} {flavour:?}"
                );
                assert!(case.pairing_holds(&folded), "{name} {flavour:?}");
            }
        }
    }

    /// One limb that is not zero is enough for the object not to be the default.
    #[test]
    fn one_nonzero_limb_makes_the_object_not_the_default() {
        let case = Case::of("simple_circuit", FixtureFlavour::NonZk);
        for i in 0..PAIRING_POINTS_SIZE {
            assert!(
                !pairing_points_are_default(&case.with_limb(i, 1)),
                "limb {i}"
            );
        }
    }

    /// Changing any limb of a recursive proof's object makes a coordinate that
    /// no longer belongs to a point on the curve.
    #[test]
    fn a_changed_limb_is_rejected() {
        for flavour in FLAVOURS {
            let case = Case::of(RECURSIVE, flavour);
            let one = Fr::one(&case.env);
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

    /// A coordinate at or above `Q` is rejected, while its limbs still fit their
    /// widths.
    #[test]
    fn a_coordinate_at_or_above_q_is_rejected() {
        for flavour in FLAVOURS {
            let case = Case::of(RECURSIVE, flavour);
            let (q_lo, q_hi) = split_coordinate(Q);

            for point in 0..2 {
                for coordinate in 0..2 {
                    for (lo, hi) in [
                        (q_lo, q_hi),
                        split_coordinate(Q + U256::ONE),
                        (q_lo, q_hi + U256::ONE),
                    ] {
                        let mut object = case.object.clone();
                        let base = 4 * point + 2 * coordinate;
                        object[base] = fr(&case.env, lo);
                        object[base + 1] = fr(&case.env, hi);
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

    /// A low limb has 136 bits and a high limb 120. One bit more is rejected
    /// before the limbs are put together.
    #[test]
    fn a_limb_that_is_too_wide_is_rejected() {
        let case = Case::of(RECURSIVE, FixtureFlavour::NonZk);
        for i in 0..PAIRING_POINTS_SIZE {
            let bits = if i % 2 == 0 { 136 } else { 120 };
            let mut object = case.object.clone();
            object[i] = fr(&case.env, U256::ONE << bits);

            assert_eq!(
                case.fold(&object),
                Err(VerifyError::LimbOutOfRange),
                "limb {i}"
            );
        }
    }

    /// bb rejects an object with a point at infinity unless it is the default,
    /// which has both.
    #[test]
    fn a_single_point_at_infinity_is_rejected() {
        for flavour in FLAVOURS {
            let case = Case::of(RECURSIVE, flavour);
            for point in 0..2 {
                let mut object = case.object.clone();
                for limb in &mut object[4 * point..4 * point + 4] {
                    *limb = Fr::zero(&case.env);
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
        for flavour in FLAVOURS {
            let case = Case::of(RECURSIVE, flavour);
            // The generator (1, 2) in the place of each point in turn.
            for point in 0..2 {
                let mut object = case.object.clone();
                for (limb, value) in object[4 * point..].iter_mut().zip([1, 0, 2, 0]) {
                    *limb = Fr::from_u64(&case.env, value);
                }
                let folded = case.fold(&object).unwrap();
                assert_ne!(folded.0, case.point("P0"), "{flavour:?}, point {point}");
                assert_ne!(folded.1, case.point("P1"), "{flavour:?}, point {point}");
                assert!(!case.pairing_holds(&folded), "{flavour:?}, point {point}");
            }
        }
    }

    /// The separator depends on all four points, so a pair that moved cannot be
    /// folded with the separator of another pair.
    #[test]
    fn the_separator_depends_on_every_point() {
        let case = Case::of(RECURSIVE, FixtureFlavour::NonZk);
        let (proof_p0, proof_p1) = pairing_points_to_g1(&case.env, &case.object).unwrap();
        let (p0, p1) = case.before_fold();
        let points = [proof_p0, proof_p1, p0, p1];
        let separator =
            |p: &[G1Point; 4]| recursion_separator(&case.env, &p[0], &p[1], &p[2], &p[3]);
        let original = separator(&points);
        for i in 0..4 {
            let mut changed = points.clone();
            changed[i] = G1Point::generator(&case.env);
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
        let case = Case::of(RECURSIVE, FixtureFlavour::NonZk);
        let infinity = G1Point::infinity(&case.env);
        let folded = fold_pairing_points(&case.env, &case.object, &infinity, &infinity).unwrap();
        assert_eq!(
            folded,
            pairing_points_to_g1(&case.env, &case.object).unwrap()
        );
    }
}
