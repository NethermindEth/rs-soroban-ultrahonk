//! The fold of a proof's pairing points, compared with the values bb's own
//! verifier computed for the same proofs.
//!
//! `recursive` is the one circuit that verifies another proof, so its proofs
//! are the ones with pairing points to fold. The opening check that produces
//! the pair to fold them into is private to the crate, so these tests take
//! that pair from bb's reference values. The unit tests in `src/pairing.rs`
//! fold into the pair the opening check computes.

use soroban_sdk::xdr::ContractCostType;
use soroban_sdk::{testutils::Ledger, Bytes, Env};
use ultrahonk_soroban_verifier::ec::pairing_check;
use ultrahonk_soroban_verifier::field::Fr;
use ultrahonk_soroban_verifier::pairing::{
    fold_pairing_points, pairing_points_are_default, pairing_points_to_g1, recursion_separator,
};
use ultrahonk_soroban_verifier::proof::load_proof;
use ultrahonk_soroban_verifier::types::{G1Point, PAIRING_POINTS_SIZE};
use ultrahonk_soroban_verifier::{Flavour, UltraHonkVerifier, VerifyError};
use ultrahonk_test_utils::{circuits, Fixture, Reference, Q};

const FLAVOURS: [Flavour; 2] = [Flavour::NonZk, Flavour::Zk];
const RECURSIVE: &str = "recursive";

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
    fn of(name: &str, flavour: Flavour) -> Self {
        let env = test_env();
        let fixture = Fixture::load(name, flavour);
        let verifier =
            UltraHonkVerifier::new(&env, flavour, &Bytes::from_slice(&env, &fixture.vk)).unwrap();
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

fn split_coordinate(coordinate: &[u8; 32]) -> ([u8; 32], [u8; 32]) {
    let mut lo = [0u8; 32];
    let mut hi = [0u8; 32];
    lo[15..].copy_from_slice(&coordinate[15..]);
    hi[17..].copy_from_slice(&coordinate[..15]);
    (lo, hi)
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
    let case = Case::of("simple_circuit", Flavour::NonZk);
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
        let (q_lo, q_hi) = split_coordinate(&Q);
        let mut q_plus_one = Q;
        q_plus_one[31] += 1;
        let (q_plus_one_lo, q_plus_one_hi) = split_coordinate(&q_plus_one);
        let mut hi_above_q = q_hi;
        hi_above_q[31] += 1;

        for point in 0..2 {
            for coordinate in 0..2 {
                for (lo, hi) in [
                    (&q_lo, &q_hi),
                    (&q_plus_one_lo, &q_plus_one_hi),
                    (&q_lo, &hi_above_q),
                ] {
                    let mut object = case.object.clone();
                    let base = 4 * point + 2 * coordinate;
                    object[base] = Fr::from_array(&case.env, lo);
                    object[base + 1] = Fr::from_array(&case.env, hi);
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
    let case = Case::of(RECURSIVE, Flavour::NonZk);
    for i in 0..PAIRING_POINTS_SIZE {
        let bits = if i % 2 == 0 { 136 } else { 120 };
        let mut word = [0u8; 32];
        word[31 - bits / 8] = 1;
        let mut object = case.object.clone();
        object[i] = Fr::from_array(&case.env, &word);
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
    let case = Case::of(RECURSIVE, Flavour::NonZk);
    let (proof_p0, proof_p1) = pairing_points_to_g1(&case.env, &case.object).unwrap();
    let (p0, p1) = case.before_fold();
    let points = [proof_p0, proof_p1, p0, p1];
    let separator = |p: &[G1Point; 4]| recursion_separator(&case.env, &p[0], &p[1], &p[2], &p[3]);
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
    let case = Case::of(RECURSIVE, Flavour::NonZk);
    let infinity = G1Point::infinity(&case.env);
    let folded = fold_pairing_points(&case.env, &case.object, &infinity, &infinity).unwrap();
    assert_eq!(
        folded,
        pairing_points_to_g1(&case.env, &case.object).unwrap()
    );
}
