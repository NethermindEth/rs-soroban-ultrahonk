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
//!
//! For recursive batches, `verify_batch` uses [`PairingBatch`] to combine
//! folded pairs. The experimental `verify_batch_separate_pairs` method uses
//! [`crate::shplemini::OpeningBatch`] to weight openings and carried pairs
//! separately. Single proofs always use the fold.

use crate::ec::{LHS_G2_BYTES, RHS_G2_BYTES};
use crate::field::Fr;
use crate::hash::hash32;
use crate::proof::pairing_points;
use crate::types::{G1Point, GROUP_ELEMENT_SIZE, PAIRING_POINTS_SIZE};
use crate::verifier::VerifyError;
use soroban_sdk::{
    crypto::bn254::{Bn254Fr, Bn254G1Affine, Bn254G2Affine},
    Bytes, Env, Vec,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Schedule {
    Folded,
    #[cfg(feature = "experimental-recursive-batch")]
    Separate,
}

#[cfg(test)]
impl Schedule {
    pub(crate) const ALL: &'static [Self] = &[
        Self::Folded,
        #[cfg(feature = "experimental-recursive-batch")]
        Self::Separate,
    ];
}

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

/// Decode a non-default object for either the fold or a separate equation.
pub(crate) fn carried_pair(
    env: &Env,
    object: &[Fr; PAIRING_POINTS_SIZE],
) -> Result<(G1Point, G1Point), VerifyError> {
    let (p0, p1) = pairing_points_to_g1(env, object)?;
    let infinity = G1Point::infinity(env);
    if p0 == infinity || p1 == infinity {
        return Err(VerifyError::PointAtInfinity);
    }
    Ok((p0, p1))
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
    let (proof_p0, proof_p1) = carried_pair(env, pairing_point_object)?;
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
    check_pair(env, fold_pairing_points(env, pairing_point_object, p0, p1)?)
}

pub(crate) fn check_pair(env: &Env, (p0, p1): (G1Point, G1Point)) -> Result<(), VerifyError> {
    if pairing_check(env, p0.as_bn254(), p1.as_bn254()) {
        Ok(())
    } else {
        Err(VerifyError::ShpleminiFailed)
    }
}

/// One folded pair per proof, with weights fixed before the opening MSMs.
///
/// A pair is valid when `e(P0, [1]) * e(P1, [x]) == 1`. Both G2 points are
/// fixed, and the proof and key loaders check the G1 inputs. The curve group
/// G1 and the pairing target group both have prime order `r`.
///
/// Write the pairing product for pair `i` as `g^d_i` for a generator `g` of
/// the target group. Bilinearity gives the combined product exponent
/// `sum(d_i * c^i)`. Valid pairs have zero exponents. If any pair is invalid,
/// this is a nonzero polynomial of degree at most `n - 1`, with at most
/// `n - 1` roots. Each recursive fold happens within one proof, so it still
/// contributes just one coefficient.
///
/// The key, flavour, public inputs and full proof determine each folded pair
/// without using `c`. The batch hash binds them in order, including the KZG
/// quotient that comes after the last per-proof transcript challenge.
/// This fixes the coefficients before the random-oracle response for that
/// batch, assuming binding key and item hashes.
///
/// A uniform field challenge gives probability at most `(n - 1) / r`.
/// Each residue has at most `ceil(2^256 / r) = 6` preimages, so reduction
/// of a random Keccak-256 digest gives at most `6 * (n - 1) / 2^256`.
/// Sum this bound over distinct root queries, including the verifier's,
/// and add the probability of a key or leaf hash collision. This argument
/// covers only batching. Each proof still relies on the single verifier.
pub(crate) struct PairingBatch {
    p0s: Vec<Bn254G1Affine>,
    p1s: Vec<Bn254G1Affine>,
    weights: Vec<Bn254Fr>,
    challenge: Fr,
    last_weight: Option<Fr>,
}

impl PairingBatch {
    pub(crate) fn new(env: &Env, challenge: Fr) -> Self {
        Self {
            p0s: Vec::new(env),
            p1s: Vec::new(env),
            weights: Vec::new(env),
            challenge,
            last_weight: None,
        }
    }

    /// Folds the pairing points a proof carries into `p0` and `p1`, the pair
    /// `verify_shplemini` returns, and adds the result to the batch.
    ///
    /// # Errors
    ///
    /// What [`fold_pairing_points`] gives.
    pub(crate) fn push(
        &mut self,
        env: &Env,
        pairing_point_object: &[Fr; PAIRING_POINTS_SIZE],
        p0: &G1Point,
        p1: &G1Point,
    ) -> Result<(), VerifyError> {
        let (p0, p1) = fold_pairing_points(env, pairing_point_object, p0, p1)?;
        let weight = match &self.last_weight {
            None => Fr::one(env),
            Some(previous) => previous * &self.challenge,
        };
        self.p0s.push_back(p0.0);
        self.p1s.push_back(p1.0);
        self.weights.push_back(weight.0.clone());
        self.last_weight = Some(weight);
        Ok(())
    }

    /// Both weighted sums, in the order the pairing check takes them.
    pub(crate) fn aggregate(self, env: &Env) -> Result<(G1Point, G1Point), VerifyError> {
        if self.last_weight.is_none() {
            return Err(VerifyError::InvalidBatch);
        }
        let bn254 = env.crypto().bn254();
        Ok((
            G1Point(bn254.g1_msm(self.p0s, self.weights.clone())),
            G1Point(bn254.g1_msm(self.p1s, self.weights)),
        ))
    }

    #[cfg(test)]
    fn check(self, env: &Env) -> Result<(), VerifyError> {
        check_pair(env, self.aggregate(env)?)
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
        for case in recursive_cases() {
            let env = &case.harness.env;
            let flavour = case.harness.verifier.flavour();
            let (_, p0, p1) = opening(&case.harness);
            let mut too_wide = case.object.clone();
            too_wide[0] = fr(env, U256::ONE << 136);
            let mut off_curve = case.object.clone();
            off_curve[2] = &off_curve[2] + &Fr::one(env);
            let mut one_at_infinity = case.object.clone();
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
            object[i] = Fr::from_u64(&harness.env, 1);
            assert!(!pairing_points_are_default(&object), "limb {i}");
        }
    }

    /// Changing any limb of a recursive proof's object makes a coordinate that
    /// no longer belongs to a point on the curve.
    #[test]
    fn a_changed_limb_is_rejected() {
        for case in recursive_cases() {
            let flavour = case.harness.verifier.flavour();
            let one = Fr::one(&case.harness.env);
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
            let env = &case.harness.env;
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
                        object[base] = fr(env, lo);
                        object[base + 1] = fr(env, hi);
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
                    *limb = Fr::zero(&case.harness.env);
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
                    *limb = Fr::from_u64(env, value);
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

    /// `n` different valid pairs, multiples of the pair a proof ends with.
    fn valid_pairs(harness: &Harness, n: u64) -> std::vec::Vec<(G1Point, G1Point)> {
        let env = &harness.env;
        let (_, p0, p1) = opening(harness);
        (1..=n)
            .map(|k| (times(env, &p0, k), times(env, &p1, k)))
            .collect()
    }

    fn times(env: &Env, point: &G1Point, k: u64) -> G1Point {
        scaled(env, point, &Fr::from_u64(env, k))
    }

    fn scaled(env: &Env, point: &G1Point, k: &Fr) -> G1Point {
        G1Point(env.crypto().bn254().g1_mul(&point.0, &k.0))
    }

    fn sum(a: &G1Point, b: &G1Point) -> G1Point {
        G1Point(a.0.clone() + b.0.clone())
    }

    /// `pairs` in a batch, none of which carries pairing points.
    fn batch(env: &Env, pairs: &[(G1Point, G1Point)]) -> PairingBatch {
        let mut batch = PairingBatch::new(env, Fr::from_u64(env, 7));
        for (p0, p1) in pairs {
            batch
                .push(env, &Fr::zero_array(env), p0, p1)
                .unwrap_or_else(|e| panic!("{e:?}"));
        }
        batch
    }

    /// `(Σ weight^i * P0_i, Σ weight^i * P1_i)`, one multiplication at a time.
    fn combined(env: &Env, pairs: &[(G1Point, G1Point)], weight: &Fr) -> (G1Point, G1Point) {
        let infinity = || G1Point::infinity(env);
        pairs
            .iter()
            .enumerate()
            .fold((infinity(), infinity()), |(p0, p1), (i, pair)| {
                let power = weight.pow(i as u64);
                (
                    sum(&p0, &scaled(env, &pair.0, &power)),
                    sum(&p1, &scaled(env, &pair.1, &power)),
                )
            })
    }

    /// Adds `delta` to `P0` of the pair, or to `P1`.
    fn shift(pair: &mut (G1Point, G1Point), second: bool, delta: &G1Point) {
        let point = if second { &mut pair.1 } else { &mut pair.0 };
        *point = sum(point, delta);
    }

    /// Positions `i < j` in a batch of three, each with `P0` and with `P1`.
    fn two_positions() -> impl Iterator<Item = (usize, usize, bool)> {
        [(0, 1), (0, 2), (1, 2)]
            .into_iter()
            .flat_map(|(i, j)| [(i, j, false), (i, j, true)])
    }

    #[test]
    fn batch_weights_are_powers_of_the_challenge() {
        let harness = Harness::default(Flavour::NonZk.into());
        let env = &harness.env;
        let pairs = valid_pairs(&harness, 4);
        let batch = batch(env, &pairs);
        let challenge = Fr::from_u64(env, 7);
        let weights = &batch.weights;
        assert_eq!(weights.len() as usize, pairs.len());
        for (i, weight) in weights.iter().enumerate() {
            assert_eq!(weight, challenge.pow(i as u64).0, "weight {i}");
        }
    }

    #[test]
    fn valid_pairs_pass_with_one_pairing_check() {
        let harness = Harness::default(Flavour::NonZk.into());
        let env = &harness.env;
        let pairings = || {
            env.cost_estimate()
                .budget()
                .tracker(ContractCostType::Bn254Pairing)
                .iterations
        };
        let pairs = valid_pairs(&harness, 4);
        for n in 1..=pairs.len() {
            let batch = batch(env, &pairs[..n]);
            let before = (pairings(), hashes(env));
            assert_eq!(batch.check(env), Ok(()), "{n}");
            assert_eq!(pairings() - before.0, 1, "{n}");
            assert_eq!(hashes(env) - before.1, 0, "{n}");
        }
        assert_eq!(batch(env, &[]).check(env), Err(VerifyError::InvalidBatch));
    }

    #[test]
    fn an_invalid_pair_is_rejected_at_every_position() {
        let harness = Harness::default(Flavour::NonZk.into());
        let env = &harness.env;
        for n in 1..=3 {
            for i in 0..n {
                for second in [false, true] {
                    let mut pairs = valid_pairs(&harness, n as u64);
                    shift(&mut pairs[i], second, &G1Point::generator(env));
                    assert_eq!(
                        batch(env, &pairs).check(env),
                        Err(VerifyError::ShpleminiFailed),
                        "pair {i} of {n}, P1: {second}"
                    );
                }
            }
        }
    }

    /// Two errors that cancel out in the plain sum of the pairs.
    #[test]
    fn opposite_errors_are_rejected() {
        let harness = Harness::default(Flavour::NonZk.into());
        let env = &harness.env;
        let generator = G1Point::generator(env);
        for (i, j, second) in two_positions() {
            let mut pairs = valid_pairs(&harness, 3);
            shift(&mut pairs[i], second, &generator);
            shift(&mut pairs[j], second, &G1Point(-&generator.0));
            assert!(pairing_holds(env, &combined(env, &pairs, &Fr::one(env))));
            assert_eq!(
                batch(env, &pairs).check(env),
                Err(VerifyError::ShpleminiFailed),
                "pairs {i} and {j}, P1: {second}"
            );
        }
    }

    #[test]
    fn both_aggregates_match_individual_multiplications() {
        let harness = Harness::default(Flavour::NonZk.into());
        let env = &harness.env;
        let pairs = valid_pairs(&harness, 4);
        for n in 2..=pairs.len() {
            let pairs = &pairs[..n];
            assert_eq!(
                batch(env, pairs).aggregate(env).unwrap(),
                combined(env, pairs, &Fr::from_u64(env, 7))
            );
        }
    }

    // Hold a valid opening fixed after transcript verification. This isolates
    // the accumulator from the transcript change that editing a proof causes.
    #[cfg(feature = "experimental-recursive-batch")]
    #[test]
    fn shared_openings_include_each_carried_equation_in_order() {
        use crate::shplemini::OpeningBatch;

        for case in recursive_cases() {
            let h = &case.harness;
            let env = &h.env;
            let vk = h.vk();
            let tp = h.transcript();
            let mut proof = h.proof();
            let c = Fr::from_u64(env, 7);
            let point =
                |path| G1Point::try_from_bytes(env, &h.fixture.bb_values.point(path)).unwrap();
            let carried = (
                point("shplemini.fold.P0Other"),
                point("shplemini.fold.P1Other"),
            );
            for mask in 0..8 {
                let mut batch = OpeningBatch::new(env, &vk, &c, Schedule::Separate);
                let mut equations = std::vec::Vec::new();
                for i in 0..3 {
                    equations.push(case.before.clone());
                    proof.pairing_point_object = if mask & (1 << i) != 0 {
                        equations.push(carried.clone());
                        case.object.clone()
                    } else {
                        Fr::zero_array(env)
                    };
                    batch.push(&proof, &tp).unwrap();
                }
                let actual = batch.aggregate().unwrap();
                assert_eq!(actual, combined(env, &equations, &c), "mask {mask:03b}");
                assert_eq!(check_pair(env, actual), Ok(()));
            }
        }
    }

    #[cfg(feature = "experimental-recursive-batch")]
    #[test]
    fn shared_openings_reject_a_bad_carried_pair_at_each_position() {
        use crate::shplemini::OpeningBatch;

        for case in recursive_cases() {
            let h = &case.harness;
            let env = &h.env;
            let vk = h.vk();
            let tp = h.transcript();
            let mut proof = h.proof();
            let c = Fr::from_u64(env, 7);
            for bad in 0..3 {
                let mut batch = OpeningBatch::new(env, &vk, &c, Schedule::Separate);
                for i in 0..3 {
                    proof.pairing_point_object = case.object.clone();
                    if i == bad {
                        proof.pairing_point_object.rotate_left(4);
                    }
                    batch.push(&proof, &tp).unwrap();
                }
                assert_eq!(
                    check_pair(env, batch.aggregate().unwrap()),
                    Err(VerifyError::ShpleminiFailed)
                );
            }
        }
    }

    #[cfg(feature = "experimental-recursive-batch")]
    #[test]
    fn shared_openings_reject_either_carried_point_at_infinity() {
        use crate::shplemini::OpeningBatch;

        for case in recursive_cases() {
            let h = &case.harness;
            let vk = h.vk();
            let tp = h.transcript();
            let challenge = Fr::from_u64(&h.env, 7);
            for start in [0, 4] {
                let mut proof = h.proof();
                proof.pairing_point_object[start..start + 4].fill(Fr::zero(&h.env));
                let mut batch = OpeningBatch::new(&h.env, &vk, &challenge, Schedule::Separate);
                assert_eq!(
                    batch.push(&proof, &tp),
                    Err(VerifyError::PointAtInfinity),
                    "{:?} point {}",
                    h.verifier.flavour(),
                    start / 4
                );
            }
        }
    }

    /// The default schedule folds the carried pair as `verify` does.
    #[test]
    fn a_batch_checks_the_carried_pairs() {
        for case in recursive_cases() {
            let env = &case.harness.env;
            let flavour = case.harness.verifier.flavour();
            let (p0, p1) = &case.before;
            let check = |object: &[Fr; PAIRING_POINTS_SIZE]| {
                let mut batch = PairingBatch::new(env, Fr::from_u64(env, 7));
                batch.push(env, &case.object, p0, p1)?;
                batch.push(env, object, p0, p1)?;
                batch.check(env)
            };
            assert_eq!(check(&case.object), Ok(()), "{flavour:?}");

            let mut swapped = case.object.clone();
            swapped.rotate_left(4);
            assert_eq!(
                check(&swapped),
                Err(VerifyError::ShpleminiFailed),
                "{flavour:?}"
            );

            let mut one_at_infinity = case.object.clone();
            one_at_infinity[4..].fill(Fr::zero(env));
            assert_eq!(
                check(&one_at_infinity),
                Err(VerifyError::PointAtInfinity),
                "{flavour:?}"
            );
        }
    }
}
