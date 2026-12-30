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
//! [`PairingBatch`] carries the same idea across proofs: each proof ends with
//! one folded pair, and one pairing check covers a random combination of them.

use crate::ec::{LHS_G2_BYTES, RHS_G2_BYTES};
use crate::field::Fr;
use crate::hash::{hash32, hash_to_fr};
use crate::proof::pairing_points;
use crate::types::{G1Point, GROUP_ELEMENT_SIZE, PAIRING_POINTS_SIZE};
use crate::verifier::VerifyError;
use soroban_sdk::{
    crypto::bn254::{Bn254Fr, Bn254G1Affine, Bn254G2Affine},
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
/// [`load_proof_from_slice`](crate::proof::load_proof_from_slice) makes the same
/// checks when it reads the object, so they cannot fail for a proof it returned.
/// They are made again because this function takes any eight scalars.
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

/// The folded pairs of several proofs, which one pairing check covers.
///
/// Call a pair `(P0, P1)` valid when `e(P0, [1]) * e(P1, [x]) == 1`. A single
/// pair is checked as it is, without a challenge, so the check is exact. For two
/// or more pairs `(P0_i, P1_i)`, with `i` counted from 0, [`Self::check`] draws
/// one challenge `c` and checks that `(Σ c^i * P0_i, Σ c^i * P1_i)` is valid.
/// The rest of this argument is about that case.
///
/// If every pair is valid, so is the combination. For the other direction,
/// write the pairing product of pair `i` as `g^(d_i)`, where `g` generates the
/// target group, whose order is the scalar-field modulus `r`. The pair is
/// valid only if `d_i` is 0. The combination is valid only if `Σ d_i * c^i` is
/// 0. With an invalid pair among `n`, that sum is a nonzero polynomial in `c`
/// of degree at most `n - 1`, so at most `n - 1` of the `r` possible challenges
/// let it pass.
///
/// This holds only if the pairs are fixed before `c` is known, so `c` is the
/// hash of all of them. The transcripts' challenges could not replace it: they
/// are drawn before the prover sends the KZG quotient, which is in both points
/// of the pair. Two copies of a proof with the quotients `Q + D` and `Q - D`
/// have the same transcript and opposite errors, which cancel out unless the
/// weights depend on the quotients.
///
/// The argument assumes that:
///
/// - Keccak-256 behaves like a random function, as every other challenge of the
///   verifier already does. A uniform field challenge gives a bound of
///   `(n - 1) / r` per distinct batch of pairs. Reducing a 256-bit digest
///   modulo `r` gives a slightly uneven distribution, so this fraction is
///   an estimate for the implementation.
/// - Every point is on the curve. `load_proof_from_slice` checks the points of the proof,
///   and the others are results of the host's curve operations. G1 has the prime
///   order `r`, so a point on the curve is also in the group.
/// - `[1]` and `[x]` are the two fixed G2 points of the pairing check, so a caller
///   cannot choose them.
///
/// It covers only the step from the pairs to one check. That each pair is valid
/// only for a valid proof rests on the rest of the verifier, as in `verify`.
pub(crate) struct PairingBatch {
    p0s: Vec<Bn254G1Affine>,
    p1s: Vec<Bn254G1Affine>,
}

impl PairingBatch {
    pub(crate) fn new(env: &Env) -> Self {
        Self {
            p0s: Vec::new(env),
            p1s: Vec::new(env),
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
        self.p0s.push_back(p0.0);
        self.p1s.push_back(p1.0);
        Ok(())
    }

    /// The Keccak hash of every pair in the batch, each as `P0` then `P1` and
    /// each point as `x || y`, reduced modulo the scalar-field modulus. The
    /// input's length gives the number of pairs.
    fn challenge(&self, env: &Env) -> Fr {
        let mut pairs = Bytes::new(env);
        for (p0, p1) in self.p0s.iter().zip(self.p1s.iter()) {
            pairs.append(p0.as_bytes().as_ref());
            pairs.append(p1.as_bytes().as_ref());
        }
        hash_to_fr(&pairs)
    }

    #[inline(always)]
    fn weights(&self, env: &Env) -> Vec<Bn254Fr> {
        let challenge = self.challenge(env);
        let mut weight = Fr::one(env);
        let mut weights: Vec<Bn254Fr> = Vec::new(env);
        for _ in 0..self.p0s.len() {
            weights.push_back(weight.0.clone());
            weight = weight * &challenge;
        }
        weights
    }

    /// Runs one pairing check that covers every pair in the batch.
    ///
    /// # Errors
    ///
    /// [`VerifyError::InvalidBatch`] when no pair was added, and
    /// [`VerifyError::ShpleminiFailed`] when a pair is invalid.
    pub(crate) fn check(self, env: &Env) -> Result<(), VerifyError> {
        let (p0, p1) = match (self.p0s.first(), self.p1s.first()) {
            // One pair needs no weight, which makes its check the one `verify` runs.
            (Some(p0), Some(p1)) if self.p0s.len() == 1 => (p0, p1),
            (Some(_), Some(_)) => {
                let weights = self.weights(env);
                let bn254 = env.crypto().bn254();
                (
                    bn254.g1_msm(self.p0s, weights.clone()),
                    bn254.g1_msm(self.p1s, weights),
                )
            }
            _ => return Err(VerifyError::InvalidBatch),
        };
        if pairing_check(env, &p0, &p1) {
            Ok(())
        } else {
            Err(VerifyError::ShpleminiFailed)
        }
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

    /// The proof as `load_proof_from_slice` reads it, and the pair its opening check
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
        let mut batch = PairingBatch::new(env);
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
        let challenge = batch.challenge(env);
        let weights = batch.weights(env);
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
            assert_eq!(hashes(env) - before.1, u64::from(n > 1), "{n}");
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

    /// The attack that a point missing from the hash would allow. One pair is
    /// invalid from the start. The attacker reads the challenge and then changes
    /// one point of another pair so that the errors cancel out under it. The batch
    /// is safe only because that last change gives a new challenge, so each point
    /// of the batch takes a turn as the one that is changed last.
    #[test]
    fn an_error_fitted_to_the_challenge_is_rejected() {
        let harness = Harness::default(Flavour::NonZk.into());
        let env = &harness.env;
        let generator = G1Point::generator(env);
        for (i, j, second) in two_positions() {
            for (fixed, fitted) in [(i, j), (j, i)] {
                let mut pairs = valid_pairs(&harness, 3);
                shift(&mut pairs[fixed], second, &generator);
                let seen = batch(env, &pairs).challenge(env);
                let ratio = seen.pow(fixed as u64) * seen.pow(fitted as u64).inverse();
                let cancelling = scaled(env, &generator, &-ratio);
                shift(&mut pairs[fitted], second, &cancelling);
                assert!(pairing_holds(env, &combined(env, &pairs, &seen)));
                assert_eq!(
                    batch(env, &pairs).check(env),
                    Err(VerifyError::ShpleminiFailed),
                    "fixed {fixed}, fitted {fitted}, P1: {second}"
                );
            }
        }
    }

    #[test]
    fn the_batch_challenge_hashes_every_point_in_order() {
        let harness = Harness::default(Flavour::NonZk.into());
        let env = &harness.env;
        let pairs = valid_pairs(&harness, 3);
        let bytes: std::vec::Vec<u8> = pairs
            .iter()
            .flat_map(|(p0, p1)| [p0.to_bytes(), p1.to_bytes()].concat())
            .collect();
        assert_eq!(bytes.len(), 3 * 2 * GROUP_ELEMENT_SIZE);
        assert_eq!(
            batch(env, &pairs).challenge(env),
            hash_to_fr(&Bytes::from_slice(env, &bytes))
        );
    }

    /// A batch folds the pair a recursive proof carries, as `verify` does.
    #[test]
    fn a_batch_checks_the_carried_pairs() {
        for case in recursive_cases() {
            let env = &case.harness.env;
            let flavour = case.harness.verifier.flavour();
            let (p0, p1) = &case.before;
            let check = |object: &[Fr; PAIRING_POINTS_SIZE]| {
                let mut batch = PairingBatch::new(env);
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
