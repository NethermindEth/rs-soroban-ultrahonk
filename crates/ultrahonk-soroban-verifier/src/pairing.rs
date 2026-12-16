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

use crate::ec::pairing_check;
use crate::field::Fr;
use crate::hash::hash32;
use crate::proof::pairing_points;
use crate::types::{G1Point, GROUP_ELEMENT_SIZE, PAIRING_POINTS_SIZE};
use crate::verifier::VerifyError;
use soroban_sdk::{Bytes, Env};

/// Whether the pairing-point object is the default one, eight zero limbs,
/// which a proof has when its circuit verifies no other proof.
// bb v6.1.0: honk_contract.hpp, arePairingPointsDefault; honk_zk_contract.hpp, arePairingPointsDefault
pub fn pairing_points_are_default(pairing_point_object: &[Fr; PAIRING_POINTS_SIZE]) -> bool {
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
pub fn pairing_points_to_g1(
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
pub fn recursion_separator(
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
pub fn fold_pairing_points(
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

/// Runs one pairing check that covers both `p0` and `p1`, the pair
/// `verify_shplemini` returns, and the pair a recursive proof carries.
// bb v6.1.0: honk_contract.hpp, verifyShplemini, arePairingPointsDefault to pairing; honk_zk_contract.hpp, verifyShplemini, arePairingPointsDefault to pairing
pub fn fold_and_check_pairing(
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
    extern crate std;

    use super::*;
    use crate::{
        hash::hash_to_fr, proof::load_proof, shplemini::verify_shplemini,
        transcript::generate_transcript, types::Proof, vk::load_vk_from_bytes,
    };
    use soroban_sdk::testutils::Ledger;
    use ultrahonk_test_utils::{circuits, Fixture, Flavour as FixtureFlavour};

    const FLAVOURS: [FixtureFlavour; 2] = [FixtureFlavour::NonZk, FixtureFlavour::Zk];
    const RECURSIVE: &str = "recursive";

    type Object = [Fr; PAIRING_POINTS_SIZE];

    fn test_env() -> Env {
        let env = Env::default();
        env.ledger().set_protocol_version(28);
        env.cost_estimate().budget().reset_unlimited();
        env
    }

    /// The proof as `load_proof` reads it, and the pair its opening check
    /// ends with. The challenges come from the transcript, not from bb's
    /// reference values, so the proof bytes are the only input.
    fn opening(env: &Env, circuit: &str, flavour: FixtureFlavour) -> (Proof, G1Point, G1Point) {
        let f = Fixture::load(circuit, flavour);
        let vk_bytes = Bytes::from_slice(env, &f.vk);
        let vk = load_vk_from_bytes(env, &vk_bytes).expect("bb's key");
        let log_n = vk.log_circuit_size as usize;
        let proof_bytes = Bytes::from_slice(env, &f.proof);
        let proof = load_proof(env, flavour.into(), log_n, &proof_bytes).expect("bb's proof");
        let public_inputs = Bytes::from_slice(env, &f.public_inputs);
        let tp = generate_transcript(env, &proof, &public_inputs, &hash_to_fr(&vk_bytes), log_n);
        let (p0, p1) = verify_shplemini(env, &proof, &vk, &tp)
            .unwrap_or_else(|e| panic!("{flavour:?} {circuit}: {e:?}"));
        (proof, p0, p1)
    }

    /// The pairing-point object of two points: `x_lo, x_hi, y_lo, y_hi` of
    /// each, where `lo` holds the low 136 bits of a coordinate and `hi` the
    /// rest.
    fn object_of(env: &Env, p0: &G1Point, p1: &G1Point) -> Object {
        let mut limbs = [[0u8; 32]; PAIRING_POINTS_SIZE];
        for (point, point_limbs) in [p0, p1].into_iter().zip(limbs.chunks_mut(4)) {
            let bytes = point.to_bytes();
            for (coordinate, [lo, hi]) in bytes
                .chunks(32)
                .zip(point_limbs.as_chunks_mut::<2>().0.iter_mut())
            {
                lo[15..].copy_from_slice(&coordinate[15..]);
                hi[17..].copy_from_slice(&coordinate[..15]);
            }
        }
        limbs.map(|limb| Fr::from_array(env, &limb))
    }

    #[test]
    fn every_proof_passes() {
        for flavour in FLAVOURS {
            for circuit in circuits() {
                let env = test_env();
                let (proof, p0, p1) = opening(&env, &circuit, flavour);
                assert_eq!(
                    fold_and_check_pairing(&env, &proof.pairing_point_object, &p0, &p1),
                    Ok(()),
                    "{flavour:?} {circuit}"
                );
            }
        }
    }

    /// From the proof bytes to the pair bb gives to its pairing check.
    #[test]
    fn the_opening_pair_folds_to_bbs_final_pair() {
        for flavour in FLAVOURS {
            let env = test_env();
            let (proof, p0, p1) = opening(&env, RECURSIVE, flavour);
            let folded = fold_pairing_points(&env, &proof.pairing_point_object, &p0, &p1).unwrap();
            assert_ne!(folded, (p0, p1), "{flavour:?}");

            let reference = Fixture::load(RECURSIVE, flavour).reference;
            assert_eq!(
                folded.0.to_bytes(),
                reference.point("shplemini.P0"),
                "{flavour:?} P0"
            );
            assert_eq!(
                folded.1.to_bytes(),
                reference.point("shplemini.P1"),
                "{flavour:?} P1"
            );
        }
    }

    /// The tests below change the carried points through their limbs, so
    /// `object_of` has to give back the object it reads.
    #[test]
    fn object_of_inverts_the_limb_join() {
        for flavour in FLAVOURS {
            let env = test_env();
            let (proof, ..) = opening(&env, RECURSIVE, flavour);
            let (q0, q1) = pairing_points_to_g1(&env, &proof.pairing_point_object).unwrap();
            assert_eq!(
                object_of(&env, &q0, &q1),
                proof.pairing_point_object,
                "{flavour:?}"
            );
        }
    }

    /// Each change leaves two valid points on the curve, so the fold runs and
    /// the pairing check is what rejects the proof. The verifier's own pair
    /// is unchanged and passes alone.
    #[test]
    fn a_carried_pair_that_fails_its_own_check_is_rejected() {
        for flavour in FLAVOURS {
            let env = test_env();
            let (proof, p0, p1) = opening(&env, RECURSIVE, flavour);
            assert!(pairing_check(&env, p0.as_bn254(), p1.as_bn254()));
            let (q0, q1) = pairing_points_to_g1(&env, &proof.pairing_point_object).unwrap();
            let negated = |q: &G1Point| G1Point(-&q.0);

            for (name, object) in [
                ("P0' negated", object_of(&env, &negated(&q0), &q1)),
                ("P1' negated", object_of(&env, &q0, &negated(&q1))),
                ("P0' and P1' swapped", object_of(&env, &q1, &q0)),
            ] {
                assert_eq!(
                    fold_and_check_pairing(&env, &object, &p0, &p1),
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
        for flavour in FLAVOURS {
            for circuit in [RECURSIVE, "simple_circuit"] {
                let env = test_env();
                let (proof, p0, p1) = opening(&env, circuit, flavour);
                let shifted = |p: &G1Point| G1Point(p.0.clone() + G1Point::generator(&env).0);

                for (name, p0, p1) in [
                    ("P0 shifted", &shifted(&p0), &p1),
                    ("P1 shifted", &p0, &shifted(&p1)),
                ] {
                    assert_eq!(
                        fold_and_check_pairing(&env, &proof.pairing_point_object, p0, p1),
                        Err(VerifyError::ShpleminiFailed),
                        "{flavour:?} {circuit} {name}"
                    );
                }
            }
        }
    }

    #[test]
    fn errors_of_the_fold_are_returned() {
        for flavour in FLAVOURS {
            let env = test_env();
            let (proof, p0, p1) = opening(&env, RECURSIVE, flavour);
            let mut too_wide = proof.pairing_point_object.clone();
            too_wide[0] = Fr::from_array(&env, &{
                let mut limb = [0u8; 32];
                limb[14] = 1;
                limb
            });
            let mut off_curve = proof.pairing_point_object.clone();
            off_curve[2] = &off_curve[2] + &Fr::one(&env);
            let (q0, _) = pairing_points_to_g1(&env, &proof.pairing_point_object).unwrap();
            let one_at_infinity = object_of(&env, &q0, &G1Point::infinity(&env));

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
                    fold_and_check_pairing(&env, &object, &p0, &p1),
                    Err(expected),
                    "{flavour:?} {name}"
                );
            }
        }
    }
}
