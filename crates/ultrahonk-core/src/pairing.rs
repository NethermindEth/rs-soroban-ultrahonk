//! The fold of a proof's pairing points into the final pairing check.
//!
//! A circuit that verifies another proof does not run that proof's pairing check, which is too
//! expensive inside a circuit. It hands the two points the check would take to its own
//! verifier, as the pairing-point object at the front of the proof. The verifier owes that
//! check. It pays it together with its own: both pairs go into one pairing check, with the
//! verifier's pair multiplied by a challenge first, so that the two checks cannot cancel each
//! other out.
//!
//! A circuit that verifies no proof has an object of eight zero limbs, and there is nothing to
//! fold.

use crate::field::Fr;
use crate::host::Host;
use crate::proof::{pairing_points, ProofError, Word};
use crate::types::{GROUP_ELEMENT_SIZE, PAIRING_POINTS_SIZE};

/// Whether the pairing-point object is the default one, eight zero limbs, which a proof has
/// when its circuit verifies no other proof.
// bb v6.1.0: honk_contract.hpp, arePairingPointsDefault; honk_zk_contract.hpp, arePairingPointsDefault
pub fn pairing_points_are_default(pairing_point_object: &[Fr; PAIRING_POINTS_SIZE]) -> bool {
    let mut i = 0;
    while i < PAIRING_POINTS_SIZE {
        if !pairing_point_object[i].is_zero() {
            return false;
        }
        i += 1;
    }
    true
}

/// The canonical big-endian words of the eight limbs.
fn limb_words(pairing_point_object: &[Fr; PAIRING_POINTS_SIZE]) -> [Word; PAIRING_POINTS_SIZE] {
    let mut words = [[0u8; 32]; PAIRING_POINTS_SIZE];
    let mut i = 0;
    while i < PAIRING_POINTS_SIZE {
        words[i] = pairing_point_object[i].to_bytes();
        i += 1;
    }
    words
}

/// The challenge that multiplies the verifier's own pair in the fold: the Keccak hash of the
/// proof's two points and then the verifier's two, each as `x || y`, reduced modulo `r`.
///
/// `p1` is the point that goes into the pairing check, which is the negated KZG quotient
/// commitment.
// bb v6.1.0: honk_contract.hpp, generateRecursionSeparator; honk_zk_contract.hpp, generateRecursionSeparator
pub fn recursion_separator<H: Host>(
    host: &mut H,
    proof_p0: &H::Point,
    proof_p1: &H::Point,
    p0: &H::Point,
    p1: &H::Point,
) -> Fr {
    const G: usize = GROUP_ELEMENT_SIZE;
    let mut elements = [0u8; 4 * G];
    elements[..G].copy_from_slice(&host.point_bytes(proof_p0));
    elements[G..2 * G].copy_from_slice(&host.point_bytes(proof_p1));
    elements[2 * G..3 * G].copy_from_slice(&host.point_bytes(p0));
    elements[3 * G..].copy_from_slice(&host.point_bytes(p1));
    Fr::from_array(&host.keccak(&elements))
}

/// Folds the pairing points a proof carries into `p0` and `p1`, the pair its own opening check
/// ends with, and returns the pair for the pairing check.
///
/// The object must not be the default one ([`pairing_points_are_default`]), which has nothing
/// to fold. With the proof's points `P0'` and `P1'` and the separator `s` of
/// [`recursion_separator`], the result is `s * p0 + P0'` and `s * p1 + P1'`.
///
/// # Errors
///
/// What [`pairing_points`] gives for the object's limbs, and [`ProofError::PointAtInfinity`]
/// when one of the proof's two points is the point at infinity.
// bb v6.1.0: honk_contract.hpp, verifyShplemini; honk_zk_contract.hpp, verifyShplemini
pub fn fold_pairing_points<H: Host>(
    host: &mut H,
    pairing_point_object: &[Fr; PAIRING_POINTS_SIZE],
    p0: &H::Point,
    p1: &H::Point,
) -> Result<(H::Point, H::Point), ProofError> {
    let proof_points = pairing_points(host, &limb_words(pairing_point_object))?;
    let proof_p0 = &proof_points[0];
    let proof_p1 = &proof_points[1];
    if host.is_infinity(proof_p0) || host.is_infinity(proof_p1) {
        return Err(ProofError::PointAtInfinity);
    }
    let separator = recursion_separator(host, proof_p0, proof_p1, p0, p1);
    // The separator is canonical, so it goes to the host as it is.
    let separator = host.scalar(&separator.to_plain());
    let product0 = host.g1_mul(p0, &separator);
    let folded0 = host.g1_add(&product0, proof_p0);
    let product1 = host.g1_mul(p1, &separator);
    let folded1 = host.g1_add(&product1, proof_p1);
    Ok((folded0, folded1))
}

/// Runs one pairing check that covers both `p0` and `p1`, the pair the opening check ends
/// with, and the pair a recursive proof carries. `Ok(false)` when the check fails. The default
/// object has nothing to fold: the check takes `p0` and `p1` as they are.
///
/// `p0` and `p1` must be on the curve, as the results of the host's MSM and of a negation are.
///
/// # Errors
///
/// What [`fold_pairing_points`] gives.
// bb v6.1.0: honk_contract.hpp, verifyShplemini, arePairingPointsDefault to pairing; honk_zk_contract.hpp, verifyShplemini, arePairingPointsDefault to pairing
pub fn fold_and_check_pairing<H: Host>(
    host: &mut H,
    pairing_point_object: &[Fr; PAIRING_POINTS_SIZE],
    p0: &H::Point,
    p1: &H::Point,
) -> Result<bool, ProofError> {
    if pairing_points_are_default(pairing_point_object) {
        return Ok(host.pairing_check(p0, p1));
    }
    let (p0, p1) = fold_pairing_points(host, pairing_point_object, p0, p1)?;
    Ok(host.pairing_check(&p0, &p1))
}
