//! Reference fold: develop's (f5b60dd, 0.2.0-beta.1) `pairing.rs` with every host call sent to
//! a [`HostLog`] and every field operation done by crypto-bigint.
//!
//! An `Fr` is its canonical value (`U256`) and a point the 64 bytes `x || y` that develop's
//! `G1Point` holds, as in `reference_transcript`. develop's host calls map to the log as
//! follows: `hash32` to [`HostLog::keccak_vec`], `bn254.g1_mul` to [`HostLog::mul_u256`],
//! `bn254.g1_add` to [`HostLog::add_points`] and `bn254.pairing_check` to
//! [`HostLog::pairing_points`]. `G1Point::try_from_xy` is `reference_proof::try_from_xy`, whose
//! curve check is the log's [`CurveCheck`]. Each other change is marked `// differs:`.

use crate::host_log::HostLog;
use crate::reference_error::VerifyError;
use crate::reference_proof::{is_infinity, pairing_points};
use crate::reference_sumcheck::is_zero;
use crate::reference_transcript::{decode, encode, Point, PAIRING_POINTS_SIZE};
use crypto_bigint::U256;

/// develop `pairing_points_are_default`.
pub fn pairing_points_are_default(pairing_point_object: &[U256; PAIRING_POINTS_SIZE]) -> bool {
    // differs: a `while` loop for `iter().all(Fr::is_zero)`; Aeneas translates no closure.
    let mut i = 0;
    while i < PAIRING_POINTS_SIZE {
        if !is_zero(&pairing_point_object[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// develop `pairing_points_to_g1`, the map `Fr::to_bytes` over the limbs.
pub fn limb_bytes(pairing_point_object: &[U256; PAIRING_POINTS_SIZE]) -> [[u8; 32]; 8] {
    // differs: a `while` loop for `each_ref().map(Fr::to_bytes)`; Aeneas translates no closure.
    let mut bytes = [[0u8; 32]; PAIRING_POINTS_SIZE];
    let mut i = 0;
    while i < PAIRING_POINTS_SIZE {
        bytes[i] = encode(&pairing_point_object[i]);
        i += 1;
    }
    bytes
}

/// develop `pairing_points_to_g1`.
pub fn pairing_points_to_g1(
    host: &HostLog,
    pairing_point_object: &[U256; PAIRING_POINTS_SIZE],
) -> Result<(Point, Point), VerifyError> {
    let bytes = limb_bytes(pairing_point_object);
    let points = pairing_points(host, &bytes)?;
    Ok((points[0], points[1]))
}

/// develop `recursion_separator`.
pub fn recursion_separator(
    host: &mut HostLog,
    proof_p0: &Point,
    proof_p1: &Point,
    p0: &Point,
    p1: &Point,
) -> U256 {
    // differs: the 256 bytes built with `extend_from_slice` for develop's `as_chunks_mut` and
    // `zip` loop and `Bytes::from_array`; Aeneas translates neither. `to_bytes` of a point is
    // its 64 bytes.
    let mut elements = Vec::new();
    elements.extend_from_slice(proof_p0);
    elements.extend_from_slice(proof_p1);
    elements.extend_from_slice(p0);
    elements.extend_from_slice(p1);
    let digest = host.keccak_vec(elements);
    decode(&digest)
}

/// develop `fold_pairing_points`.
pub fn fold_pairing_points(
    host: &mut HostLog,
    pairing_point_object: &[U256; PAIRING_POINTS_SIZE],
    p0: &Point,
    p1: &Point,
) -> Result<(Point, Point), VerifyError> {
    if pairing_points_are_default(pairing_point_object) {
        return Ok((*p0, *p1));
    }
    let (proof_p0, proof_p1) = pairing_points_to_g1(host, pairing_point_object)?;
    // differs: `is_infinity` tests the bytes for zero; develop compares with
    // `G1Point::infinity`, whose bytes are zero.
    if is_infinity(&proof_p0) || is_infinity(&proof_p1) {
        return Err(VerifyError::PointAtInfinity);
    }
    let separator = recursion_separator(host, &proof_p0, &proof_p1, p0, p1);

    // differs: the closure `fold` written out for each pair, in develop's call order.
    let product0 = host.mul_u256(p0, &separator);
    let folded0 = host.add_points(&product0, &proof_p0);
    let product1 = host.mul_u256(p1, &separator);
    let folded1 = host.add_points(&product1, &proof_p1);
    Ok((folded0, folded1))
}

/// develop `pairing_check`.
// differs: the log takes the two G1 points only. The G2 points are constants of the host side:
// `RHS_G2_BYTES` and `LHS_G2_BYTES` in the verifier's `ec.rs`, which develop passes here.
pub fn pairing_check(host: &mut HostLog, p0: &Point, p1: &Point) -> bool {
    host.pairing_points(p0, p1)
}

/// develop `fold_and_check_pairing`.
pub fn fold_and_check_pairing(
    host: &mut HostLog,
    pairing_point_object: &[U256; PAIRING_POINTS_SIZE],
    p0: &Point,
    p1: &Point,
) -> Result<(), VerifyError> {
    let (p0, p1) = fold_pairing_points(host, pairing_point_object, p0, p1)?;
    if pairing_check(host, &p0, &p1) {
        Ok(())
    } else {
        Err(VerifyError::ShpleminiFailed)
    }
}
