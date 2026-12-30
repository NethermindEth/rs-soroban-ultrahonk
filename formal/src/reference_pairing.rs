/// Whether the pairing-point object is the default one, eight zero limbs,
/// which a proof has when its circuit verifies no other proof.
// bb v6.1.0: honk_contract.hpp, arePairingPointsDefault; honk_zk_contract.hpp, arePairingPointsDefault
pub fn pairing_points_are_default(pairing_point_object: &[U256; PAIRING_POINTS_SIZE]) -> bool {
    pairing_point_object.iter().all(U256::is_zero)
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
    pairing_point_object: &[U256; PAIRING_POINTS_SIZE],
) -> Result<(Point, Point), VerifyError> {
    let bytes = pairing_point_object.each_ref().map(U256::to_bytes);
    let [p0, p1] = pairing_points(bytes.each_ref())?;
    Ok((p0, p1))
}

/// The challenge that multiplies the verifier's own pair in the fold: the
/// Keccak hash of the proof's two points and then the verifier's two, each as
/// `x || y`, reduced modulo the scalar-field modulus.
///
/// `p1` is the point that goes into the pairing check, which is the negated
/// KZG quotient commitment.
// bb v6.1.0: honk_contract.hpp, generateRecursionSeparator; honk_zk_contract.hpp, generateRecursionSeparator
pub fn recursion_separator(proof_p0: &Point, proof_p1: &Point, p0: &Point, p1: &Point) -> U256 {
    let mut elements = [0u8; 4 * GROUP_ELEMENT_SIZE];
    for (chunk, point) in elements
        .as_chunks_mut::<GROUP_ELEMENT_SIZE>()
        .0
        .iter_mut()
        .zip([proof_p0, proof_p1, p0, p1])
    {
        *chunk = point.to_bytes();
    }
    let digest = hash32(&Bytes::from_array(&elements));
    U256::from_array(&digest.to_array())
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
    pairing_point_object: &[U256; PAIRING_POINTS_SIZE],
    p0: &Point,
    p1: &Point,
) -> Result<(Point, Point), VerifyError> {
    if pairing_points_are_default(pairing_point_object) {
        return Ok((p0.clone(), p1.clone()));
    }
    let (proof_p0, proof_p1) = pairing_points_to_g1(pairing_point_object)?;
    let infinity = Point::infinity();
    if proof_p0 == infinity || proof_p1 == infinity {
        return Err(VerifyError::PointAtInfinity);
    }
    let separator = recursion_separator(&proof_p0, &proof_p1, p0, p1);

    let bn254 = env.crypto().bn254();
    let fold = |point: &Point, other: &Point| {
        Point(bn254.g1_add(&bn254.g1_mul(&point.0, &separator.0), &other.0))
    };
    Ok((fold(p0, &proof_p0), fold(p1, &proof_p1)))
}

/// Pairing product check e(P0, rhs_g2) * e(P1, lhs_g2) == 1
///
/// bb v6.1.0: honk_contract.hpp, pairing
fn pairing_check(p0: &Bn254G1Affine, p1: &Bn254G1Affine) -> bool {
    let mut g1s: Vec<Bn254G1Affine> = Vec::new();
    g1s.push_back(p0.clone());
    g1s.push_back(p1.clone());
    let mut g2s: Vec<Bn254G2Affine> = Vec::new();
    g2s.push_back(Bn254G2Affine::from_array(&RHS_G2_BYTES));
    g2s.push_back(Bn254G2Affine::from_array(&LHS_G2_BYTES));
    env.crypto().bn254().pairing_check(g1s, g2s)
}

/// Runs one pairing check that covers both `p0` and `p1`, the pair
/// `verify_shplemini` returns, and the pair a recursive proof carries.
// bb v6.1.0: honk_contract.hpp, verifyShplemini, arePairingPointsDefault to pairing; honk_zk_contract.hpp, verifyShplemini, arePairingPointsDefault to pairing
pub fn fold_and_check_pairing(
    pairing_point_object: &[U256; PAIRING_POINTS_SIZE],
    p0: &Point,
    p1: &Point,
) -> Result<(), VerifyError> {
    let (p0, p1) = fold_pairing_points(pairing_point_object, p0, p1)?;
    if pairing_check(p0.as_bn254(), p1.as_bn254()) {
        Ok(())
    } else {
        Err(VerifyError::ShpleminiFailed)
    }
}
