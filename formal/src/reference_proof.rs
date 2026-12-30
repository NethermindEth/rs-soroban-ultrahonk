/// Why a G1 point encoding was rejected at parse time.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum PointError {
    /// A coordinate was greater than or equal to the base-field modulus.
    CoordinateOutOfRange,
    /// Coordinates were in range but the point is not on the curve.
    NotOnCurve,
}

/// True when `v` is a canonical base-field element, i.e. strictly below `p`.
///
/// Big-endian lexicographic comparison is the same as numeric comparison for
/// fixed-width big-endian encodings, so this is a constant-shape byte compare.
#[inline]
pub fn fp_in_range(v: &Word) -> bool {
    *v < BN254_FP_MODULUS_BE
}

/// Unchecked. Crate-internal only: it performs no range or curve validation, so
/// exposing it would let a consumer build a point from untrusted bytes and reach
/// the host operations without the checks audit finding L-04 exists to add. Use
/// [`Self::try_from_xy`] for anything derived from caller-supplied data.
pub fn from_xy(x: &Word, y: &Word) -> Self {
    let mut bytes: [u8; 64] = [0u8; 64];
    bytes[..32].copy_from_slice(x);
    bytes[32..].copy_from_slice(y);
    Self::from_bytes(&bytes)
}

/// Validating constructor: rejects malformed encodings instead of deferring
/// the failure to a host trap.
///
/// The order of the two checks is load-bearing. `Bn254G1Affine::from_array`
/// performs no validation at all, and the host's `g1_is_on_curve` is *not*
/// a safe first check: it deserialises with `PointValidationMode::NoCheck`,
/// but `NoCheck` still parses each coordinate as an `Fp`, so a coordinate at
/// or above the base modulus makes that call itself error — which is a trap
/// in the guest, i.e. exactly the failure mode we are removing. The guest-side
/// range check must therefore come first.
pub fn try_from_xy(x: &Word, y: &Word) -> Result<Self, PointError> {
    // 1) Guest-side range check against the BN254 base modulus. Cannot trap.
    if !fp_in_range(x) || !fp_in_range(y) {
        return Err(PointError::CoordinateOutOfRange);
    }
    let mut bytes: [u8; 64] = [0u8; 64];
    bytes[..32].copy_from_slice(x);
    bytes[32..].copy_from_slice(y);
    let pt = Point(Bn254G1Affine::from_array(&bytes));
    // 2) Only now is the host curve check safe to call. It accepts infinity.
    if !env.crypto().bn254().g1_is_on_curve(pt.as_bn254()) {
        return Err(PointError::NotOnCurve);
    }
    Ok(pt)
}

/// Validating constructor for the 64-byte `x || y` verification-key layout.
pub fn try_from_bytes(bytes: &[u8; 64]) -> Result<Self, PointError> {
    let x: &Word = bytes[..32].try_into().expect("x");
    let y: &Word = bytes[32..].try_into().expect("y");
    Self::try_from_xy(x, y)
}

/// A G1 point with both coordinates below the base-field modulus, on the
/// curve or at infinity.
// bb v6.1.0: honk_contract.hpp, bytesToG1Point; honk_zk_contract.hpp, bytesToG1Point
fn g1(&mut self) -> Result<Point, VerifyError> {
    let x = self.word()?;
    let y = self.word()?;
    Point::try_from_xy(x, y).map_err(|_| VerifyError::InvalidPoint)
}
