//! Reference parser: develop's (f5b60dd, 0.2.0-beta.1) `load_proof` and `pairing_points` in
//! `proof.rs`, and the point constructors of `types.rs` that they use. It keeps the order of the
//! checks and their errors.
//!
//! Values and points are those of `reference_transcript`: an `Fr` is its canonical value
//! (`U256`) and a point the 64 bytes `x || y` that develop's `G1Point` holds. [`Reader`] is
//! develop's, with the bytes passed to each call. The host's curve check is [`CurveCheck`].
//!
//! develop's `for` loops over iterators are `while` loops over indices with the same order, and
//! each loop is a function, because Aeneas translates no return from a nested loop. In those
//! loops a `match` stands for `?`. Each other change is marked `// differs:`.

use crate::reference::less;
use crate::reference_error::VerifyError;
use crate::reference_shplemini::P;
use crate::reference_transcript::{
    be_number, decode, Point, Reader, FIELD_ELEMENT_SIZE, GROUP_ELEMENT_SIZE, HIGH_LIMB_BYTES,
    LOW_LIMB_BYTES, PAIRING_POINTS_SIZE,
};
use crypto_bigint::U256;

/// The host's `bn254_g1_is_on_curve`, for coordinates below p.
// differs: a trait, so that a claim supplies the answers. The check is not a logged call: it is
// a pure function of the point.
pub trait CurveCheck {
    /// Whether the point `x || y` is on the curve or at infinity.
    fn is_on_curve(&self, point: &Point) -> bool;
}

/// develop `PointError`.
#[derive(Clone, Copy)]
pub enum PointError {
    CoordinateOutOfRange,
    NotOnCurve,
}

/// develop `fp_in_range`.
// differs: compares numbers; develop compares the big-endian bytes, which is the same order.
pub fn fp_in_range(v: &[u8; 32]) -> bool {
    let modulus = P;
    less(&be_number(v), &modulus)
}

/// develop `G1Point::from_xy`: the bytes `x || y`, unchecked.
pub fn from_xy(x: &[u8; 32], y: &[u8; 32]) -> Point {
    let mut bytes = [0u8; GROUP_ELEMENT_SIZE];
    bytes[..FIELD_ELEMENT_SIZE].copy_from_slice(x);
    bytes[FIELD_ELEMENT_SIZE..].copy_from_slice(y);
    bytes
}

/// develop `G1Point::try_from_xy`.
pub fn try_from_xy<H: CurveCheck>(
    host: &H,
    x: &[u8; 32],
    y: &[u8; 32],
) -> Result<Point, PointError> {
    if !fp_in_range(x) || !fp_in_range(y) {
        return Err(PointError::CoordinateOutOfRange);
    }
    let pt = from_xy(x, y);
    if !host.is_on_curve(&pt) {
        return Err(PointError::NotOnCurve);
    }
    Ok(pt)
}

/// develop `Reader::g1`.
pub fn g1<H: CurveCheck>(r: &mut Reader, b: &[u8], host: &H) -> Result<Point, VerifyError> {
    let x = r.word(b);
    let y = r.word(b);
    // differs: a `match` for develop's `map_err`.
    match try_from_xy(host, &x, &y) {
        Ok(point) => Ok(point),
        Err(_) => Err(VerifyError::InvalidPoint),
    }
}

/// develop `combine_limbs`: `lo + hi * 2^136`, from the last 17 bytes of `lo` and the last 15
/// of `hi`.
pub fn combine_limbs(lo: &[u8; 32], hi: &[u8; 32]) -> [u8; 32] {
    let mut out = [0u8; FIELD_ELEMENT_SIZE];
    out[..HIGH_LIMB_BYTES].copy_from_slice(&hi[FIELD_ELEMENT_SIZE - HIGH_LIMB_BYTES..]);
    out[HIGH_LIMB_BYTES..].copy_from_slice(&lo[FIELD_ELEMENT_SIZE - LOW_LIMB_BYTES..]);
    out
}

/// develop `pairing_points`, the closure `point`: the point of four limbs.
// differs: a function; Aeneas translates no closure.
pub fn point<H: CurveCheck>(
    host: &H,
    limbs: &[[u8; 32]; 8],
    first: usize,
) -> Result<Point, VerifyError> {
    let x = combine_limbs(&limbs[first], &limbs[first + 1]);
    let y = combine_limbs(&limbs[first + 2], &limbs[first + 3]);
    // differs: a `match` for develop's `map_err`.
    match try_from_xy(host, &x, &y) {
        Ok(point) => Ok(point),
        Err(_) => Err(VerifyError::InvalidPoint),
    }
}

/// develop `limb[..end].iter().any(|&b| b != 0)`.
pub fn any_nonzero(limb: &[u8; 32], end: usize) -> bool {
    let mut j = 0;
    while j < end {
        if limb[j] != 0 {
            return true;
        }
        j += 1;
    }
    false
}

/// develop `pairing_points`.
pub fn pairing_points<H: CurveCheck>(
    host: &H,
    limbs: &[[u8; 32]; 8],
) -> Result<[Point; 2], VerifyError> {
    let mut i = 0;
    while i < PAIRING_POINTS_SIZE {
        let width = if i % 2 == 0 {
            LOW_LIMB_BYTES
        } else {
            HIGH_LIMB_BYTES
        };
        if any_nonzero(&limbs[i], FIELD_ELEMENT_SIZE - width) {
            return Err(VerifyError::LimbOutOfRange);
        }
        i += 1;
    }
    let p0 = point(host, limbs, 0)?;
    let p1 = point(host, limbs, 4)?;
    Ok([p0, p1])
}

/// develop's test `*point == &infinity`: the point's bytes are zero.
// differs: develop compares host objects; the point at infinity has zero bytes.
pub fn is_infinity(p: &Point) -> bool {
    let mut i = 0;
    while i < GROUP_ELEMENT_SIZE {
        if p[i] != 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// develop `load_proof`, the loop that reads the limbs.
pub fn read_limbs(r: &mut Reader, b: &[u8]) -> [[u8; 32]; PAIRING_POINTS_SIZE] {
    let mut limbs = [[0u8; FIELD_ELEMENT_SIZE]; PAIRING_POINTS_SIZE];
    let mut i = 0;
    while i < PAIRING_POINTS_SIZE {
        limbs[i] = r.word(b);
        i += 1;
    }
    limbs
}

/// develop `load_proof`, `points.iter().filter(|point| *point == &infinity).count()`.
pub fn count_infinity(points: &[Point; 2]) -> usize {
    let mut count = 0;
    let mut k = 0;
    while k < 2 {
        if is_infinity(&points[k]) {
            count += 1;
        }
        k += 1;
    }
    count
}

/// develop `load_proof`, `Fr::from_array` mapped over the limbs.
pub fn decode_limbs(limbs: &[[u8; 32]; PAIRING_POINTS_SIZE]) -> [U256; PAIRING_POINTS_SIZE] {
    let mut values = [U256::ZERO; PAIRING_POINTS_SIZE];
    let mut i = 0;
    while i < PAIRING_POINTS_SIZE {
        values[i] = decode(&limbs[i]);
        i += 1;
    }
    values
}

/// develop `load_proof`, the loop that reads `count` fold commitments into `out`.
#[allow(clippy::question_mark, reason = "Aeneas translates no `?` in a loop")]
pub fn read_points<H: CurveCheck, const N: usize>(
    r: &mut Reader,
    b: &[u8],
    host: &H,
    out: &mut [Point; N],
    count: usize,
) -> Result<(), VerifyError> {
    let mut i = 0;
    while i < count {
        match g1(r, b, host) {
            Ok(point) => out[i] = point,
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(())
}

// differs: `load_proof` reads in four stages, this function and the next three. As one function,
// each `?` nests the rest one level deeper in Charon's output.
/// develop `load_proof`, the pairing-point object: its limbs, the checks of its two points,
/// and its scalars.
pub fn read_pairing_object<H: CurveCheck>(
    r: &mut Reader,
    b: &[u8],
    host: &H,
) -> Result<[U256; PAIRING_POINTS_SIZE], VerifyError> {
    let limbs = read_limbs(r, b);
    let points = pairing_points(host, &limbs)?;
    let infinity_count = count_infinity(&points);
    if infinity_count == 1 {
        return Err(VerifyError::PointAtInfinity);
    }
    Ok(decode_limbs(&limbs))
}
