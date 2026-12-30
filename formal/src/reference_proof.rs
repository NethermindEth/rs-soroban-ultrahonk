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

/// A scalar below the scalar-field modulus. `U256::from_array` reduces a
/// larger value instead of rejecting it, so `v` and `v + r` would give
/// the same proof; the check here makes the encoding unique.
// bb v6.1.0: honk_contract.hpp, bytesToFr; honk_zk_contract.hpp, bytesToFr
fn fr(&mut self) -> Result<U256, VerifyError> {
    let word = self.word()?;
    if !fr_is_canonical(word) {
        return Err(VerifyError::NonCanonicalField);
    }
    Ok(U256::from_array(word))
}

/// True when `v` is a canonical scalar-field element, i.e. strictly below `r`.
#[inline]
pub fn fr_is_canonical(v: &Word) -> bool {
    *v < BN254_FR_MODULUS_BE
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

/// Parse a proof of the given flavour for a circuit with `log_n` sumcheck
/// rounds.
///
/// The elements are read in the order bb writes them. A ZK proof has the
/// Gemini masking commitment after the pairing-point object, the first Libra
/// commitment and the Libra sum before the sumcheck rounds, the masking
/// evaluation in front of the entity evaluations, the claimed Libra
/// evaluation and the other two Libra commitments after them, and the four
/// Libra polynomial evaluations before the Shplonk quotient.
///
/// # Errors
///
/// - [`VerifyError::ProofLength`] unless the proof is exactly
///   [`Flavour::proof_bytes`] long, or when `log_n` is outside
///   `1..=CONST_PROOF_SIZE_LOG_N`.
/// - [`VerifyError::LimbOutOfRange`] when a low limb of the pairing-point
///   object is 2^136 or more, or a high limb 2^120 or more.
/// - [`VerifyError::NonCanonicalField`] when a scalar is at or above the
///   scalar-field modulus.
/// - [`VerifyError::InvalidPoint`] when a coordinate is at or above the
///   base-field modulus or the point is not on the curve. This holds for
///   the two points of the pairing-point object as well, once their limbs
///   are put together.
/// - [`VerifyError::PointAtInfinity`] when exactly one pairing point is at
///   infinity. Eight zero limbs encode the default pair and are accepted.
// bb v6.1.0: honk_contract.hpp, loadProof, verifyShplemini; honk_zk_contract.hpp, loadProof, verifyShplemini
pub fn load_proof(
    flavour: Flavour,
    log_n: usize,
    proof_bytes: &Bytes,
) -> Result<Proof, VerifyError> {
    if !(1..=CONST_PROOF_SIZE_LOG_N).contains(&log_n)
        || proof_bytes.len() as usize != flavour.proof_bytes(log_n)
    {
        return Err(VerifyError::ProofLength);
    }
    // One host call copies the proof; everything after reads guest memory.
    let mut buf = [0u8; MAX_PROOF_BYTES];
    let data = &mut buf[..flavour.proof_bytes(log_n)];
    proof_bytes.copy_into_slice(data);
    let mut r = Reader {
        env,
        words: data.as_chunks::<FIELD_ELEMENT_SIZE>().0.iter(),
    };

    let infinity = Point::infinity();
    let mut zk = flavour.is_zk().then(|| ZkProof {
        gemini_masking_poly: infinity.clone(),
        gemini_masking_eval: U256::zero(),
        libra_commitments: array::from_fn(|_| infinity.clone()),
        libra_sum: U256::zero(),
        libra_evaluation: U256::zero(),
        libra_poly_evals: U256::zero_array::<LIBRA_EVALUATIONS>(),
    });

    let mut limbs = [&[0u8; FIELD_ELEMENT_SIZE]; PAIRING_POINTS_SIZE];
    for limb in &mut limbs {
        *limb = r.word()?;
    }
    let points = pairing_points(limbs)?;
    let infinity_count = points.iter().filter(|point| *point == &infinity).count();
    if infinity_count == 1 {
        return Err(VerifyError::PointAtInfinity);
    }
    let pairing_point_object = limbs.map(|limb| U256::from_array(limb));

    if let Some(zk) = &mut zk {
        zk.gemini_masking_poly = r.g1()?;
    }

    let w1 = r.g1()?;
    let w2 = r.g1()?;
    let w3 = r.g1()?;
    let lookup_read_counts = r.g1()?;
    let lookup_read_tags = r.g1()?;
    let w4 = r.g1()?;
    let lookup_inverses = r.g1()?;
    let z_perm = r.g1()?;

    if let Some(zk) = &mut zk {
        zk.libra_commitments[0] = r.g1()?;
        zk.libra_sum = r.fr()?;
    }

    let mut sumcheck_univariates: [_; CONST_PROOF_SIZE_LOG_N] =
        array::from_fn(|_| U256::zero_array());
    for round in sumcheck_univariates.iter_mut().take(log_n) {
        for coefficient in round
            .iter_mut()
            .take(flavour.batched_relation_partial_length())
        {
            *coefficient = r.fr()?;
        }
    }

    if let Some(zk) = &mut zk {
        zk.gemini_masking_eval = r.fr()?;
    }
    let mut sumcheck_evaluations = U256::zero_array::<NUMBER_OF_ENTITIES>();
    for evaluation in sumcheck_evaluations.iter_mut() {
        *evaluation = r.fr()?;
    }

    if let Some(zk) = &mut zk {
        zk.libra_evaluation = r.fr()?;
        zk.libra_commitments[1] = r.g1()?;
        zk.libra_commitments[2] = r.g1()?;
    }

    let mut gemini_fold_comms: [_; CONST_PROOF_SIZE_LOG_N - 1] =
        array::from_fn(|_| infinity.clone());
    for commitment in gemini_fold_comms.iter_mut().take(log_n - 1) {
        *commitment = r.g1()?;
    }
    let mut gemini_a_evaluations = U256::zero_array::<CONST_PROOF_SIZE_LOG_N>();
    for evaluation in gemini_a_evaluations.iter_mut().take(log_n) {
        *evaluation = r.fr()?;
    }

    if let Some(zk) = &mut zk {
        for evaluation in zk.libra_poly_evals.iter_mut() {
            *evaluation = r.fr()?;
        }
    }

    let shplonk_q = r.g1()?;
    let kzg_quotient = r.g1()?;
    debug_assert!(r.words.next().is_none());

    Ok(Proof {
        pairing_point_object,
        w1,
        w2,
        w3,
        w4,
        lookup_read_counts,
        lookup_read_tags,
        lookup_inverses,
        z_perm,
        sumcheck_univariates,
        sumcheck_evaluations,
        gemini_fold_comms,
        gemini_a_evaluations,
        shplonk_q,
        kzg_quotient,
        zk,
    })
}
