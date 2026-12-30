//! Reading a bb 6.1 proof from its bytes, with the point checks left to the caller.
//!
//! bb writes a proof as 32-byte big-endian words without padding, so its length follows from
//! the flavour and from `log_n` ([`proof_fields`]). A G1 point takes two words, `x` then `y`.
//! The first eight words are the limbs of the pairing-point object, which holds two more
//! points with each coordinate split in two.
//!
//! [`load_proof`] rejects a proof of any other length and checks every element as it reads
//! it, in bb's order: a pairing-point limb must fit its width, a scalar must be below `r` and
//! a point must pass [`checked_point`].

use crate::field::{be_words, Fr, Plain};
use crate::types::{
    BATCHED_RELATION_PARTIAL_LENGTH, CONST_PROOF_SIZE_LOG_N, FIELD_ELEMENT_SIZE, LIBRA_COMMITMENTS,
    LIBRA_EVALUATIONS, NUMBER_OF_ENTITIES, NUMBER_OF_ENTITIES_ZK, NUMBER_OF_WITNESS_ENTITIES,
    PAIRING_POINTS_SIZE, ZK_BATCHED_RELATION_PARTIAL_LENGTH,
};
use core::array::repeat;

/// A word of a proof: 32 big-endian bytes.
pub type Word = [u8; FIELD_ELEMENT_SIZE];

/// Gemini fold commitments of the largest circuit.
pub const FOLD_COMMS: usize = CONST_PROOF_SIZE_LOG_N - 1;
/// Bytes a low limb of the pairing-point object may use: 136 bits.
const LOW_LIMB_BYTES: usize = 17;
/// Bytes a high limb of the pairing-point object may use: 120 bits.
const HIGH_LIMB_BYTES: usize = 15;

/// The BN254 scalar-field modulus `r` as little-endian 64-bit words.
const R_WORDS: [u64; 4] = [
    0x43e1_f593_f000_0001,
    0x2833_e848_79b9_7091,
    0xb850_45b6_8181_585d,
    0x3064_4e72_e131_a029,
];

/// The BN254 base-field modulus `p` as little-endian 64-bit words.
const P_WORDS: [u64; 4] = [
    0x3c20_8c16_d87c_fd47,
    0x9781_6a91_6871_ca8d,
    0xb850_45b6_8181_585d,
    0x3064_4e72_e131_a029,
];

/// The caller's G1 points.
pub trait Curve {
    /// A point that [`Self::point`] accepted, or the point at infinity.
    type Point: Clone;

    /// The point `(x, y)`, or `None` when it is not on the curve. `(0, 0)` is the point at
    /// infinity, which is accepted. Both coordinates must be below `p`: a host may trap on others,
    /// so [`checked_point`] tests that first.
    fn point(&self, x: &Word, y: &Word) -> Option<Self::Point>;

    /// Whether `point` is the point at infinity.
    fn is_infinity(&self, point: &Self::Point) -> bool;
}

/// Why [`load_proof`] rejected a proof.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum ProofError {
    /// The proof is not [`proof_fields`] words long, or `log_n` is outside
    /// `1..=CONST_PROOF_SIZE_LOG_N`.
    ProofLength,
    /// A low limb of the pairing-point object is 2^136 or more, or a high limb 2^120 or more.
    LimbOutOfRange,
    /// A scalar is at or above `r`.
    NonCanonicalField,
    /// [`checked_point`] rejected a point, a pairing point included.
    InvalidPoint,
    /// Exactly one of the two pairing points is at infinity.
    PointAtInfinity,
}

/// The fields a ZK proof carries in addition to those of a non-ZK proof.
///
/// BB: the extra members of `Honk.ZKProof`.
#[derive(Clone, Debug)]
pub struct ZkProof<P> {
    /// Commitment to the Gemini masking polynomial, sent right after the pairing-point object.
    pub gemini_masking_poly: P,
    /// Evaluation of the Gemini masking polynomial. bb stores it at index 0 of
    /// `sumcheckEvaluations`, ahead of the 41 entity evaluations.
    pub gemini_masking_eval: Fr,
    pub libra_commitments: [P; LIBRA_COMMITMENTS],
    /// Held as decoded, like the sumcheck round values it starts.
    pub libra_sum: Plain,
    pub libra_evaluation: Fr,
    pub libra_poly_evals: [Fr; LIBRA_EVALUATIONS],
}

/// A parsed UltraHonk proof of either flavour, with points of type `P`.
///
/// The fields every proof has are at the top level, and those only a ZK proof has are in
/// [`Self::zk`]. The arrays are sized for the largest circuit. A proof fills the first `log_n`
/// rounds and the first `log_n - 1` fold commitments, and a non-ZK proof leaves the ninth
/// coefficient of each round univariate unused. Unused entries are zero or at infinity.
///
/// BB: `Honk.Proof` and `Honk.ZKProof`; the order on the wire is that of
/// `TranscriptLib.loadProof` and `ZKTranscriptLib.loadProof`.
#[derive(Clone, Debug)]
pub struct Proof<P> {
    pub pairing_point_object: [Fr; PAIRING_POINTS_SIZE],
    pub w1: P,
    pub w2: P,
    pub w3: P,
    pub w4: P,
    pub lookup_read_counts: P,
    pub lookup_read_tags: P,
    pub lookup_inverses: P,
    pub z_perm: P,
    /// Sumcheck round values, held as decoded: sumcheck uses them only linearly.
    pub sumcheck_univariates: [[Plain; ZK_BATCHED_RELATION_PARTIAL_LENGTH]; CONST_PROOF_SIZE_LOG_N],
    /// Evaluations indexed by [`crate::types::Wire`].
    pub sumcheck_evaluations: [Fr; NUMBER_OF_ENTITIES],
    pub gemini_fold_comms: [P; FOLD_COMMS],
    pub gemini_a_evaluations: [Fr; CONST_PROOF_SIZE_LOG_N],
    pub shplonk_q: P,
    pub kzg_quotient: P,
    /// The ZK-only part: `Some` for a ZK proof, `None` otherwise.
    pub zk: Option<ZkProof<P>>,
}

impl<P: Clone> ZkProof<P> {
    /// Every scalar zero and every point `point`.
    fn empty(point: &P) -> Self {
        ZkProof {
            gemini_masking_poly: point.clone(),
            gemini_masking_eval: Fr::ZERO,
            libra_commitments: repeat(point.clone()),
            libra_sum: Plain::ZERO,
            libra_evaluation: Fr::ZERO,
            libra_poly_evals: Fr::zero_array::<LIBRA_EVALUATIONS>(),
        }
    }
}

impl<P: Clone> Proof<P> {
    /// Every scalar zero, every point `infinity` and no ZK part: what [`load_proof`] starts
    /// from.
    pub fn empty(infinity: &P) -> Self {
        Proof {
            pairing_point_object: Fr::zero_array::<PAIRING_POINTS_SIZE>(),
            w1: infinity.clone(),
            w2: infinity.clone(),
            w3: infinity.clone(),
            w4: infinity.clone(),
            lookup_read_counts: infinity.clone(),
            lookup_read_tags: infinity.clone(),
            lookup_inverses: infinity.clone(),
            z_perm: infinity.clone(),
            sumcheck_univariates: repeat(repeat(Plain::ZERO)),
            sumcheck_evaluations: Fr::zero_array::<NUMBER_OF_ENTITIES>(),
            gemini_fold_comms: repeat(infinity.clone()),
            gemini_a_evaluations: Fr::zero_array::<CONST_PROOF_SIZE_LOG_N>(),
            shplonk_q: infinity.clone(),
            kzg_quotient: infinity.clone(),
            zk: None,
        }
    }
}

/// Coefficients in one sumcheck round univariate.
pub const fn batched_relation_partial_length(zk: bool) -> usize {
    if zk {
        ZK_BATCHED_RELATION_PARTIAL_LENGTH
    } else {
        BATCHED_RELATION_PARTIAL_LENGTH
    }
}

/// Length of a proof in 32-byte words, for a circuit with `log_n` sumcheck rounds.
///
/// BB: `calculateProofSize` in `honk_contract.hpp` and `honk_zk_contract.hpp`.
pub const fn proof_fields(zk: bool, log_n: usize) -> usize {
    let fold_comms = log_n.saturating_sub(1);
    let entities = if zk {
        NUMBER_OF_ENTITIES_ZK
    } else {
        NUMBER_OF_ENTITIES
    };
    let common = PAIRING_POINTS_SIZE
        + NUMBER_OF_WITNESS_ENTITIES * 2
        + log_n * batched_relation_partial_length(zk)
        + entities
        + fold_comms * 2
        + log_n
        // shplonk_q and kzg_quotient
        + 2 * 2;
    if zk {
        // The Gemini masking commitment, the Libra commitments and evaluations, the Libra sum
        // and the claimed Libra evaluation.
        common + 2 + LIBRA_COMMITMENTS * 2 + LIBRA_EVALUATIONS + 2
    } else {
        common
    }
}

/// Whether `v` is below `modulus`, given as little-endian 64-bit words: the most significant
/// word that differs decides.
#[inline(always)]
fn is_below(v: &Word, modulus: [u64; 4]) -> bool {
    let w = be_words(v);
    if w[3] != modulus[3] {
        return w[3] < modulus[3];
    }
    if w[2] != modulus[2] {
        return w[2] < modulus[2];
    }
    if w[1] != modulus[1] {
        return w[1] < modulus[1];
    }
    w[0] < modulus[0]
}

/// Whether `v` is below `r`.
// bb v6.1.0: honk_contract.hpp, bytesToFr; honk_zk_contract.hpp, bytesToFr
#[inline(always)]
pub fn fr_is_canonical(v: &Word) -> bool {
    is_below(v, R_WORDS)
}

/// The point `(x, y)`, or `None` when a coordinate is `p` or more or the point is not on the
/// curve. The coordinates come first, as [`Curve::point`] requires.
// bb v6.1.0: honk_contract.hpp, bytesToG1Point; honk_zk_contract.hpp, bytesToG1Point
#[inline(always)]
pub fn checked_point<C: Curve>(curve: &C, x: &Word, y: &Word) -> Option<C::Point> {
    if !is_below(x, P_WORDS) || !is_below(y, P_WORDS) {
        return None;
    }
    curve.point(x, y)
}

/// Puts a coordinate of a pairing point together from its two limbs: `lo + hi * 2^136`. Both
/// limbs must fit their widths, which leaves the low limb its last 17 bytes and the high limb
/// its last 15.
// bb v6.1.0: honk_contract.hpp, convertPairingPointsToG1; honk_zk_contract.hpp, convertPairingPointsToG1
pub fn combine_limbs(lo: &Word, hi: &Word) -> Word {
    let mut out = [0u8; FIELD_ELEMENT_SIZE];
    out[..HIGH_LIMB_BYTES].copy_from_slice(&hi[FIELD_ELEMENT_SIZE - HIGH_LIMB_BYTES..]);
    out[HIGH_LIMB_BYTES..].copy_from_slice(&lo[FIELD_ELEMENT_SIZE - LOW_LIMB_BYTES..]);
    out
}

/// The pairing point whose coordinates have the limbs `x_lo`, `x_hi`, `y_lo` and `y_hi`.
fn pairing_point<C: Curve>(
    curve: &C,
    x_lo: &Word,
    x_hi: &Word,
    y_lo: &Word,
    y_hi: &Word,
) -> Result<C::Point, ProofError> {
    let x = combine_limbs(x_lo, x_hi);
    let y = combine_limbs(y_lo, y_hi);
    match checked_point(curve, &x, &y) {
        Some(point) => Ok(point),
        None => Err(ProofError::InvalidPoint),
    }
}

/// Whether the bytes of `limb` above its last `width` are zero.
fn limb_fits(limb: &Word, width: usize) -> bool {
    let mut j = 0;
    while j < FIELD_ELEMENT_SIZE - width {
        if limb[j] != 0 {
            return false;
        }
        j += 1;
    }
    true
}

/// The two points of a pairing-point object, `P0` then `P1`, from its eight limbs.
///
/// The width of every limb is checked before either point is put together, as bb does, so a
/// limb that is too wide is always a limb error. A limb within its width is below `r`.
/// A point at infinity is accepted here.
///
/// # Errors
///
/// - [`ProofError::LimbOutOfRange`] when a low limb is wider than 136 bits or a high limb is
///   wider than 120.
/// - [`ProofError::InvalidPoint`] when [`checked_point`] rejects a point.
// bb v6.1.0: honk_contract.hpp, loadProof, convertPairingPointsToG1; honk_zk_contract.hpp, loadProof, convertPairingPointsToG1
pub fn pairing_points<C: Curve>(
    curve: &C,
    limbs: &[Word; PAIRING_POINTS_SIZE],
) -> Result<[C::Point; 2], ProofError> {
    let mut i = 0;
    while i < PAIRING_POINTS_SIZE {
        let width = if i % 2 == 0 {
            LOW_LIMB_BYTES
        } else {
            HIGH_LIMB_BYTES
        };
        if !limb_fits(&limbs[i], width) {
            return Err(ProofError::LimbOutOfRange);
        }
        i += 1;
    }
    let p0 = pairing_point(curve, &limbs[0], &limbs[1], &limbs[2], &limbs[3])?;
    let p1 = pairing_point(curve, &limbs[4], &limbs[5], &limbs[6], &limbs[7])?;
    Ok([p0, p1])
}

/// The scalars of the eight limbs of a pairing-point object.
fn limb_values(limbs: &[Word; PAIRING_POINTS_SIZE]) -> [Fr; PAIRING_POINTS_SIZE] {
    let mut values = Fr::zero_array::<PAIRING_POINTS_SIZE>();
    let mut i = 0;
    while i < PAIRING_POINTS_SIZE {
        values[i] = Fr::from_array(&limbs[i]);
        i += 1;
    }
    values
}

/// How many of `points` are at infinity.
fn infinities<C: Curve>(curve: &C, points: &[C::Point; 2]) -> usize {
    usize::from(curve.is_infinity(&points[0])) + usize::from(curve.is_infinity(&points[1]))
}

/// Libra polynomial evaluations in a proof of the flavour `zk`.
fn libra_evaluations(zk: bool) -> usize {
    if zk {
        LIBRA_EVALUATIONS
    } else {
        0
    }
}

/// `Some(part)` for a ZK proof, `None` otherwise.
fn zk_part<P>(zk: bool, part: ZkProof<P>) -> Option<ZkProof<P>> {
    if zk {
        Some(part)
    } else {
        None
    }
}

/// Where the next word of the proof starts. Each method takes the proof's bytes, reads the
/// next words and checks them as the kind of element the caller asks for.
pub(crate) struct Reader {
    pub(crate) pos: usize,
}

impl Reader {
    /// The next word. Panics past the end of `data`; the length check in [`load_proof`]
    /// prevents that.
    #[inline(always)]
    pub(crate) fn word<'a>(&mut self, data: &'a [u8]) -> &'a Word {
        let start = self.pos;
        self.pos = start + FIELD_ELEMENT_SIZE;
        <&Word>::try_from(&data[start..self.pos]).unwrap()
    }

    /// A scalar below `r`.
    #[inline(always)]
    fn fr(&mut self, data: &[u8]) -> Result<Fr, ProofError> {
        let word = self.word(data);
        if !fr_is_canonical(word) {
            return Err(ProofError::NonCanonicalField);
        }
        Ok(Fr::from_array(word))
    }

    /// A scalar below `r`, held as decoded.
    #[inline(always)]
    fn plain(&mut self, data: &[u8]) -> Result<Plain, ProofError> {
        let word = self.word(data);
        if !fr_is_canonical(word) {
            return Err(ProofError::NonCanonicalField);
        }
        Ok(Plain::from_array(word))
    }

    /// A point that [`checked_point`] accepts.
    // bb v6.1.0: honk_contract.hpp, bytesToG1Point; honk_zk_contract.hpp, bytesToG1Point
    #[inline(always)]
    fn g1<C: Curve>(&mut self, data: &[u8], curve: &C) -> Result<C::Point, ProofError> {
        let x = self.word(data);
        let y = self.word(data);
        match checked_point(curve, x, y) {
            Some(point) => Ok(point),
            None => Err(ProofError::InvalidPoint),
        }
    }

    /// When `zk`, a point that [`checked_point`] accepts into `slot`; otherwise nothing is read.
    fn g1_into<C: Curve>(
        &mut self,
        data: &[u8],
        curve: &C,
        zk: bool,
        slot: &mut C::Point,
    ) -> Result<(), ProofError> {
        if zk {
            *slot = self.g1(data, curve)?;
        }
        Ok(())
    }

    /// When `zk`, a scalar below `r` into `slot`; otherwise nothing is read.
    fn fr_into(&mut self, data: &[u8], zk: bool, slot: &mut Fr) -> Result<(), ProofError> {
        if zk {
            *slot = self.fr(data)?;
        }
        Ok(())
    }

    /// When `zk`, a scalar below `r`, held as decoded, into `slot`; otherwise nothing is read.
    fn plain_into(&mut self, data: &[u8], zk: bool, slot: &mut Plain) -> Result<(), ProofError> {
        if zk {
            *slot = self.plain(data)?;
        }
        Ok(())
    }

    /// The eight limbs of the pairing-point object.
    fn limbs(&mut self, data: &[u8]) -> [Word; PAIRING_POINTS_SIZE] {
        let mut limbs = [[0u8; FIELD_ELEMENT_SIZE]; PAIRING_POINTS_SIZE];
        let mut i = 0;
        while i < PAIRING_POINTS_SIZE {
            limbs[i] = *self.word(data);
            i += 1;
        }
        limbs
    }

    /// `count` scalars below `r`, into the first entries of `out`.
    #[allow(clippy::question_mark, reason = "Aeneas translates no `?` in a loop")]
    fn frs<const N: usize>(
        &mut self,
        data: &[u8],
        out: &mut [Fr; N],
        count: usize,
    ) -> Result<(), ProofError> {
        let mut i = 0;
        while i < count {
            match self.fr(data) {
                Ok(value) => out[i] = value,
                Err(e) => return Err(e),
            }
            i += 1;
        }
        Ok(())
    }

    /// `count` points that [`checked_point`] accepts, into the first entries of `out`.
    #[allow(clippy::question_mark, reason = "Aeneas translates no `?` in a loop")]
    pub(crate) fn points<C: Curve, const N: usize>(
        &mut self,
        data: &[u8],
        curve: &C,
        out: &mut [C::Point; N],
        count: usize,
    ) -> Result<(), ProofError> {
        let mut i = 0;
        while i < count {
            // Slot first, so no point is live across the bounds check; Aeneas needs that.
            let slot = &mut out[i];
            match self.g1(data, curve) {
                Ok(point) => *slot = point,
                Err(e) => return Err(e),
            }
            i += 1;
        }
        Ok(())
    }

    /// The first `count` coefficients of the first `log_n` sumcheck round univariates.
    #[allow(clippy::question_mark, reason = "Aeneas translates no `?` in a loop")]
    fn rounds(
        &mut self,
        data: &[u8],
        out: &mut [[Plain; ZK_BATCHED_RELATION_PARTIAL_LENGTH]; CONST_PROOF_SIZE_LOG_N],
        log_n: usize,
        count: usize,
    ) -> Result<(), ProofError> {
        let mut round = 0;
        while round < log_n {
            match self.round(data, &mut out[round], count) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            round += 1;
        }
        Ok(())
    }

    /// The first `count` coefficients of a sumcheck round univariate, into `round`.
    #[allow(clippy::question_mark, reason = "Aeneas translates no `?` in a loop")]
    fn round(
        &mut self,
        data: &[u8],
        round: &mut [Plain; ZK_BATCHED_RELATION_PARTIAL_LENGTH],
        count: usize,
    ) -> Result<(), ProofError> {
        let mut j = 0;
        while j < count {
            match self.plain(data) {
                Ok(value) => round[j] = value,
                Err(e) => return Err(e),
            }
            j += 1;
        }
        Ok(())
    }
}

/// Parses a proof for a circuit with `log_n` sumcheck rounds; `zk` is the flavour.
///
/// The elements are read in the order bb writes them. A ZK proof has the Gemini masking
/// commitment after the pairing-point object, the first Libra commitment and the Libra sum
/// before the sumcheck rounds, the masking evaluation in front of the entity evaluations, the
/// claimed Libra evaluation and the other two Libra commitments after them, and the four
/// Libra polynomial evaluations before the Shplonk quotient.
///
/// The elements go into `out`, and `out.zk` becomes `Some` exactly for a ZK proof. Entries a
/// proof does not hold keep their value, so `out` must start as [`Proof::empty`] for them to
/// be zero or at infinity. After an error `out` holds the elements read before it.
///
/// # Errors
///
/// The error of the first check that fails, in this order:
///
/// - [`ProofError::ProofLength`] unless `log_n` is in `1..=CONST_PROOF_SIZE_LOG_N` and `data`
///   is [`proof_fields`] words long.
/// - [`ProofError::LimbOutOfRange`] or [`ProofError::InvalidPoint`] from [`pairing_points`].
/// - [`ProofError::PointAtInfinity`] when exactly one pairing point is at infinity. Eight
///   zero limbs encode the default pair and are accepted.
/// - [`ProofError::NonCanonicalField`] or [`ProofError::InvalidPoint`] for the first element
///   after the pairing-point object that fails its check.
// bb v6.1.0: honk_contract.hpp, loadProof, verifyShplemini; honk_zk_contract.hpp, loadProof, verifyShplemini
pub fn load_proof<C: Curve>(
    curve: &C,
    zk: bool,
    log_n: usize,
    data: &[u8],
    out: &mut Proof<C::Point>,
) -> Result<(), ProofError> {
    if log_n == 0
        || log_n > CONST_PROOF_SIZE_LOG_N
        || data.len() != proof_fields(zk, log_n) * FIELD_ELEMENT_SIZE
    {
        return Err(ProofError::ProofLength);
    }
    let mut r = Reader { pos: 0 };
    // Any point fills `extra`: a ZK proof overwrites every field, and a non-ZK proof drops it.
    let mut extra = ZkProof::empty(&out.kzg_quotient);
    out.pairing_point_object = r.pairing_object(curve, data)?;
    r.witnesses(curve, zk, data, out, &mut extra)?;
    r.sumcheck(curve, zk, log_n, data, out, &mut extra)?;
    r.opening(curve, zk, log_n, data, out, &mut extra)?;
    out.zk = zk_part(zk, extra);
    Ok(())
}

impl Reader {
    /// The pairing-point object: its limbs, the checks of its two points, and its scalars.
    fn pairing_object<C: Curve>(
        &mut self,
        curve: &C,
        data: &[u8],
    ) -> Result<[Fr; PAIRING_POINTS_SIZE], ProofError> {
        let limbs = self.limbs(data);
        let points = pairing_points(curve, &limbs)?;
        if infinities(curve, &points) == 1 {
            return Err(ProofError::PointAtInfinity);
        }
        Ok(limb_values(&limbs))
    }

    /// From the Gemini masking commitment to the Libra sum: the eight witness commitments,
    /// with the ZK elements around them into `extra`.
    fn witnesses<C: Curve>(
        &mut self,
        curve: &C,
        zk: bool,
        data: &[u8],
        out: &mut Proof<C::Point>,
        extra: &mut ZkProof<C::Point>,
    ) -> Result<(), ProofError> {
        self.g1_into(data, curve, zk, &mut extra.gemini_masking_poly)?;
        out.w1 = self.g1(data, curve)?;
        out.w2 = self.g1(data, curve)?;
        out.w3 = self.g1(data, curve)?;
        out.lookup_read_counts = self.g1(data, curve)?;
        out.lookup_read_tags = self.g1(data, curve)?;
        out.w4 = self.g1(data, curve)?;
        out.lookup_inverses = self.g1(data, curve)?;
        out.z_perm = self.g1(data, curve)?;
        self.g1_into(data, curve, zk, &mut extra.libra_commitments[0])?;
        self.plain_into(data, zk, &mut extra.libra_sum)
    }

    /// From the sumcheck rounds to the last two Libra commitments.
    fn sumcheck<C: Curve>(
        &mut self,
        curve: &C,
        zk: bool,
        log_n: usize,
        data: &[u8],
        out: &mut Proof<C::Point>,
        extra: &mut ZkProof<C::Point>,
    ) -> Result<(), ProofError> {
        let coefficients = batched_relation_partial_length(zk);
        self.rounds(data, &mut out.sumcheck_univariates, log_n, coefficients)?;
        self.fr_into(data, zk, &mut extra.gemini_masking_eval)?;
        self.frs(data, &mut out.sumcheck_evaluations, NUMBER_OF_ENTITIES)?;
        self.fr_into(data, zk, &mut extra.libra_evaluation)?;
        self.g1_into(data, curve, zk, &mut extra.libra_commitments[1])?;
        self.g1_into(data, curve, zk, &mut extra.libra_commitments[2])
    }

    /// From the Gemini fold commitments to the KZG quotient.
    fn opening<C: Curve>(
        &mut self,
        curve: &C,
        zk: bool,
        log_n: usize,
        data: &[u8],
        out: &mut Proof<C::Point>,
        extra: &mut ZkProof<C::Point>,
    ) -> Result<(), ProofError> {
        self.points(data, curve, &mut out.gemini_fold_comms, log_n - 1)?;
        self.frs(data, &mut out.gemini_a_evaluations, log_n)?;
        self.frs(data, &mut extra.libra_poly_evals, libra_evaluations(zk))?;
        out.shplonk_q = self.g1(data, curve)?;
        out.kzg_quotient = self.g1(data, curve)?;
        Ok(())
    }
}
