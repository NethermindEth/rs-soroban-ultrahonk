//! Reference transcript: develop's (f5b60dd, 0.2.0-beta.1) `transcript.rs`, the parts of
//! `types.rs`, `flavour.rs` and `hash.rs` that it uses, and `Reader` of `proof.rs`.
//!
//! develop's `Fr` is the SDK's `Bn254Fr`: `from_array` reduces 32 big-endian bytes modulo r and
//! `to_bytes` gives the canonical 32 big-endian bytes. Here an `Fr` is its canonical value
//! (`U256`), `decode` is `from_array` and `encode` is `to_bytes`. develop's `G1Point` keeps the
//! 64 bytes `x || y` it was parsed from and `to_bytes` returns them; here a point is those 64
//! bytes. `Flavour` is a `bool`, `true` for `Flavour::Zk`.
//!
//! Every hash goes through [`Keccak::hash`], which `HostLog` logs with its input. develop's `for`
//! loops over iterators are `while` loops over indices with the same order, for the translation
//! to Lean, and so are its slice copies. A loop over two or three fields is written out. Each other change is marked `// differs:`.

use crate::reference::reduce;
use crypto_bigint::U256;

pub const CONST_PROOF_SIZE_LOG_N: usize = 25;

/// Coefficients in one sumcheck round univariate of a non-ZK proof.
pub const BATCHED_RELATION_PARTIAL_LENGTH: usize = 8;

/// Coefficients in one sumcheck round univariate of a ZK proof.
pub const ZK_BATCHED_RELATION_PARTIAL_LENGTH: usize = 9;

pub const NUMBER_OF_ENTITIES: usize = 41;

pub const NUMBER_OF_ENTITIES_ZK: usize = NUMBER_OF_ENTITIES + NUM_MASKING_POLYNOMIALS;

/// Commitments to witness polynomials at the start of every proof.
pub const NUMBER_OF_WITNESS_ENTITIES: usize = 8;

pub const PAIRING_POINTS_SIZE: usize = 8;

/// Commitments to the Libra polynomials in a ZK proof.
pub const LIBRA_COMMITMENTS: usize = 3;

/// Evaluations of the Libra polynomials in a ZK proof.
pub const LIBRA_EVALUATIONS: usize = 4;

pub const FIELD_ELEMENT_SIZE: usize = 32;

pub const GROUP_ELEMENT_SIZE: usize = 64;

/// Bytes a low limb of the pairing-point object may use.
pub const LOW_LIMB_BYTES: usize = 17;

/// Bytes a high limb of the pairing-point object may use.
pub const HIGH_LIMB_BYTES: usize = 15;

pub type Point = [u8; GROUP_ELEMENT_SIZE];

/// develop `Fr::to_bytes`: the 32 big-endian bytes of `x`.
pub fn encode(x: &U256) -> [u8; 32] {
    let words = x.to_words();
    let mut out = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        let word = words[3 - i / 8];
        out[i] = (word >> (56 - 8 * (i % 8))) as u8;
        i += 1;
    }
    out
}

/// The number that 32 big-endian bytes hold.
pub fn be_number(word: &[u8; 32]) -> U256 {
    let mut n = U256::ZERO;
    let mut i = 0;
    while i < 32 {
        n = n
            .wrapping_mul(&U256::from_u32(256))
            .wrapping_add(&U256::from_u32(word[i] as u32));
        i += 1;
    }
    n
}

/// develop `Fr::from_array`: 32 big-endian bytes reduced modulo r.
pub fn decode(word: &[u8; 32]) -> U256 {
    reduce(&be_number(word))
}

/// Coefficients in one sumcheck round univariate.
pub const fn batched_relation_partial_length(self) -> usize {
    match self {
        Flavour::NonZk => BATCHED_RELATION_PARTIAL_LENGTH,
        Flavour::Zk => ZK_BATCHED_RELATION_PARTIAL_LENGTH,
    }
}

/// Sumcheck evaluations in the proof.
pub const fn number_of_entities(self) -> usize {
    match self {
        Flavour::NonZk => NUMBER_OF_ENTITIES,
        Flavour::Zk => NUMBER_OF_ENTITIES_ZK,
    }
}

/// Length of a proof in 32-byte words, for a circuit with `log_n` sumcheck
/// rounds. A G1 point takes two words.
///
/// BB: `calculateProofSize` in `honk_contract.hpp` and
/// `honk_zk_contract.hpp`.
pub const fn proof_fields(self, log_n: usize) -> usize {
    let fold_comms = log_n.saturating_sub(1);
    let common = PAIRING_POINTS_SIZE
            + NUMBER_OF_WITNESS_ENTITIES * 2
            + log_n * self.batched_relation_partial_length()
            + self.number_of_entities()
            + fold_comms * 2
            + log_n
            // shplonk_q and kzg_quotient
            + 2 * 2;
    match self {
        Flavour::NonZk => common,
        // The Gemini masking commitment, the Libra commitments and
        // evaluations, the Libra sum and the claimed Libra evaluation.
        Flavour::Zk => common + 2 + LIBRA_COMMITMENTS * 2 + LIBRA_EVALUATIONS + 2,
    }
}

/// The fields a ZK proof carries in addition to those of a non-ZK proof.
///
/// BB: the extra members of `Honk.ZKProof`.
#[derive(Clone, Debug)]
pub struct ZkProof {
    /// Commitment to the Gemini masking polynomial, sent right after the
    /// pairing-point object.
    pub gemini_masking_poly: Point,
    /// Evaluation of the Gemini masking polynomial. bb stores it at index 0
    /// of `sumcheckEvaluations`, ahead of the 41 entity evaluations.
    pub gemini_masking_eval: U256,
    pub libra_commitments: [Point; LIBRA_COMMITMENTS],
    pub libra_sum: U256,
    pub libra_evaluation: U256,
    pub libra_poly_evals: [U256; LIBRA_EVALUATIONS],
}

/// A parsed UltraHonk proof of either flavour.
///
/// The fields every proof has are at the top level, and those only a ZK proof
/// has are in [`Self::zk`]. bb writes a proof without padding, so its length
/// depends on the flavour and on `log_circuit_size`
/// (see [`crate::Flavour::proof_bytes`]). The arrays here are sized for the
/// largest circuit. A proof fills the first `log_circuit_size` rounds and the
/// first `log_circuit_size - 1` fold commitments, and a non-ZK proof leaves
/// the ninth coefficient of each round univariate unused.
///
/// BB: `Honk.Proof` and `Honk.ZKProof`; the order on the wire is that of
/// `TranscriptLib.loadProof` and `ZKTranscriptLib.loadProof`.
#[derive(Clone, Debug)]
pub struct Proof {
    pub pairing_point_object: [U256; PAIRING_POINTS_SIZE],
    // Wire commitments
    pub w1: Point,
    pub w2: Point,
    pub w3: Point,
    pub w4: Point,
    // Lookup and permutation helpers
    pub lookup_read_counts: Point,
    pub lookup_read_tags: Point,
    pub lookup_inverses: Point,
    pub z_perm: Point,
    // Sumcheck
    pub sumcheck_univariates: [[U256; ZK_BATCHED_RELATION_PARTIAL_LENGTH]; CONST_PROOF_SIZE_LOG_N],
    /// Evaluations indexed by [`Wire`].
    pub sumcheck_evaluations: [U256; NUMBER_OF_ENTITIES],
    // Gemini
    pub gemini_fold_comms: [Point; CONST_PROOF_SIZE_LOG_N - 1],
    pub gemini_a_evaluations: [U256; CONST_PROOF_SIZE_LOG_N],
    // Shplonk and KZG
    pub shplonk_q: Point,
    pub kzg_quotient: Point,
    /// The ZK-only part: `Some` for a ZK proof, `None` otherwise.
    pub zk: Option<ZkProof>,
}

/// develop `proof.rs`, `Reader`: where the next word starts.
// differs: a position in bytes that each call gets, for develop's iterator over the words.
pub struct Reader {
    pub pos: usize,
}

impl Reader {
    /// develop `Reader::word`.
    // differs: past the end this panics, and develop returns `ProofLength`. The exact length
    // check before the first read makes both unreachable.
    pub fn word(&mut self, bytes: &[u8]) -> [u8; 32] {
        let mut out = [0u8; 32];
        let mut i = 0;
        while i < 32 {
            out[i] = bytes[self.pos + i];
            i += 1;
        }
        self.pos += FIELD_ELEMENT_SIZE;
        out
    }
}
