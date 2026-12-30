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
pub const BATCHED_RELATION_PARTIAL_LENGTH: usize = 8;
pub const ZK_BATCHED_RELATION_PARTIAL_LENGTH: usize = 9;
pub const NUMBER_OF_ENTITIES: usize = 41;
pub const NUMBER_OF_ENTITIES_ZK: usize = 42;
pub const NUMBER_OF_WITNESS_ENTITIES: usize = 8;
pub const PAIRING_POINTS_SIZE: usize = 8;
pub const LIBRA_COMMITMENTS: usize = 3;
pub const LIBRA_EVALUATIONS: usize = 4;
pub const FIELD_ELEMENT_SIZE: usize = 32;
pub const GROUP_ELEMENT_SIZE: usize = 64;
/// Bytes a low limb of the pairing-point object may use.
pub const LOW_LIMB_BYTES: usize = 17;
/// Bytes a high limb of the pairing-point object may use.
pub const HIGH_LIMB_BYTES: usize = 15;
pub const FOLD_COMMS: usize = CONST_PROOF_SIZE_LOG_N - 1;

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

/// develop `flavour.rs`, `batched_relation_partial_length`.
pub fn batched_relation_partial_length(zk: bool) -> usize {
    if zk {
        ZK_BATCHED_RELATION_PARTIAL_LENGTH
    } else {
        BATCHED_RELATION_PARTIAL_LENGTH
    }
}

/// develop `flavour.rs`, `number_of_entities`.
pub fn number_of_entities(zk: bool) -> usize {
    if zk {
        NUMBER_OF_ENTITIES_ZK
    } else {
        NUMBER_OF_ENTITIES
    }
}

/// develop `flavour.rs`, `proof_fields`.
pub fn proof_fields(zk: bool, log_n: usize) -> usize {
    let fold_comms = log_n.saturating_sub(1);
    let common = PAIRING_POINTS_SIZE
        + NUMBER_OF_WITNESS_ENTITIES * 2
        + log_n * batched_relation_partial_length(zk)
        + number_of_entities(zk)
        + fold_comms * 2
        + log_n
        + 2 * 2;
    if zk {
        common + 2 + LIBRA_COMMITMENTS * 2 + LIBRA_EVALUATIONS + 2
    } else {
        common
    }
}

/// develop `types.rs`, `ZkProof`.
pub struct ZkProof {
    pub gemini_masking_poly: Point,
    pub gemini_masking_eval: U256,
    pub libra_commitments: [Point; LIBRA_COMMITMENTS],
    pub libra_sum: U256,
    pub libra_evaluation: U256,
    pub libra_poly_evals: [U256; LIBRA_EVALUATIONS],
}

/// develop `types.rs`, `Proof`.
pub struct Proof {
    pub pairing_point_object: [U256; PAIRING_POINTS_SIZE],
    pub w1: Point,
    pub w2: Point,
    pub w3: Point,
    pub w4: Point,
    pub lookup_read_counts: Point,
    pub lookup_read_tags: Point,
    pub lookup_inverses: Point,
    pub z_perm: Point,
    pub sumcheck_univariates: [[U256; ZK_BATCHED_RELATION_PARTIAL_LENGTH]; CONST_PROOF_SIZE_LOG_N],
    pub sumcheck_evaluations: [U256; NUMBER_OF_ENTITIES],
    pub gemini_fold_comms: [Point; FOLD_COMMS],
    pub gemini_a_evaluations: [U256; CONST_PROOF_SIZE_LOG_N],
    pub shplonk_q: Point,
    pub kzg_quotient: Point,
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
