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

/// Upper bound on `log_circuit_size`. Arrays indexed by sumcheck round have
/// this length; a proof fills the first `log_circuit_size` entries.
pub const CONST_PROOF_SIZE_LOG_N: usize = 25;

/// Limbs of the pairing-point object: two G1 points, each coordinate split
/// into a low limb of 136 bits and a high limb of 120 bits.
pub const PAIRING_POINTS_SIZE: usize = 8;

pub const FIELD_ELEMENT_SIZE: usize = 32;

pub const GROUP_ELEMENT_SIZE: usize = 64;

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
