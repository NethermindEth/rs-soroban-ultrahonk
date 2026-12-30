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

pub const GROUP_ELEMENT_SIZE: usize = 64;

/// A 32-byte big-endian word, as bb writes field elements, coordinates and header integers.
pub type Word = [u8; FIELD_ELEMENT_SIZE];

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
