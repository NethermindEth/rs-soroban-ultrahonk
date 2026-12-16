//! Shared test utilities for the UltraHonk workspace.
//!
//! Provides [`Fixture`] for loading circuit artifacts from `/circuits/<name>/fixtures/`,
//! [`Harness`] for checking a fixture through the verifier's public API,
//! [`test_env`], the BN254 moduli, and access to 32-byte words.
//!
//! [`proof`] and [`vk`] give bb's layout of a proof and of a key: the [`Slot`] of every word,
//! and the offsets of their elements.
//!
//! This crate depends on `ultrahonk_soroban_verifier` for [`Flavour`] and the
//! verifier's constants, and the verifier does not depend on this crate.
//!
//! The verifier's own `#[cfg(test)]` unit tests can use this crate too. They
//! compile into a second build of the verifier, whose `Flavour` and
//! `VerifyError` are separate types; convert this crate's [`Flavour`] and
//! [`VerifyError`] with `.into()` (the verifier's `flavour` and
//! `verifier` modules).

mod bb_values;
mod fixture;
mod harness;
pub mod proof;
pub mod vk;

use ruint::{aliases::U256, uint};
use soroban_sdk::{testutils::Ledger, Env};

pub use bb_values::BbValues;
pub use fixture::{circuits, Fixture, DEFAULT_CIRCUIT, RECURSIVE_CIRCUIT};
pub use harness::Harness;
pub use ultrahonk_soroban_verifier::{Flavour, VerifyError};

/// Bytes in one word of a proof, a key or the public inputs.
pub const WORD: usize = 32;

/// Byte offset of `sumcheck_univariates[0][0]` in a non-ZK proof: eight
/// pairing-point limbs and eight commitments come first.
// bb v6.1.0: honk_contract.hpp, loadProof
pub const NON_ZK_FIRST_SUMCHECK_BYTE: usize = 24 * 32;

/// What one 32-byte word of a proof or key holds.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Slot {
    /// A header word of a key: log size, public-input count or public-input offset. Key only.
    Header,
    /// A limb of the pairing-point object that must be below 2^136. Proof only.
    LowLimb,
    /// A limb of the pairing-point object that must be below 2^120. Proof only.
    HighLimb,
    /// A scalar-field value. Proof only.
    Scalar,
    PointX,
    PointY,
}

/// BN254 base-field modulus `Q` of bb's Solidity verifier.
pub const BN254_FP_MODULUS: U256 =
    uint!(0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47_U256);

/// BN254 scalar-field modulus `r`.
pub const BN254_FR_MODULUS: U256 =
    uint!(0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001_U256);

/// An `Env` at protocol 28 with an unlimited budget.
pub fn test_env() -> Env {
    let env = Env::default();
    env.ledger().set_protocol_version(28);
    env.cost_estimate().budget().reset_unlimited();
    env
}

/// Word `index` of `bytes`, read big-endian.
pub fn word_at(bytes: &[u8], index: usize) -> U256 {
    U256::from_be_slice(&bytes[index * WORD..(index + 1) * WORD])
}

/// A copy of `bytes` with word `index` set to `word`.
pub fn with_word(bytes: &[u8], index: usize, word: U256) -> Vec<u8> {
    let mut out = bytes.to_vec();
    out[index * WORD..(index + 1) * WORD].copy_from_slice(&word.to_be_bytes::<WORD>());
    out
}

/// A copy of `bytes` with `new` written from byte `at`.
pub fn with_bytes(bytes: &[u8], at: usize, new: &[u8]) -> Vec<u8> {
    let mut out = bytes.to_vec();
    out[at..at + new.len()].copy_from_slice(new);
    out
}
