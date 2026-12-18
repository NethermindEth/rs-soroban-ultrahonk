//! Shared test utilities for the UltraHonk workspace.
//!
//! Provides [`Fixture`] for loading circuit artifacts from `/circuits/<name>/fixtures/`,
//! [`Harness`] for checking a fixture through the verifier's public API,
//! [`test_env`], the BN254 moduli, bb's proof- and key-size constants, access to 32-byte words,
//! and bb's proof [`Layout`].
//!
//! This crate depends on `ultrahonk_soroban_verifier` for [`Flavour`], and
//! the verifier does not depend on this crate.
//!
//! The verifier's own `#[cfg(test)]` unit tests can use this crate too. They
//! compile into a second build of the verifier, whose `Flavour` and
//! `VerifyError` are separate types; convert this crate's [`Flavour`] and
//! [`VerifyError`] with `.into()` (the verifier's `flavour` and
//! `verifier` modules).

mod bb_values;
mod fixture;
mod harness;
mod layout;

use ruint::{aliases::U256, uint};
use soroban_sdk::{testutils::Ledger, Env};

pub use bb_values::{pinned_bb_version, BbValues};
pub use fixture::{circuits, Fixture, DEFAULT_CIRCUIT, RECURSIVE_CIRCUIT};
pub use harness::Harness;
pub use layout::{Layout, Region, Slot};
pub use ultrahonk_soroban_verifier::{Flavour, VerifyError};

/// Bytes in one word of a proof, a key or the public inputs.
pub const WORD: usize = 32;

/// Byte offset of `sumcheck_univariates[0][0]` in a non-ZK proof: eight
/// pairing-point limbs and eight commitments come first.
// bb v6.1.0: honk_contract.hpp, loadProof
pub const NON_ZK_FIRST_SUMCHECK_BYTE: usize = 24 * 32;

/// Bytes in bb's key: three header words, then 28 points of 64 bytes.
pub const VK_BYTES: usize = 1888;

/// Offset of the first point in bb's key, after the three header words.
pub const VK_FIRST_POINT: usize = 96;

/// BN254 base-field modulus `Q` of bb's Solidity verifier.
pub const BN254_FP_MODULUS: U256 =
    uint!(0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47_U256);

/// BN254 scalar-field modulus `r`.
pub const BN254_FR_MODULUS: U256 =
    uint!(0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001_U256);

/// Words in one sumcheck univariate, non-ZK.
// bb v6.1.0: honk_contract.hpp, BATCHED_RELATION_PARTIAL_LENGTH
pub const BATCHED_RELATION_PARTIAL_LENGTH: usize = 8;
/// Words in one sumcheck univariate, ZK.
// bb v6.1.0: honk_zk_contract.hpp, ZK_BATCHED_RELATION_PARTIAL_LENGTH
pub const ZK_BATCHED_RELATION_PARTIAL_LENGTH: usize = 9;
/// Sumcheck evaluations in a non-ZK proof.
// bb v6.1.0: honk_contract.hpp, NUMBER_OF_ENTITIES
pub const NUMBER_OF_ENTITIES: usize = 41;
/// Sumcheck evaluations in a ZK proof.
// bb v6.1.0: honk_zk_contract.hpp, NUMBER_OF_ENTITIES_ZK
pub const NUMBER_OF_ENTITIES_ZK: usize = 42;
/// Commitments in a verification key.
// bb v6.1.0: honk_contract.hpp, WIRE, SIGMA_1 to Q_POSEIDON2_INTERNAL
pub const NUMBER_OF_PRECOMPUTED_ENTITIES: usize = 28;
/// Limbs in the pairing-point object.
// bb v6.1.0: honk_contract.hpp, PAIRING_POINTS_SIZE
pub const PAIRING_POINTS_SIZE: usize = 8;
/// Libra polynomial evaluations in a ZK proof.
// bb v6.1.0: honk_zk_contract.hpp, LIBRA_EVALUATIONS
pub const LIBRA_EVALUATIONS: usize = 4;

/// An `Env` at protocol 30 with an unlimited budget.
pub fn test_env() -> Env {
    let env = Env::default();
    env.ledger().set_protocol_version(30);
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
