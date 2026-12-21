#![cfg_attr(not(test), no_std)]

//! Example of Merkle membership and single-use nullifiers on Soroban.
//! Deposits and withdrawals transfer no tokens. The example tests use
//! non-ZK proofs, which provide no witness confidentiality.

extern crate alloc;

/// Mixer contract, events and errors for deposits and withdrawals.
#[path = "src/mixer.rs"]
pub mod mixer;
