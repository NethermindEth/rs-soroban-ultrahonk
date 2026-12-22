#![cfg_attr(not(test), no_std)]

//! Example of Merkle membership and single-use nullifiers on Soroban.
//! Deposits and withdrawals transfer no tokens. Deploy the verifier with the
//! ZK flavour, because a non-ZK proof does not hide the witness.

extern crate alloc;

/// Mixer contract, events and errors for deposits and withdrawals.
#[path = "src/mixer.rs"]
pub mod mixer;
