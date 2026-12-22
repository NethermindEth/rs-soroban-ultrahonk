#![cfg_attr(not(test), no_std)]

//! Example of Merkle membership and single-use nullifiers on Soroban.
//! Deposits and withdrawals transfer no tokens. Deploy the verifier with the
//! ZK flavour. A non-ZK proof does not hide the deposit that it spends.

extern crate alloc;

/// Mixer contract, events and errors for deposits and withdrawals.
#[path = "src/mixer.rs"]
pub mod mixer;
