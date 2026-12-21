#![cfg_attr(not(test), no_std)]

//! UltraHonk proof verification for Soroban contracts, for the Keccak proofs
//! of Barretenberg **6.1.0** on BN254, with or without zero knowledge.
//!
//! [`UltraHonkVerifier::verify`] accepts a bb 6.1 Keccak proof of either
//! flavour that bb's Solidity verifier accepts.
//!
//! # Usage
//!
//! Pass the contract's environment, the proof flavour and the binary
//! verification key to [`UltraHonkVerifier::new`], then call
//! [`UltraHonkVerifier::verify`]:
//!
//! ```
//! use soroban_sdk::{Bytes, Env};
//! use ultrahonk_soroban_verifier::{Flavour, UltraHonkVerifier};
//!
//! fn verify(
//!     env: &Env,
//!     vk: &Bytes,
//!     proof: &Bytes,
//!     public_inputs: &Bytes,
//! ) -> Result<(), &'static str> {
//!     let verifier = UltraHonkVerifier::new(env, Flavour::Zk, vk)
//!         .map_err(|_| "invalid verification key")?;
//!     verifier.verify(proof, public_inputs)
//!         .map_err(|_| "invalid proof")
//! }
//! ```
//!
//! All `Bytes` arguments must belong to the same `Env`. Verification keys are
//! 1,888 bytes. A proof's length depends on its flavour and on the circuit
//! size; `verify` rejects any other length with [`VerifyError::ProofLength`].
//! Public inputs are concatenated canonical, big-endian 32-byte field elements
//! in circuit order.
//!
//! [`VkLoadError`] and [`VerifyError`] are `#[contracterror]` enums, so a
//! contract can return them directly. Their codes are fixed: 9101 to 9103 and
//! 9201 to 9211. Keep the contract's own codes clear of these.
//!
//! # Security properties
//!
//! Only [`Flavour::Zk`] proofs hide the witness. Verification does not
//! authenticate the transaction submitter or prevent replay. Proof bytes are
//! not unique identifiers. Applications must choose a trusted verification
//! key and implement their own authorization and replay protection.
//!
//! # `no_std`
//!
//! The crate is `no_std`, never allocates and has no Cargo features, so it
//! needs no global allocator and no `alloc` feature on the Soroban SDK.

mod ec;
mod field;
mod flavour;
mod hash;
mod pairing;
mod proof;
mod public_inputs;
mod relations;
mod shplemini;
mod sumcheck;
mod transcript;
mod types;
mod verifier;
mod vk;

#[cfg(test)]
mod test_support;

pub use flavour::Flavour;
pub use verifier::{UltraHonkVerifier, VerifyError, VkLoadError};
