#![cfg_attr(not(test), no_std)]

//! UltraHonk proof verification for Soroban contracts, for the Keccak proofs
//! of Barretenberg **6.1.0** on BN254, with or without zero knowledge.
//!
//! The move from Barretenberg 0.87.0 is not finished. The crate reads bb 6.1
//! keys and proofs, checks the public inputs and derives the challenges of a
//! proof. The stages after that are still the 0.87 code and are
//! switched off until each is ported. Until then
//! [`UltraHonkVerifier::verify`] accepts nothing. It rejects a proof or
//! public inputs it cannot read with the error that says why, and
//! everything else with `NotImplemented`.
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
//! Public inputs are concatenated
//! canonical, big-endian 32-byte field elements in circuit order.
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

#[allow(dead_code)] // called by verify, which is not ported yet
mod ec;
mod field;
mod flavour;
mod hash;
#[allow(dead_code)] // called by verify, which is not ported yet
mod pairing;
mod proof;
mod public_inputs;
mod relations;
#[allow(dead_code)] // called by verify, which is not ported yet
mod shplemini;
#[allow(dead_code)] // called by verify, which is not ported yet
mod sumcheck;
mod transcript;
mod types;
mod verifier;
mod vk;

#[cfg(test)]
mod test_support;

pub use flavour::Flavour;
pub use verifier::{UltraHonkVerifier, VerifyError, VkLoadError};
