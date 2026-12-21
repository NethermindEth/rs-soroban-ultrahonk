#![cfg_attr(not(test), no_std)]

//! Verify UltraHonk proofs in Soroban contracts. This crate supports the
//! Keccak transcript of Barretenberg **6.1.0** on BN254.
//!
//! The repository uses Noir 1.0.0. Choose [`Flavour::NonZk`] for
//! `UltraKeccakFlavor` or [`Flavour::Zk`] for `UltraKeccakZKFlavor`. Both
//! use the same verification key for a given circuit.
//!
//! Both flavours support recursive proofs. When a circuit verifies another
//! proof, [`UltraHonkVerifier::verify`] folds the pairing points carried by
//! the outer proof into the final pairing check.
//!
//! OpenZeppelin audited the 0.1 code at `661db07`. That audit did not cover
//! the Barretenberg 6.1 port, ZK verification or the recursive fold.
//!
//! # Usage
//!
//! Pass the contract's environment, the proof flavour and the binary
//! verification key to [`UltraHonkVerifier::new`], then call
//! [`UltraHonkVerifier::verify`].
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
//! size. `verify` rejects any other length with [`VerifyError::ProofLength`].
//! Public inputs are concatenated canonical, big-endian 32-byte field elements
//! in circuit order. The pairing points are already in the proof. Do not
//! append them to the public inputs.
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
