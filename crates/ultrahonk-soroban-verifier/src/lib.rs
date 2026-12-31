#![cfg_attr(not(test), no_std)]

//! Verify Barretenberg **6.1.0** UltraHonk proofs in Soroban contracts, on
//! BN254 with the Keccak transcript.
//!
//! Choose [`Flavour::NonZk`] for proofs from bb's `evm-no-zk` target or
//! [`Flavour::Zk`] for its `evm` target. Both use the same verification key
//! for a given circuit, and both support recursive proofs.
//!
//! The OpenZeppelin audit covers version 0.1 only. See the
//! [audit record](https://github.com/NethermindEth/rs-soroban-ultrahonk/blob/main/audits/README.md).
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
//! To check the key only once, call [`UltraHonkVerifier::new`] in the contract's
//! constructor and store the verifier. To verify a proof, read it from the
//! contract's own storage. It is not checked again, so never take one from a caller.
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
//! 9201 to 9212. Keep the contract's own codes clear of these.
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
//! The crate is `no_std` and never allocates, so it needs no global allocator
//! and no `alloc` feature on the Soroban SDK.
//!
//! # Cargo features
//!
//! `experimental-recursive-batch` adds `UltraHonkVerifier::verify_batch_separate_pairs`.
//! Call it explicitly to give each carried pair its own weight in batches
//! of two or more proofs. [`UltraHonkVerifier::verify_batch`] always folds
//! carried pairs. The experimental method awaits independent review.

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
pub use verifier::{BatchItem, UltraHonkVerifier, VerifyError, VkLoadError};
