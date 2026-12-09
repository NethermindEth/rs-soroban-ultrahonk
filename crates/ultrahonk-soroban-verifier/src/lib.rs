#![cfg_attr(not(feature = "std"), no_std)]

//! UltraHonk proof verification for Soroban contracts, for the Keccak proofs
//! of Barretenberg **6.1.0** on BN254, with or without zero knowledge.
//!
//! The move from Barretenberg 0.87.0 is not finished. The shared types
//! describe bb 6.1 proofs, but the stages that check them are still the 0.87
//! code and are switched off until each is ported. Until then
//! [`UltraHonkVerifier::new`] and [`UltraHonkVerifier::verify`] return
//! `NotImplemented`, so the crate verifies nothing.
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
//! size; see [`Flavour::proof_bytes`]. Public inputs are concatenated
//! canonical, big-endian 32-byte field elements in circuit order.
//!
//! # Security properties
//!
//! Only [`Flavour::Zk`] proofs hide the witness. Verification does not
//! authenticate the transaction submitter or prevent replay. Proof bytes are
//! not unique identifiers. Applications must choose a trusted verification
//! key and implement their own authorization and replay protection.
//!
//! # Features
//!
//! Default features are empty; the core is `no_std` and never allocates, so
//! it needs no global allocator and no `alloc` feature on the Soroban SDK.
//! `std` enables standard-library debug formatting helpers. `trace` emits
//! diagnostic output only when `std` is also enabled. Use default features for
//! Soroban Wasm builds.

pub mod debug;
pub mod ec;
pub mod field;
pub mod flavour;
pub mod hash;
pub mod types;
pub mod verifier;

// Five more files in `src/` are still the bb 0.87 code and do not compile
// against the 6.1 types: `utils` (key and proof loading), `transcript`,
// `sumcheck`, `relations` and `shplemini`. The change that ports one of them
// declares it here again. `utils` must not keep the 0.87 VK infinity check:
// bb 6.1 VKs commit to (0,0) for unused selectors.

pub use flavour::Flavour;
pub use verifier::{UltraHonkVerifier, VerifyError, VkLoadError};
