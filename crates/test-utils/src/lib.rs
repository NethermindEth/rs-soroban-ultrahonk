//! Shared test utilities for the UltraHonk workspace.
//!
//! Provides [`Fixture`] for loading circuit artifacts from `/circuits/<name>/fixtures/`.
//!
//! This crate depends on `ultrahonk_soroban_verifier` for [`Flavour`] and the
//! verifier's constants, and the verifier does not depend on this crate.
//!
//! The verifier's own `#[cfg(test)]` unit tests can use this crate too. They
//! compile into a second build of the verifier, whose `Flavour` is a separate
//! type; convert this crate's [`Flavour`] with `.into()` (the verifier's
//! `test_support` module).

mod fixture;
mod reference;

pub use fixture::{circuits, Fixture};
pub use reference::Reference;
pub use ultrahonk_soroban_verifier::Flavour;

/// Byte offset of `sumcheck_univariates[0][0]` in a non-ZK proof: eight
/// pairing-point limbs and eight commitments come first.
// bb v6.1.0: honk_contract.hpp, loadProof
pub const NON_ZK_FIRST_SUMCHECK_BYTE: usize = 24 * 32;

/// Byte offset of `sumcheck_univariates[0][0]` in a ZK proof: the Gemini
/// masking commitment, a Libra commitment and the Libra sum also come before
/// it.
// bb v6.1.0: honk_zk_contract.hpp, loadProof
pub const ZK_FIRST_SUMCHECK_BYTE: usize = 29 * 32;
