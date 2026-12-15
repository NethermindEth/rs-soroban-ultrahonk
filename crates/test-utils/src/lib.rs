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

/// BN254 base-field modulus, big-endian: `Q` in bb's Solidity verifier.
pub const Q: [u8; 32] = [
    0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58, 0x5d,
    0x97, 0x81, 0x6a, 0x91, 0x68, 0x71, 0xca, 0x8d, 0x3c, 0x20, 0x8c, 0x16, 0xd8, 0x7c, 0xfd, 0x47,
];
