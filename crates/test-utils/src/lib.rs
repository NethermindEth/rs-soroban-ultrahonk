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
