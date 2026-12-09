//! Shared test utilities for the UltraHonk workspace.
//!
//! Provides [`Fixture`] for loading circuit artifacts from `/circuits/<name>/fixtures/`.
//!
//! This crate depends on `ultrahonk_soroban_verifier` for [`Flavour`] and the
//! verifier's constants, and the verifier does not depend on this crate.
//!
//! A verifier test that needs a [`Fixture`] can add this crate as a
//! dev-dependency, which Cargo allows, but it has to be an integration test in
//! the verifier's `tests/` directory. A `#[cfg(test)]` unit test is compiled
//! into a second build of the verifier, while this crate links the first. The
//! two builds define separate types, so a [`Flavour`] from one is not accepted
//! where the other's is expected.

mod fixture;
mod reference;

pub use fixture::Fixture;
pub use reference::Reference;
pub use ultrahonk_soroban_verifier::Flavour;
