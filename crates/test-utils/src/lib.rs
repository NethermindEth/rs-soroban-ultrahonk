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
pub mod reference;

pub use fixture::Fixture;
pub use reference::Reference;
pub use ultrahonk_soroban_verifier::Flavour;

use std::fmt::Debug;

/// The top-level `circuits/` directory, one subdirectory per circuit.
const CIRCUITS_DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../circuits");

/// The `toolchain` file, which pins the version of every tool.
const TOOLCHAIN: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../toolchain"));

/// `BB_VERSION` from [`TOOLCHAIN`].
fn pinned_bb_version() -> &'static str {
    TOOLCHAIN
        .lines()
        .find_map(|line| line.strip_prefix("BB_VERSION="))
        .expect("toolchain has a BB_VERSION line")
        .trim()
}

/// Fails with `what`, the expected value and the actual value unless they are equal.
fn ensure_eq<T: PartialEq + Debug>(actual: T, expected: T, what: &str) -> Result<(), String> {
    if actual == expected {
        Ok(())
    } else {
        Err(format!("{what}: expected {expected:?}, found {actual:?}"))
    }
}
