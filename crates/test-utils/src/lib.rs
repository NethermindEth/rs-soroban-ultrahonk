//! Shared test utilities for the UltraHonk workspace.
//!
//! Provides [`Fixture`] for loading circuit artifacts from `/circuits/<name>/fixtures/`
//! and helpers for creating negative-test inputs.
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

pub mod reference;

pub use reference::Reference;
pub use ultrahonk_soroban_verifier::Flavour;

use reference::ensure_eq;
use sha2::{Digest, Sha256};
use soroban_sdk::{Bytes, Env};
use std::{fs, path::PathBuf};
use ultrahonk_soroban_verifier::types::{FIELD_ELEMENT_SIZE, PAIRING_POINTS_SIZE};

/// One committed proof of a circuit, the inputs it verifies against, and the
/// values bb's own verifier computes for it.
pub struct Fixture {
    pub proof: Vec<u8>,
    pub vk: Vec<u8>,
    pub public_inputs: Vec<u8>,
    /// bb's reference values for `proof`.
    pub reference: Reference,
}

impl Fixture {
    /// Loads a circuit's committed fixtures for one proof flavour.
    ///
    /// `name` must match a directory under the top-level `circuits/` directory
    /// (e.g. `"simple_circuit"`, `"fib_chain"`). The key and the public inputs
    /// are the same for both flavours; the proof and the reference values are
    /// the ones of `flavour`.
    ///
    /// # Panics
    ///
    /// Panics if a file is missing, or if the reference values do not belong
    /// to the proof; see [`Reference`] for what is checked.
    pub fn load(name: &str, flavour: Flavour) -> Self {
        let dir = fixtures_dir(name);
        let read = |file: &str| {
            fs::read(dir.join(file)).unwrap_or_else(|e| panic!("{}/{file}: {e}", dir.display()))
        };
        let stem = file_stem(flavour);
        let proof = read(&format!("{stem}.proof"));
        let vk = read("vk");
        let public_inputs = read("public_inputs");
        let json = read(&format!("{stem}.reference.json"));
        let reference = Reference::parse(name, flavour, &json);
        let fixture = Self {
            proof,
            vk,
            public_inputs,
            reference,
        };
        fixture
            .check_binding(flavour)
            .unwrap_or_else(|e| panic!("{name} {flavour:?} reference values: {e}"));
        fixture
    }

    /// Checks that the reference values belong to the other three files:
    /// their SHA-256, the proof length and the public input count.
    fn check_binding(&self, flavour: Flavour) -> Result<(), String> {
        let meta = &self.reference.meta;
        for (name, bytes, expected) in [
            ("proof", &self.proof, meta.proof_sha256),
            ("vk", &self.vk, meta.vk_sha256),
            (
                "publicInputs",
                &self.public_inputs,
                meta.public_inputs_sha256,
            ),
        ] {
            let actual: [u8; 32] = Sha256::digest(bytes).into();
            if actual != *expected {
                return Err(format!(
                    "meta.{name}Sha256: reference values were not produced from this {name}"
                ));
            }
        }
        ensure_eq(
            self.proof.len(),
            flavour.proof_bytes(meta.log_n),
            "length of the proof",
        )?;
        ensure_eq(
            meta.num_public_inputs,
            self.public_inputs.len() / FIELD_ELEMENT_SIZE + PAIRING_POINTS_SIZE,
            "meta.numPublicInputs",
        )
    }

    /// Converts the raw byte vectors into Soroban `Bytes` values.
    pub fn into_bytes(self, env: &Env) -> (Bytes, Bytes, Bytes) {
        (
            Bytes::from_slice(env, &self.proof),
            Bytes::from_slice(env, &self.vk),
            Bytes::from_slice(env, &self.public_inputs),
        )
    }
}

fn circuits_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../circuits")
}

fn fixtures_dir(name: &str) -> PathBuf {
    circuits_dir().join(name).join("fixtures")
}

/// The name `build_all.sh` gives the files of a flavour, as in `zk.proof`.
fn file_stem(flavour: Flavour) -> &'static str {
    match flavour {
        Flavour::NonZk => "non_zk",
        Flavour::Zk => "zk",
    }
}

/// Returns a copy of `bytes` with the byte at `offset` XOR'd by `mask`.
///
/// Useful for deterministic, single-byte proof/VK/public-input mutations in
/// negative tests.
///
/// # Panics
///
/// Panics if `offset >= bytes.len()`.
pub fn mutate_byte(bytes: &[u8], offset: usize, mask: u8) -> Vec<u8> {
    let mut out = bytes.to_vec();
    out[offset] ^= mask;
    out
}

/// Returns a copy of `bytes` truncated to `len` bytes.
///
/// Useful for testing how the verifier handles short/malformed inputs.
///
/// # Panics
///
/// Panics if `len > bytes.len()`.
pub fn truncate(bytes: &[u8], len: usize) -> Vec<u8> {
    bytes[..len].to_vec()
}

#[cfg(test)]
mod tests {
    use super::*;

    const FLAVOURS: [Flavour; 2] = [Flavour::NonZk, Flavour::Zk];

    /// Every directory in `circuits/` that holds a circuit.
    fn circuits() -> Vec<String> {
        let mut names: Vec<String> = fs::read_dir(circuits_dir())
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.join("Nargo.toml").is_file())
            .map(|path| path.file_name().unwrap().to_str().unwrap().to_owned())
            .collect();
        names.sort();
        names
    }

    /// Runs `check_binding` on a loaded fixture after `damage` edits it.
    fn binding_error(flavour: Flavour, damage: fn(&mut Fixture)) -> String {
        let mut f = Fixture::load("simple_circuit", flavour);
        damage(&mut f);
        f.check_binding(flavour).unwrap_err()
    }

    #[test]
    fn rejects_other_inputs() {
        type Damage = fn(&mut Fixture);
        let edits: [(Damage, &str); 3] = [
            (|f| f.proof[0] ^= 1, "not produced from this proof"),
            (|f| f.vk[0] ^= 1, "not produced from this vk"),
            (
                |f| f.public_inputs[0] ^= 1,
                "not produced from this publicInputs",
            ),
        ];
        for (edit, expected) in edits {
            let error = binding_error(Flavour::Zk, edit);
            assert!(error.contains(expected), "{error}");
        }
    }

    #[test]
    fn rejects_counts_that_do_not_match_the_files() {
        let error = binding_error(Flavour::Zk, |f| f.reference.meta.num_public_inputs = 8);
        assert!(
            error.contains("meta.numPublicInputs: expected 9, found 8"),
            "{error}"
        );
        let error = binding_error(Flavour::Zk, |f| f.reference.meta.log_n = 6);
        assert!(error.contains("length of the proof"), "{error}");
    }

    #[test]
    #[should_panic(expected = "simple_circuit Zk reference values: meta.proofSha256")]
    fn load_panics_with_the_reason() {
        let mut f = Fixture::load("simple_circuit", Flavour::Zk);
        f.proof[0] ^= 1;
        f.check_binding(Flavour::Zk)
            .unwrap_or_else(|e| panic!("simple_circuit Zk reference values: {e}"));
    }

    #[test]
    fn every_circuit_loads_in_both_flavours() {
        let circuits = circuits();
        assert!(!circuits.is_empty());
        for name in &circuits {
            for flavour in FLAVOURS {
                let f = Fixture::load(name, flavour);
                assert_eq!(
                    f.proof.len(),
                    flavour.proof_bytes(f.reference.meta.log_n),
                    "{name} {flavour:?}"
                );
            }
        }
    }

    /// simple_circuit verifies no other proof, so there is nothing to fold.
    #[test]
    fn simple_circuit_carries_no_pairing_points() {
        for flavour in FLAVOURS {
            let f = Fixture::load("simple_circuit", flavour);
            assert_eq!(f.proof.len(), flavour.proof_bytes(5));
            assert!(f.reference.shplemini.pairing_points_default);
            assert!(f.reference.shplemini.fold.is_none());
        }
    }
}
