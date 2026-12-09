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

/// A fixture's four files, unchecked.
pub(crate) struct FixtureFiles {
    pub(crate) proof: Vec<u8>,
    pub(crate) vk: Vec<u8>,
    pub(crate) public_inputs: Vec<u8>,
    pub(crate) reference: Vec<u8>,
}

impl FixtureFiles {
    /// Reads the files of `name` for `flavour`; panics with the path on a read error.
    pub(crate) fn read(name: &str, flavour: Flavour) -> Self {
        let dir = circuits_dir().join(name).join("fixtures");
        // The name `build_all.sh` gives the files of a flavour, as in `zk.proof`.
        let stem = match flavour {
            Flavour::NonZk => "non_zk",
            Flavour::Zk => "zk",
        };
        let read = |file: &str| {
            fs::read(dir.join(file)).unwrap_or_else(|e| panic!("{}/{file}: {e}", dir.display()))
        };
        Self {
            proof: read(&format!("{stem}.proof")),
            vk: read("vk"),
            public_inputs: read("public_inputs"),
            reference: read(&format!("{stem}.reference.json")),
        }
    }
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
    /// to the proof; see the [`reference`](mod@reference) module for what is checked.
    pub fn load(name: &str, flavour: Flavour) -> Self {
        Self::from_files(FixtureFiles::read(name, flavour), name, flavour)
            .unwrap_or_else(|e| panic!("{name} {flavour:?} reference values: {e}"))
    }

    /// Parses the reference values of `files` and checks that they belong to
    /// the other three files: their SHA-256, the proof length and the public
    /// input count.
    fn from_files(files: FixtureFiles, name: &str, flavour: Flavour) -> Result<Self, String> {
        let reference = Reference::parse(name, flavour, &files.reference)?;
        let meta = &reference.meta;
        for (file, bytes, expected) in [
            ("proof", &files.proof, meta.proof_sha256),
            ("vk", &files.vk, meta.vk_sha256),
            (
                "publicInputs",
                &files.public_inputs,
                meta.public_inputs_sha256,
            ),
        ] {
            let actual: [u8; 32] = Sha256::digest(bytes).into();
            if actual != expected.0 {
                return Err(format!(
                    "meta.{file}Sha256: reference values were not produced from this {file}"
                ));
            }
        }
        ensure_eq(
            files.proof.len(),
            flavour.proof_bytes(meta.log_n),
            "length of the proof",
        )?;
        ensure_eq(
            meta.num_public_inputs,
            files.public_inputs.len() / FIELD_ELEMENT_SIZE + PAIRING_POINTS_SIZE,
            "meta.numPublicInputs",
        )?;
        Ok(Self {
            proof: files.proof,
            vk: files.vk,
            public_inputs: files.public_inputs,
            reference,
        })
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
    use serde_json::Value;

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

    /// An edit to the files of a fixture and to its reference JSON.
    type Edit = fn(&mut FixtureFiles, &mut Value);

    /// Loads simple_circuit's ZK fixture after `edit` and returns the error.
    fn load_error(edit: Edit) -> String {
        let mut files = FixtureFiles::read("simple_circuit", Flavour::Zk);
        let mut json: Value = serde_json::from_slice(&files.reference).unwrap();
        edit(&mut files, &mut json);
        files.reference = serde_json::to_vec(&json).unwrap();
        match Fixture::from_files(files, "simple_circuit", Flavour::Zk) {
            Ok(_) => panic!("the damaged fixture was accepted"),
            Err(error) => error,
        }
    }

    #[test]
    fn rejects_files_that_do_not_match_the_reference() {
        let cases: [(Edit, &str); 5] = [
            (|f, _| f.proof[0] ^= 1, "not produced from this proof"),
            (|f, _| f.vk[0] ^= 1, "not produced from this vk"),
            (
                |f, _| f.public_inputs[0] ^= 1,
                "not produced from this publicInputs",
            ),
            (
                |_, j| j["meta"]["numPublicInputs"] = 8.into(),
                "meta.numPublicInputs: expected 9, found 8",
            ),
            (
                |f, j| {
                    f.proof.truncate(f.proof.len() - 32);
                    let sha: [u8; 32] = Sha256::digest(&f.proof).into();
                    j["meta"]["proofSha256"] = format!("0x{}", hex::encode(sha)).into();
                },
                "length of the proof",
            ),
        ];
        for (edit, expected) in cases {
            let error = load_error(edit);
            assert!(
                error.contains(expected),
                "expected {expected:?}, got {error:?}"
            );
        }
    }

    #[test]
    fn every_circuit_loads_in_both_flavours() {
        let circuits = circuits();
        assert!(!circuits.is_empty());
        for name in &circuits {
            for flavour in FLAVOURS {
                Fixture::load(name, flavour);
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
