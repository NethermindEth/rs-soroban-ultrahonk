//! [`Fixture`]: a circuit's committed proof, key, public inputs and reference values.

use crate::{ensure_eq, Flavour, Reference, CIRCUITS_DIR};
use sha2::{Digest, Sha256};
use soroban_sdk::{Bytes, Env};
use std::{fs, path::Path};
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

/// A fixture's four files as read, unchecked.
pub(crate) struct FixtureFiles {
    pub(crate) proof: Vec<u8>,
    pub(crate) vk: Vec<u8>,
    pub(crate) public_inputs: Vec<u8>,
    pub(crate) reference: Vec<u8>,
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
    /// to the proof; see the [`reference`](mod@crate::reference) module for what is checked.
    pub fn load(name: &str, flavour: Flavour) -> Self {
        Self::from_files(Self::read(name, flavour), name, flavour)
            .unwrap_or_else(|e| panic!("{name} {flavour:?} reference values: {e}"))
    }

    /// Reads the files of `name` for `flavour`; panics with the path on a read error.
    pub(crate) fn read(name: &str, flavour: Flavour) -> FixtureFiles {
        let dir = Path::new(CIRCUITS_DIR).join(name).join("fixtures");
        // The name `build_all.sh` gives the files of a flavour, as in `zk.proof`.
        let stem = match flavour {
            Flavour::NonZk => "non_zk",
            Flavour::Zk => "zk",
        };
        let read = |file: &str| {
            fs::read(dir.join(file)).unwrap_or_else(|e| panic!("{}/{file}: {e}", dir.display()))
        };
        FixtureFiles {
            proof: read(&format!("{stem}.proof")),
            vk: read("vk"),
            public_inputs: read("public_inputs"),
            reference: read(&format!("{stem}.reference.json")),
        }
    }

    /// Parses the reference values of `files` and checks that they belong to
    /// circuit `name`, `flavour` and the other three files.
    fn from_files(files: FixtureFiles, name: &str, flavour: Flavour) -> Result<Self, String> {
        let reference = Reference::parse(&files.reference)?;
        check_consistency(&reference, &files, name, flavour)?;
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

/// Checks that `reference` is for circuit `name` and `flavour`, and was
/// produced from `files`: their SHA-256, the proof length and the public
/// input count.
fn check_consistency(
    reference: &Reference,
    files: &FixtureFiles,
    name: &str,
    flavour: Flavour,
) -> Result<(), String> {
    let meta = &reference.meta;
    ensure_eq(meta.circuit.as_str(), name, "meta.circuit")?;
    ensure_eq(meta.flavour, flavour, "meta.flavour")?;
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
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::Value;

    const FLAVOURS: [Flavour; 2] = [Flavour::NonZk, Flavour::Zk];

    /// Every directory in `circuits/` that holds a circuit.
    fn circuits() -> Vec<String> {
        let mut names: Vec<String> = fs::read_dir(CIRCUITS_DIR)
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

    /// Loads simple_circuit's ZK fixture after applying `edit` to its files.
    fn load_with_edit(edit: Edit) -> Result<Fixture, String> {
        let mut files = Fixture::read("simple_circuit", Flavour::Zk);
        let mut json: Value = serde_json::from_slice(&files.reference).unwrap();
        edit(&mut files, &mut json);
        files.reference = serde_json::to_vec(&json).unwrap();
        Fixture::from_files(files, "simple_circuit", Flavour::Zk)
    }

    #[test]
    fn rejects_files_that_do_not_match_the_reference() {
        let cases: [(Edit, &str); 6] = [
            (
                |_, j| j["meta"]["circuit"] = "fib_chain".into(),
                "meta.circuit: expected \"simple_circuit\", found \"fib_chain\"",
            ),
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
            let Err(error) = load_with_edit(edit) else {
                panic!("the damaged fixture was accepted: {expected:?}");
            };
            assert!(
                error.contains(expected),
                "expected {expected:?}, got {error:?}"
            );
        }
    }

    #[test]
    fn rejects_a_reference_of_another_flavour() {
        let files = Fixture::read("simple_circuit", Flavour::NonZk);
        let error = Fixture::from_files(files, "simple_circuit", Flavour::Zk)
            .err()
            .unwrap();
        assert!(error.starts_with("meta.flavour"), "{error}");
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
