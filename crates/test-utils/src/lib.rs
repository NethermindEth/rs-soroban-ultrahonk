//! Shared test utilities for the UltraHonk workspace.
//!
//! Provides [`Fixture`] for loading circuit artifacts from `/circuits/<name>/fixtures/`
//! and helpers for creating negative-test inputs.
//!
//! This crate depends on `ultrahonk_soroban_verifier` for [`Flavour`] and the
//! verifier's constants, and the verifier does not depend on this crate.
//!
//! The verifier's own `#[cfg(test)]` unit tests can use this crate too. They
//! compile into a second build of the verifier, whose `Flavour` is a separate
//! type; convert this crate's [`Flavour`] with `.into()` (the verifier's
//! `test_support` module).

mod reference;

pub use reference::Reference;
pub use ultrahonk_soroban_verifier::Flavour;

use soroban_sdk::{Bytes, Env};
use std::{fs, path::PathBuf};

const DEFAULT_CIRCUIT: &str = "simple_circuit";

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
        let reference = Reference::parse(
            name,
            flavour,
            &proof,
            &vk,
            &public_inputs,
            &read(&format!("{stem}.reference.json")),
        );
        Self {
            proof,
            vk,
            public_inputs,
            reference,
        }
    }

    /// Loads a fixture for tests that need one valid circuit and do not depend on which.
    pub fn load_default(flavour: Flavour) -> Self {
        Self::load(DEFAULT_CIRCUIT, flavour)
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

/// Returns every directory in `circuits/` that holds a circuit, sorted.
pub fn circuits() -> Vec<String> {
    let mut names: Vec<String> = fs::read_dir(circuits_dir())
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.join("Nargo.toml").is_file())
        .map(|path| path.file_name().unwrap().to_str().unwrap().to_owned())
        .collect();
    names.sort();
    names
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

/// BN254 scalar-field modulus `r`.
pub const BN254_FR_MODULUS_BE: [u8; 32] = [
    0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58, 0x5d,
    0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xf0, 0x00, 0x00, 0x01,
];

/// `a + b` for big-endian 256-bit integers. Panics if the sum does not fit.
pub fn add_be_words(a: [u8; 32], b: [u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut carry = 0u16;
    for i in (0..32).rev() {
        let sum = a[i] as u16 + b[i] as u16 + carry;
        out[i] = sum as u8;
        carry = sum >> 8;
    }
    assert_eq!(carry, 0);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::Value;

    const FLAVOURS: [Flavour; 2] = [Flavour::NonZk, Flavour::Zk];

    /// The parts of a fixture before they are checked, so that a test can
    /// damage one of them first.
    struct Parts {
        flavour: Flavour,
        proof: Vec<u8>,
        vk: Vec<u8>,
        public_inputs: Vec<u8>,
        json: Value,
    }

    impl Parts {
        fn of_simple_circuit(flavour: Flavour) -> Self {
            let f = Fixture::load("simple_circuit", flavour);
            let path = fixtures_dir("simple_circuit")
                .join(format!("{}.reference.json", file_stem(flavour)));
            Self {
                flavour,
                proof: f.proof,
                vk: f.vk,
                public_inputs: f.public_inputs,
                json: serde_json::from_slice(&fs::read(path).unwrap()).unwrap(),
            }
        }

        fn parse_as(&self, flavour: Flavour) -> Reference {
            Reference::parse(
                "simple_circuit",
                flavour,
                &self.proof,
                &self.vk,
                &self.public_inputs,
                &serde_json::to_vec(&self.json).unwrap(),
            )
        }

        fn parse(&self) -> Reference {
            self.parse_as(self.flavour)
        }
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
                    flavour.proof_bytes(f.reference.log_n()),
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
            assert!(f.reference.flag("shplemini.pairingPointsDefault"));
            assert!(!f.reference.has("shplemini.fold"));
        }
    }

    /// recursive verifies a simple_circuit proof, so its pairing points need folding.
    #[test]
    fn recursive_carries_pairing_points() {
        for flavour in FLAVOURS {
            let f = Fixture::load("recursive", flavour);
            assert!(!f.reference.flag("shplemini.pairingPointsDefault"));
            assert!(f.reference.has("shplemini.fold"));
        }
    }

    #[test]
    #[should_panic(expected = "reference values were not produced from this proof")]
    fn reference_rejects_another_proof() {
        let mut parts = Parts::of_simple_circuit(Flavour::Zk);
        parts.proof[0] ^= 1;
        parts.parse();
    }

    #[test]
    #[should_panic(expected = "meta.flavour")]
    fn reference_rejects_another_flavour() {
        Parts::of_simple_circuit(Flavour::Zk).parse_as(Flavour::NonZk);
    }

    #[test]
    #[should_panic(expected = "another bb version")]
    fn reference_rejects_another_bb_version() {
        let mut parts = Parts::of_simple_circuit(Flavour::NonZk);
        parts.json["meta"]["bbVersion"] = "0.87.0".into();
        parts.parse();
    }

    #[test]
    #[should_panic(expected = "no reference value at challenges.eta")]
    fn reference_rejects_a_missing_value() {
        let mut parts = Parts::of_simple_circuit(Flavour::Zk);
        parts.json["challenges"]
            .as_object_mut()
            .unwrap()
            .remove("eta")
            .unwrap();
        parts.parse();
    }

    #[test]
    #[should_panic(expected = "length of shplemini.foldPosEvaluations")]
    fn reference_rejects_a_short_array() {
        let mut parts = Parts::of_simple_circuit(Flavour::Zk);
        parts.json["shplemini"]["foldPosEvaluations"]
            .as_array_mut()
            .unwrap()
            .pop()
            .unwrap();
        parts.parse();
    }
}
