//! Reads the reference values in `tests/fixtures/reference/`.
//!
//! A `reference.json` holds the values bb 6.1's Solidity verifier computes
//! while verifying one proof. The file is produced by `tools/bb-reference`.
//! Its `meta` object records the SHA-256 of the proof, the verification key
//! and the public inputs, and loading fails when they do not match, so the
//! values can never be compared against a different proof by accident.
//!
//! The key, the public inputs and the non-ZK proof are the circuit's
//! committed fixtures in `circuits/<circuit>/fixtures/`, which CI rebuilds and
//! compares. A ZK proof is masked with fresh randomness every time it is
//! made, so the one the values belong to is committed here, next to them.
//!
//! The proofs are bb 6.1 proofs for the `evm` and `evm-no-zk` targets. They
//! differ from bb 0.87 proofs in length and in how the transcript starts, so
//! a stage can be checked against these values only after it is ported to
//! bb 6.1.
//!
//! Values are looked up by the names bb's Solidity verifier uses, for example
//! `challenges.shplonkZ` or `sumcheck.subrelations`. Field elements are
//! returned as big-endian 32-byte words, and curve points as 64 bytes: x, then
//! y.

#![allow(dead_code)]

use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{fs, path::PathBuf};
use ultrahonk_test_utils::Fixture;

/// The bb verifier target a fixture was produced for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flavour {
    /// `--verifier_target evm-no-zk`
    NonZk,
    /// `--verifier_target evm`
    Zk,
}

impl Flavour {
    /// The name bb uses for the target, which is also the fixture directory.
    pub fn target(self) -> &'static str {
        match self {
            Flavour::NonZk => "evm-no-zk",
            Flavour::Zk => "evm",
        }
    }
}

/// One proof, its inputs, and bb's reference values for it.
pub struct Reference {
    pub proof: Vec<u8>,
    pub vk: Vec<u8>,
    pub public_inputs: Vec<u8>,
    values: Value,
}

impl Reference {
    /// Loads the values in `tests/fixtures/reference/<circuit>/<flavour>/`
    /// and the inputs they were computed from.
    pub fn load(circuit: &str, flavour: Flavour) -> Self {
        let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/reference")
            .join(circuit)
            .join(flavour.target());
        let read = |name: &str| {
            fs::read(dir.join(name)).unwrap_or_else(|e| panic!("{}/{name}: {e}", dir.display()))
        };
        let fixture = Fixture::load(circuit);
        let proof = match flavour {
            Flavour::NonZk => fixture.proof,
            Flavour::Zk => read("proof"),
        };
        let reference = Self::from_parts(
            proof,
            fixture.vk,
            fixture.public_inputs,
            &read("reference.json"),
        );
        assert_eq!(reference.string("meta.flavour"), flavour.target());
        assert_eq!(reference.string("meta.circuit"), circuit);
        reference
    }

    /// Builds a reference from the three inputs and the JSON file, checking
    /// that the values were produced from these inputs.
    pub fn from_parts(proof: Vec<u8>, vk: Vec<u8>, public_inputs: Vec<u8>, json: &[u8]) -> Self {
        let values = serde_json::from_slice(json).expect("reference.json is not valid JSON");
        let reference = Self {
            proof,
            vk,
            public_inputs,
            values,
        };
        for (name, bytes) in [
            ("proof", &reference.proof),
            ("vk", &reference.vk),
            ("publicInputs", &reference.public_inputs),
        ] {
            let expected = reference.word(&format!("meta.{name}Sha256"));
            let actual: [u8; 32] = Sha256::digest(bytes).into();
            assert_eq!(
                actual, expected,
                "reference values were not produced from this {name}"
            );
        }
        reference
    }

    /// `log2` of the circuit size.
    pub fn log_n(&self) -> usize {
        self.get("meta.logN").as_u64().expect("meta.logN") as usize
    }

    /// A single value, such as `challenges.eta`.
    pub fn word(&self, path: &str) -> [u8; 32] {
        expect_hex(path, self.get(path))
    }

    /// An array of values, such as `sumcheck.subrelations`.
    pub fn words(&self, path: &str) -> Vec<[u8; 32]> {
        self.array(path)
            .iter()
            .map(|v| expect_hex(path, v))
            .collect()
    }

    /// A curve point, such as `shplemini.P0`.
    pub fn point(&self, path: &str) -> [u8; 64] {
        expect_hex(path, self.get(path))
    }

    /// An array of curve points, such as `shplemini.commitments`.
    pub fn points(&self, path: &str) -> Vec<[u8; 64]> {
        self.array(path)
            .iter()
            .map(|v| expect_hex(path, v))
            .collect()
    }

    /// A boolean, such as `shplemini.pairingPointsDefault`.
    pub fn flag(&self, path: &str) -> bool {
        self.get(path)
            .as_bool()
            .unwrap_or_else(|| panic!("{path} is not a boolean"))
    }

    /// Whether the file has a value at `path`. Some values exist for one
    /// flavour only.
    pub fn has(&self, path: &str) -> bool {
        self.lookup(path).is_some()
    }

    fn array(&self, path: &str) -> &[Value] {
        self.get(path)
            .as_array()
            .unwrap_or_else(|| panic!("{path} is not an array"))
    }

    fn string(&self, path: &str) -> &str {
        self.get(path)
            .as_str()
            .unwrap_or_else(|| panic!("{path} is not a string"))
    }

    fn get(&self, path: &str) -> &Value {
        self.lookup(path)
            .unwrap_or_else(|| panic!("no reference value at {path}"))
    }

    fn lookup(&self, path: &str) -> Option<&Value> {
        path.split('.').try_fold(&self.values, |v, key| v.get(key))
    }
}

/// Parses a hex value of `N` bytes, naming `path` when it is malformed.
fn expect_hex<const N: usize>(path: &str, value: &Value) -> [u8; N] {
    parse_hex(value).unwrap_or_else(|| panic!("{path} is not a {N}-byte hex value"))
}

/// Parses `0x` followed by exactly `2 * N` hex digits.
fn parse_hex<const N: usize>(value: &Value) -> Option<[u8; N]> {
    let digits = value.as_str()?.strip_prefix("0x")?;
    let mut out = [0u8; N];
    hex::decode_to_slice(digits, &mut out).ok()?;
    Some(out)
}
