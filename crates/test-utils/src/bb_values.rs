//! The values bb's own verifier computes while it verifies one proof.
//!
//! `circuits/<name>/fixtures/` holds a `<flavour>.reference.json` next to
//! each committed proof. `tools/bb-reference` writes it from the Solidity
//! verifier bb generates, and `circuits/scripts/build_all.sh` runs the tool
//! for every circuit, so CI notices a file that no longer matches its proof.
//!
//! A [`BbValues`] exists only inside a [`crate::Fixture`], which loads it
//! together with the proof it was computed from. Loading checks three things
//! before any test reads a value:
//!
//! - the file was produced from this proof, key and public inputs, by their
//!   SHA-256 in `meta`;
//! - it was produced by the bb version pinned in `toolchain`;
//! - it has the shape of its flavour: every value a stage test reads is
//!   present, and the proof and MSM have the sizes that `Flavour::proof_bytes`
//!   and `Flavour::msm_size` give them.
//!
//! The last check works in both directions. It rejects a damaged file, and it
//! fails when one of those two sizes disagrees with what bb produced. The
//! verifier's own tests check the alpha and subrelation counts.
//!
//! Values are looked up by the names bb's Solidity verifier uses, for example
//! `challenges.shplonkZ` or `sumcheck.subrelations`. Field elements are
//! returned as big-endian 32-byte words, and curve points as 64 bytes: x, then
//! y.

use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{fs, path::PathBuf};
use ultrahonk_soroban_verifier::Flavour;

/// Openings of the Libra polynomials that the ZK opening check batches.
///
/// BB: `NUM_SMALL_IPA_OPENING_CLAIMS` in `honk_zk_contract.hpp`. The verifier
/// crate has no constant for it yet.
const NUM_SMALL_IPA_OPENING_CLAIMS: usize = 5;

/// The name bb uses for the verifier target of a flavour, which is what
/// `meta.flavour` records.
fn bb_target(flavour: Flavour) -> &'static str {
    match flavour {
        Flavour::NonZk => "evm-no-zk",
        Flavour::Zk => "evm",
    }
}

/// `BB_VERSION` from `toolchain`, the one place the bb version is pinned.
fn pinned_bb_version() -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../toolchain");
    let text = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    text.lines()
        .find_map(|line| line.strip_prefix("BB_VERSION="))
        .expect("toolchain has no BB_VERSION line")
        .trim()
        .to_owned()
}

/// bb's reference values for one proof.
pub struct BbValues {
    values: Value,
}

impl BbValues {
    /// Parses a reference file and checks it against the inputs it is loaded
    /// with. Panics with the reason when a check fails.
    pub(crate) fn parse(
        circuit: &str,
        flavour: Flavour,
        proof: &[u8],
        vk: &[u8],
        public_inputs: &[u8],
        json: &[u8],
    ) -> Self {
        let values = serde_json::from_slice(json).expect("reference file is not valid JSON");
        let bb_values = Self { values };

        assert_eq!(bb_values.string("meta.circuit"), circuit, "meta.circuit");
        assert_eq!(
            bb_values.string("meta.flavour"),
            bb_target(flavour),
            "meta.flavour"
        );
        assert_eq!(
            bb_values.string("meta.bbVersion"),
            pinned_bb_version(),
            "reference values were produced by another bb version than `toolchain` pins"
        );
        for (name, bytes) in [
            ("proof", proof),
            ("vk", vk),
            ("publicInputs", public_inputs),
        ] {
            let expected = bb_values.word(&format!("meta.{name}Sha256"));
            let actual: [u8; 32] = Sha256::digest(bytes).into();
            assert_eq!(
                actual, expected,
                "reference values were not produced from this {name}"
            );
        }
        bb_values.check_shape(flavour, proof.len());
        bb_values
    }

    fn check_shape(&self, flavour: Flavour, proof_len: usize) {
        let zk = flavour.is_zk();
        let log_n = self.log_n();
        let len = |path: &str, expected: usize| {
            assert_eq!(self.array(path).len(), expected, "length of {path}");
        };

        assert_eq!(proof_len, flavour.proof_bytes(log_n), "length of the proof");

        for name in [
            "eta",
            "romLogupGamma",
            "beta",
            "gamma",
            "rho",
            "geminiR",
            "shplonkNu",
            "shplonkZ",
        ] {
            self.word(&format!("challenges.{name}"));
        }
        self.words("challenges.alphas"); // present; relations.rs tests check the count
        assert_eq!(self.words("challenges.gateChallenges").len(), log_n);
        assert_eq!(self.words("challenges.sumCheckUChallenges").len(), log_n);
        assert_eq!(self.has("challenges.libraChallenge"), zk);
        self.word("publicInputsDelta");

        self.word("sumcheck.powPartialEvaluation");
        self.words("sumcheck.subrelations"); // present; relations.rs tests check the count
                                             // One target per round, and the one the relation sum is compared with.
        let round_targets = self.words("sumcheck.roundTargets");
        assert_eq!(round_targets.len(), log_n + 1);
        let relation_sum = if zk {
            self.word("sumcheck.rowDisablingProduct");
            self.word("sumcheck.maskedRelationSum")
        } else {
            self.word("sumcheck.grandHonkRelationSum")
        };
        assert_eq!(round_targets.last(), Some(&relation_sum));

        len("shplemini.powersOfEvaluationChallenge", log_n);
        len("shplemini.foldPosEvaluations", log_n);
        for name in [
            "unshiftedScalar",
            "shiftedScalar",
            "batchedEvaluation",
            "constantTermAccumulator",
        ] {
            self.word(&format!("shplemini.{name}"));
        }
        let msm_size = flavour.msm_size(log_n);
        assert_eq!(self.words("shplemini.scalars").len(), msm_size);
        // Every scalar of the MSM has the commitment it multiplies.
        assert_eq!(self.points("shplemini.commitments").len(), msm_size);
        self.point("shplemini.P0");
        self.point("shplemini.P1");
        self.flag("shplemini.pairingPointsDefault");
        if zk {
            len("shplemini.denominators", NUM_SMALL_IPA_OPENING_CLAIMS);
            len("shplemini.batchingScalars", NUM_SMALL_IPA_OPENING_CLAIMS);
            for name in [
                "vanishingPolyEval",
                "challengePolyEval",
                "lagrangeFirst",
                "lagrangeLast",
            ] {
                self.word(&format!("shplemini.consistency.{name}"));
            }
        }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fixture::{file_stem, fixtures_dir},
        Fixture,
    };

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

        fn parse_as(&self, flavour: Flavour) -> BbValues {
            BbValues::parse(
                "simple_circuit",
                flavour,
                &self.proof,
                &self.vk,
                &self.public_inputs,
                &serde_json::to_vec(&self.json).unwrap(),
            )
        }

        fn parse(&self) -> BbValues {
            self.parse_as(self.flavour)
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
