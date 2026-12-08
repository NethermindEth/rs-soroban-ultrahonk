//! The values bb's own verifier computes while it verifies one proof.
//!
//! `circuits/<name>/fixtures/` holds a `<flavour>.reference.json` next to
//! each committed proof. `tools/bb-reference` writes it from the Solidity
//! verifier bb generates, and `circuits/scripts/build_all.sh` runs the tool
//! for every circuit, so CI notices a file that no longer matches its proof.
//!
//! [`crate::Fixture::load`] loads a [`Reference`] together with the proof it
//! was computed from. The types below fix the file's shape: an unknown field
//! or a missing required field is an error, every value is `0x` hex of its
//! exact width, and the arrays whose length does not depend on the circuit
//! have the length of the verifier's own constant. An `Option` field may be
//! absent or `null`. Loading then checks what a type cannot:
//!
//! - the file was produced from this proof, key and public inputs, by their
//!   SHA-256 in `meta`, and for this circuit and flavour;
//! - it was produced by the bb version pinned in `noir-toolchain`;
//! - `meta.numPublicInputs` counts these public inputs and the pairing points;
//! - the arrays that grow with the circuit have the lengths `meta.logN` and
//!   [`Flavour`] give them;
//! - the ZK-only values are present exactly in a ZK file, and `fold` exactly
//!   when the pairing points are not the default;
//! - the last sumcheck round target is the relation sum.
//!
//! The length checks work in both directions. They reject a damaged file, and
//! they fail when a constant in `ultrahonk_soroban_verifier` disagrees with
//! what bb produced.
//!
//! Field names are the ones bb's Solidity verifier uses, in snake case.

use serde::{de::Error as _, Deserialize, Deserializer};
use sha2::{Digest, Sha256};
use std::{fmt::Debug, fs, ops::Deref, path::PathBuf};
use ultrahonk_soroban_verifier::{
    types::{
        CONST_PROOF_SIZE_LOG_N, FIELD_ELEMENT_SIZE, NUMBER_OF_ALPHAS, NUMBER_OF_SUBRELATIONS,
        PAIRING_POINTS_SIZE,
    },
    Flavour,
};

/// A field element, big-endian. Written as `0x` and 64 hex digits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Word(pub [u8; 32]);

/// A G1 point: x, then y, each big-endian. Written as `0x` and 128 hex digits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Point(pub [u8; 64]);

impl Deref for Word {
    type Target = [u8; 32];
    fn deref(&self) -> &[u8; 32] {
        &self.0
    }
}

impl Deref for Point {
    type Target = [u8; 64];
    fn deref(&self) -> &[u8; 64] {
        &self.0
    }
}

impl<'de> Deserialize<'de> for Word {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        hex_bytes(d).map(Word)
    }
}

impl<'de> Deserialize<'de> for Point {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        hex_bytes(d).map(Point)
    }
}

/// Reads a string of `0x` followed by exactly `2 * N` hex digits.
fn hex_bytes<'de, D: Deserializer<'de>, const N: usize>(d: D) -> Result<[u8; N], D::Error> {
    let s = String::deserialize(d)?;
    let mut out = [0; N];
    s.strip_prefix("0x")
        .and_then(|digits| hex::decode_to_slice(digits, &mut out).ok())
        .ok_or_else(|| D::Error::custom(format!("{s:?} is not 0x and {} hex digits", 2 * N)))?;
    Ok(out)
}

/// Openings of the Libra polynomials that the ZK opening check batches.
///
/// BB: `NUM_SMALL_IPA_OPENING_CLAIMS` in `honk_zk_contract.hpp`. The verifier
/// crate has no constant for it yet.
pub const NUM_SMALL_IPA_OPENING_CLAIMS: usize = 5;

/// bb's reference values for one proof.
///
/// Get one from [`crate::Fixture::load`]. Deserialising one directly skips
/// every check in the module docs except the types.
#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Reference {
    pub meta: Meta,
    pub challenges: Challenges,
    pub public_inputs_delta: Word,
    pub sumcheck: Sumcheck,
    pub shplemini: Shplemini,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Meta {
    pub circuit: String,
    pub bb_version: String,
    /// bb's verifier target: `evm-no-zk` or `evm`.
    pub flavour: String,
    pub log_n: usize,
    /// As bb counts them, with the pairing-point limbs.
    pub num_public_inputs: usize,
    pub vk_hash: Word,
    pub proof_sha256: Word,
    pub vk_sha256: Word,
    pub public_inputs_sha256: Word,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Challenges {
    pub eta: Word,
    pub rom_logup_gamma: Word,
    pub beta: Word,
    pub gamma: Word,
    pub alphas: [Word; NUMBER_OF_ALPHAS],
    /// `logN` entries.
    pub gate_challenges: Vec<Word>,
    /// `logN` entries.
    pub sum_check_u_challenges: Vec<Word>,
    pub rho: Word,
    pub gemini_r: Word,
    pub shplonk_nu: Word,
    pub shplonk_z: Word,
    /// ZK only.
    pub libra_challenge: Option<Word>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Sumcheck {
    /// `logN + 1` entries: one per round, then the relation sum.
    pub round_targets: Vec<Word>,
    pub pow_partial_evaluation: Word,
    pub subrelations: [Word; NUMBER_OF_SUBRELATIONS],
    pub grand_honk_relation_sum: Word,
    /// ZK only.
    pub row_disabling_product: Option<Word>,
    /// ZK only.
    pub masked_relation_sum: Option<Word>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Shplemini {
    /// `logN` entries.
    pub powers_of_evaluation_challenge: Vec<Word>,
    pub unshifted_scalar: Word,
    pub shifted_scalar: Word,
    pub batched_evaluation: Word,
    /// `logN` entries.
    pub fold_pos_evaluations: Vec<Word>,
    pub constant_term_accumulator: Word,
    /// `Flavour::msm_size(logN)` entries.
    pub scalars: Vec<Word>,
    /// `commitments[i]` is the point `scalars[i]` multiplies.
    pub commitments: Vec<Point>,
    pub pairing_points_default: bool,
    /// Present exactly when `pairing_points_default` is false.
    pub fold: Option<Fold>,
    #[serde(rename = "P0")]
    pub p0: Point,
    #[serde(rename = "P1")]
    pub p1: Point,
    /// ZK only.
    pub denominators: Option<[Word; NUM_SMALL_IPA_OPENING_CLAIMS]>,
    /// ZK only.
    pub batching_scalars: Option<[Word; NUM_SMALL_IPA_OPENING_CLAIMS]>,
    /// ZK only.
    pub consistency: Option<Consistency>,
}

/// The proof's own pairing points, and how they fold into `P0` and `P1`.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fold {
    #[serde(rename = "P0BeforeFold")]
    pub p0_before_fold: Point,
    #[serde(rename = "P1BeforeFold")]
    pub p1_before_fold: Point,
    #[serde(rename = "P0Other")]
    pub p0_other: Point,
    #[serde(rename = "P1Other")]
    pub p1_other: Point,
    #[serde(rename = "recursionSeparator")]
    pub recursion_separator: Word,
}

/// What bb's `checkEvalsConsistency` computes before it compares.
#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Consistency {
    pub vanishing_poly_eval: Word,
    pub challenge_poly_eval: Word,
    pub lagrange_first: Word,
    pub lagrange_last: Word,
}

/// The files a reference file is checked against.
pub(crate) struct Inputs<'a> {
    pub proof: &'a [u8],
    pub vk: &'a [u8],
    pub public_inputs: &'a [u8],
}

impl Reference {
    /// Parses a reference file and checks it against `circuit`, `flavour` and
    /// `inputs`. Panics with the reason when a check fails.
    pub(crate) fn parse(circuit: &str, flavour: Flavour, inputs: &Inputs, json: &[u8]) -> Self {
        Self::try_parse(circuit, flavour, inputs, json)
            .unwrap_or_else(|e| panic!("{circuit} {flavour:?} reference values: {e}"))
    }

    /// [`Reference::parse`], returning the reason instead of panicking.
    fn try_parse(
        circuit: &str,
        flavour: Flavour,
        inputs: &Inputs,
        json: &[u8],
    ) -> Result<Self, String> {
        // From bytes, so that a serde error names its line and column.
        let reference: Self = serde_json::from_slice(json).map_err(|e| e.to_string())?;
        reference.check_origin(circuit, flavour, inputs)?;
        reference.check_lengths(flavour, inputs)?;
        reference.check_consistency(flavour)?;
        Ok(reference)
    }

    /// Checks that the file was produced from these inputs by the pinned bb.
    fn check_origin(&self, circuit: &str, flavour: Flavour, inputs: &Inputs) -> Result<(), String> {
        let meta = &self.meta;
        ensure_eq(meta.circuit.as_str(), circuit, "meta.circuit")?;
        ensure_eq(meta.flavour.as_str(), bb_target(flavour), "meta.flavour")?;
        let pinned = pinned_bb_version();
        if meta.bb_version != pinned {
            return Err(format!(
                "meta.bbVersion is {:?}, but noir-toolchain pins {pinned:?}: \
                 reference values were produced by another bb version",
                meta.bb_version
            ));
        }
        for (name, bytes, expected) in [
            ("proof", inputs.proof, meta.proof_sha256),
            ("vk", inputs.vk, meta.vk_sha256),
            (
                "publicInputs",
                inputs.public_inputs,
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
        Ok(())
    }

    /// Checks every count that depends on the circuit.
    fn check_lengths(&self, flavour: Flavour, inputs: &Inputs) -> Result<(), String> {
        let log_n = self.meta.log_n;
        if log_n > CONST_PROOF_SIZE_LOG_N {
            return Err(format!(
                "meta.logN is {log_n}, above CONST_PROOF_SIZE_LOG_N = {CONST_PROOF_SIZE_LOG_N}"
            ));
        }
        ensure_eq(
            self.meta.num_public_inputs,
            inputs.public_inputs.len() / FIELD_ELEMENT_SIZE + PAIRING_POINTS_SIZE,
            "meta.numPublicInputs",
        )?;
        let msm_size = flavour.msm_size(log_n);
        let (c, s, o) = (&self.challenges, &self.sumcheck, &self.shplemini);
        for (name, len, expected) in [
            ("the proof", inputs.proof.len(), flavour.proof_bytes(log_n)),
            ("challenges.gateChallenges", c.gate_challenges.len(), log_n),
            (
                "challenges.sumCheckUChallenges",
                c.sum_check_u_challenges.len(),
                log_n,
            ),
            ("sumcheck.roundTargets", s.round_targets.len(), log_n + 1),
            (
                "shplemini.powersOfEvaluationChallenge",
                o.powers_of_evaluation_challenge.len(),
                log_n,
            ),
            (
                "shplemini.foldPosEvaluations",
                o.fold_pos_evaluations.len(),
                log_n,
            ),
            ("shplemini.scalars", o.scalars.len(), msm_size),
            ("shplemini.commitments", o.commitments.len(), msm_size),
        ] {
            ensure_eq(len, expected, &format!("length of {name}"))?;
        }
        Ok(())
    }

    /// Checks which optional values are present, and the final round target.
    fn check_consistency(&self, flavour: Flavour) -> Result<(), String> {
        let (c, s, o) = (&self.challenges, &self.sumcheck, &self.shplemini);
        let zk = flavour.is_zk();
        for (name, present) in [
            ("challenges.libraChallenge", c.libra_challenge.is_some()),
            (
                "sumcheck.rowDisablingProduct",
                s.row_disabling_product.is_some(),
            ),
            (
                "sumcheck.maskedRelationSum",
                s.masked_relation_sum.is_some(),
            ),
            ("shplemini.denominators", o.denominators.is_some()),
            ("shplemini.batchingScalars", o.batching_scalars.is_some()),
            ("shplemini.consistency", o.consistency.is_some()),
        ] {
            if present != zk {
                let file = if zk { "ZK" } else { "non-ZK" };
                let verb = if present {
                    "is present in"
                } else {
                    "is missing from"
                };
                return Err(format!("{name} {verb} a {file} file"));
            }
        }
        if o.fold.is_some() == o.pairing_points_default {
            return Err(
                "shplemini.fold must be present exactly when pairingPointsDefault is false".into(),
            );
        }
        // The presence check above makes `masked_relation_sum` Some exactly for ZK.
        let relation_sum = s.masked_relation_sum.unwrap_or(s.grand_honk_relation_sum);
        if s.round_targets.last() != Some(&relation_sum) {
            return Err("the last of sumcheck.roundTargets is not the relation sum".into());
        }
        Ok(())
    }
}

fn ensure_eq<T: PartialEq + Debug>(actual: T, expected: T, what: &str) -> Result<(), String> {
    if actual == expected {
        Ok(())
    } else {
        Err(format!("{what}: expected {expected:?}, found {actual:?}"))
    }
}

/// The name bb uses for the verifier target of a flavour, which is what
/// `meta.flavour` records.
fn bb_target(flavour: Flavour) -> &'static str {
    match flavour {
        Flavour::NonZk => "evm-no-zk",
        Flavour::Zk => "evm",
    }
}

/// `BB_VERSION` from `noir-toolchain`, the one place the bb version is pinned.
fn pinned_bb_version() -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../noir-toolchain");
    let text = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    text.lines()
        .find_map(|line| line.strip_prefix("BB_VERSION="))
        .expect("noir-toolchain has no BB_VERSION line")
        .trim()
        .to_owned()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{file_stem, fixtures_dir};
    use serde_json::{json, Value};

    const CIRCUIT: &str = "simple_circuit";

    /// The files of a fixture before they are checked, so that a test can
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
            let dir = fixtures_dir(CIRCUIT);
            let read = |file: &str| fs::read(dir.join(file)).unwrap();
            let stem = file_stem(flavour);
            Self {
                flavour,
                proof: read(&format!("{stem}.proof")),
                vk: read("vk"),
                public_inputs: read("public_inputs"),
                json: serde_json::from_slice(&read(&format!("{stem}.reference.json"))).unwrap(),
            }
        }

        fn try_parse_as(&self, flavour: Flavour) -> Result<Reference, String> {
            let inputs = Inputs {
                proof: &self.proof,
                vk: &self.vk,
                public_inputs: &self.public_inputs,
            };
            Reference::try_parse(
                CIRCUIT,
                flavour,
                &inputs,
                &serde_json::to_vec(&self.json).unwrap(),
            )
        }

        fn error(&self) -> String {
            self.try_parse_as(self.flavour).unwrap_err()
        }
    }

    /// An edit to the JSON of a committed file, and the error it must cause.
    type Case = (Flavour, fn(&mut Value), &'static str);

    fn run(cases: &[Case]) {
        for (i, &(flavour, edit, expected)) in cases.iter().enumerate() {
            let mut parts = Parts::of_simple_circuit(flavour);
            edit(&mut parts.json);
            let error = parts.error();
            assert!(
                error.contains(expected),
                "case {i}: expected an error with {expected:?}, got {error:?}"
            );
        }
    }

    fn at<'a>(json: &'a mut Value, pointer: &str) -> &'a mut Value {
        json.pointer_mut(pointer)
            .unwrap_or_else(|| panic!("no {pointer}"))
    }

    fn remove(json: &mut Value, pointer: &str) {
        let (parent, key) = pointer.rsplit_once('/').unwrap();
        at(json, parent)
            .as_object_mut()
            .unwrap()
            .remove(key)
            .unwrap();
    }

    fn insert(json: &mut Value, pointer: &str, value: Value) {
        let (parent, key) = pointer.rsplit_once('/').unwrap();
        at(json, parent)
            .as_object_mut()
            .unwrap()
            .insert(key.to_owned(), value);
    }

    fn pop(json: &mut Value, pointer: &str) {
        at(json, pointer).as_array_mut().unwrap().pop().unwrap();
    }

    fn word(byte: &str) -> Value {
        json!(format!("0x{}", byte.repeat(32)))
    }

    fn point() -> Value {
        json!(format!("0x{}", "00".repeat(64)))
    }

    /// Values that exist in a ZK file only.
    const ZK_ONLY: [&str; 6] = [
        "/challenges/libraChallenge",
        "/sumcheck/rowDisablingProduct",
        "/sumcheck/maskedRelationSum",
        "/shplemini/denominators",
        "/shplemini/batchingScalars",
        "/shplemini/consistency",
    ];

    /// Errors that deserialisation reports, with the line and column.
    #[test]
    fn rejects_a_file_of_another_shape() {
        use Flavour::{NonZk, Zk};
        let cases: [Case; 13] = [
            (
                NonZk,
                |j| {
                    at(j, "/challenges/alphas")
                        .as_array_mut()
                        .unwrap()
                        .push(word("00"))
                },
                "trailing characters",
            ),
            (
                Zk,
                |j| insert(j, "/challenges/extra", word("00")),
                "unknown field `extra`",
            ),
            (
                NonZk,
                |j| insert(j, "/extra", json!(1)),
                "unknown field `extra`",
            ),
            (Zk, |j| remove(j, "/challenges/eta"), "missing field `eta`"),
            (NonZk, |j| remove(j, "/meta/logN"), "missing field `logN`"),
            (
                Zk,
                |j| pop(j, "/challenges/alphas"),
                "invalid length 29, expected an array of length 30",
            ),
            (
                Zk,
                |j| pop(j, "/sumcheck/subrelations"),
                "invalid length 30, expected an array of length 31",
            ),
            (
                Zk,
                |j| pop(j, "/shplemini/denominators"),
                "invalid length 4, expected an array of length 5",
            ),
            (
                Zk,
                |j| *at(j, "/challenges/eta") = word("zz"),
                "is not 0x and 64 hex digits",
            ),
            (
                NonZk,
                |j| *at(j, "/challenges/eta") = json!("00".repeat(32)),
                "is not 0x and 64 hex digits",
            ),
            (
                NonZk,
                |j| *at(j, "/challenges/eta") = word("0"),
                "is not 0x and 64 hex digits",
            ),
            (
                NonZk,
                |j| *at(j, "/shplemini/P0") = word("00"),
                "is not 0x and 128 hex digits",
            ),
            (NonZk, |j| *at(j, "/meta/logN") = json!("5"), "invalid type"),
        ];
        run(&cases);
        let mut parts = Parts::of_simple_circuit(Zk);
        remove(&mut parts.json, "/challenges/eta");
        assert!(parts.error().contains(" at line 1 column "));
    }

    #[test]
    fn rejects_lengths_that_do_not_match_log_n() {
        use Flavour::{NonZk, Zk};
        let cases: [Case; 9] = [
            (
                Zk,
                |j| *at(j, "/meta/numPublicInputs") = json!(8),
                "meta.numPublicInputs: expected 9, found 8",
            ),
            (
                Zk,
                |j| *at(j, "/meta/logN") = json!(6),
                "length of the proof",
            ),
            (
                NonZk,
                |j| *at(j, "/meta/logN") = json!(26),
                "above CONST_PROOF_SIZE_LOG_N",
            ),
            (
                NonZk,
                |j| pop(j, "/challenges/gateChallenges"),
                "length of challenges.gateChallenges",
            ),
            (
                Zk,
                |j| pop(j, "/sumcheck/roundTargets"),
                "length of sumcheck.roundTargets",
            ),
            (
                Zk,
                |j| pop(j, "/shplemini/foldPosEvaluations"),
                "length of shplemini.foldPosEvaluations: expected 5, found 4",
            ),
            (
                Zk,
                |j| pop(j, "/shplemini/scalars"),
                "length of shplemini.scalars",
            ),
            (
                NonZk,
                |j| pop(j, "/shplemini/scalars"),
                "length of shplemini.scalars",
            ),
            (
                NonZk,
                |j| pop(j, "/shplemini/commitments"),
                "length of shplemini.commitments",
            ),
        ];
        run(&cases);
    }

    #[test]
    fn accepts_null_for_an_absent_value() {
        let mut parts = Parts::of_simple_circuit(Flavour::NonZk);
        for pointer in ZK_ONLY.iter().chain(&["/shplemini/fold"]) {
            insert(&mut parts.json, pointer, Value::Null);
        }
        parts.try_parse_as(Flavour::NonZk).unwrap();
    }

    #[test]
    fn rejects_a_zk_value_missing_from_a_zk_file() {
        for pointer in ZK_ONLY {
            let mut parts = Parts::of_simple_circuit(Flavour::Zk);
            remove(&mut parts.json, pointer);
            let error = parts.error();
            assert!(
                error.contains("is missing from a ZK file"),
                "{pointer}: {error}"
            );
        }
    }

    #[test]
    fn rejects_a_zk_value_in_a_non_zk_file() {
        let zk = Parts::of_simple_circuit(Flavour::Zk).json;
        for pointer in ZK_ONLY {
            let mut parts = Parts::of_simple_circuit(Flavour::NonZk);
            insert(
                &mut parts.json,
                pointer,
                zk.pointer(pointer).unwrap().clone(),
            );
            let error = parts.error();
            assert!(
                error.contains("is present in a non-ZK file"),
                "{pointer}: {error}"
            );
        }
    }

    #[test]
    fn rejects_inconsistent_values() {
        use Flavour::{NonZk, Zk};
        let fold = |j: &mut Value| {
            let p = point();
            let fold = json!({
                "P0BeforeFold": p, "P1BeforeFold": p, "P0Other": p, "P1Other": p,
                "recursionSeparator": word("00"),
            });
            insert(j, "/shplemini/fold", fold);
        };
        let cases: [Case; 6] = [
            (
                Zk,
                |j| *at(j, "/sumcheck/roundTargets/5") = word("00"),
                "the last of sumcheck.roundTargets is not the relation sum",
            ),
            (
                NonZk,
                |j| *at(j, "/sumcheck/grandHonkRelationSum") = word("00"),
                "the last of sumcheck.roundTargets is not the relation sum",
            ),
            (NonZk, fold, "shplemini.fold must be present exactly"),
            (
                NonZk,
                |j| *at(j, "/shplemini/pairingPointsDefault") = json!(false),
                "shplemini.fold must be present exactly",
            ),
            (
                Zk,
                |j| *at(j, "/meta/circuit") = json!("fib_chain"),
                "meta.circuit",
            ),
            (
                NonZk,
                |j| *at(j, "/meta/bbVersion") = json!("0.87.0"),
                "produced by another bb version",
            ),
        ];
        run(&cases);
    }

    #[test]
    fn rejects_another_flavour() {
        let error = Parts::of_simple_circuit(Flavour::Zk)
            .try_parse_as(Flavour::NonZk)
            .unwrap_err();
        assert!(error.starts_with("meta.flavour"), "{error}");
    }

    #[test]
    fn rejects_other_inputs() {
        type Damage = fn(&mut Parts);
        let edits: [(Damage, &str); 3] = [
            (|p| p.proof[0] ^= 1, "not produced from this proof"),
            (|p| p.vk[0] ^= 1, "not produced from this vk"),
            (
                |p| p.public_inputs[0] ^= 1,
                "not produced from this publicInputs",
            ),
        ];
        for (edit, expected) in edits {
            let mut parts = Parts::of_simple_circuit(Flavour::Zk);
            edit(&mut parts);
            let error = parts.error();
            assert!(error.contains(expected), "{error}");
        }
    }

    #[test]
    #[should_panic(expected = "simple_circuit Zk reference values: meta.proofSha256")]
    fn parse_panics_with_the_reason() {
        let mut parts = Parts::of_simple_circuit(Flavour::Zk);
        parts.proof[0] ^= 1;
        let inputs = Inputs {
            proof: &parts.proof,
            vk: &parts.vk,
            public_inputs: &parts.public_inputs,
        };
        Reference::parse(
            CIRCUIT,
            Flavour::Zk,
            &inputs,
            &serde_json::to_vec(&parts.json).unwrap(),
        );
    }
}
