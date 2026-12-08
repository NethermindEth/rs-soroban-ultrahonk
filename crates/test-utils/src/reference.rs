//! The values bb's own verifier computes while it verifies one proof.
//!
//! `circuits/<name>/fixtures/` holds a `<flavour>.reference.json` next to
//! each committed proof. `tools/bb-reference` writes it from the Solidity
//! verifier bb generates, and `circuits/scripts/build_all.sh` runs the tool
//! for every circuit, so CI notices a file that no longer matches its proof.
//!
//! A [`Reference`] exists only inside a [`crate::Fixture`], which loads it
//! together with the proof it was computed from. The types below fix the
//! file's shape: every name is known, a missing or unknown field is an error,
//! and the arrays whose length does not depend on the circuit have the length
//! of the verifier's own constant. Loading then checks what a type cannot:
//!
//! - the file was produced from this proof, key and public inputs, by their
//!   SHA-256 in `meta`, and for this circuit and flavour;
//! - it was produced by the bb version pinned in `noir-toolchain`;
//! - the arrays that grow with the circuit have the lengths `meta.logN` and
//!   [`Flavour`] give them;
//! - the ZK-only values are present exactly in a ZK file;
//! - the last sumcheck round target is the relation sum.
//!
//! The length checks work in both directions. They reject a damaged file, and
//! they fail when a constant in `ultrahonk_soroban_verifier` disagrees with
//! what bb produced.
//!
//! Field names are the ones bb's Solidity verifier uses, in snake case. A
//! [`Word`] is a big-endian field element, and a [`Point`] is x, then y.

use serde::{de::Error as _, Deserialize, Deserializer};
use sha2::{Digest, Sha256};
use std::{fmt::Debug, fs, path::PathBuf};
use ultrahonk_soroban_verifier::{
    types::{CONST_PROOF_SIZE_LOG_N, NUMBER_OF_ALPHAS, NUMBER_OF_SUBRELATIONS},
    Flavour,
};

/// A field element, big-endian.
pub type Word = [u8; 32];
/// A G1 point: x, then y, each big-endian.
pub type Point = [u8; 64];

/// Openings of the Libra polynomials that the ZK opening check batches.
///
/// BB: `NUM_SMALL_IPA_OPENING_CLAIMS` in `honk_zk_contract.hpp`. The verifier
/// crate has no constant for it yet.
pub const NUM_SMALL_IPA_OPENING_CLAIMS: usize = 5;

/// bb's reference values for one proof. Built only by [`crate::Fixture::load`].
#[derive(Debug)]
#[non_exhaustive]
pub struct Reference {
    pub meta: Meta,
    pub challenges: Challenges,
    pub public_inputs_delta: Word,
    pub sumcheck: Sumcheck,
    pub shplemini: Shplemini,
}

/// The JSON file. Private, so that a [`Reference`] cannot skip the checks.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct File {
    meta: Meta,
    challenges: Challenges,
    #[serde(deserialize_with = "de_hex")]
    public_inputs_delta: Word,
    sumcheck: Sumcheck,
    shplemini: Shplemini,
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
    #[serde(deserialize_with = "de_hex")]
    pub vk_hash: Word,
    #[serde(deserialize_with = "de_hex")]
    pub proof_sha256: Word,
    #[serde(deserialize_with = "de_hex")]
    pub vk_sha256: Word,
    #[serde(deserialize_with = "de_hex")]
    pub public_inputs_sha256: Word,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Challenges {
    #[serde(deserialize_with = "de_hex")]
    pub eta: Word,
    #[serde(deserialize_with = "de_hex")]
    pub rom_logup_gamma: Word,
    #[serde(deserialize_with = "de_hex")]
    pub beta: Word,
    #[serde(deserialize_with = "de_hex")]
    pub gamma: Word,
    #[serde(deserialize_with = "de_hex")]
    pub alphas: [Word; NUMBER_OF_ALPHAS],
    /// `logN` entries.
    #[serde(deserialize_with = "de_hex")]
    pub gate_challenges: Vec<Word>,
    /// `logN` entries.
    #[serde(deserialize_with = "de_hex")]
    pub sum_check_u_challenges: Vec<Word>,
    #[serde(deserialize_with = "de_hex")]
    pub rho: Word,
    #[serde(deserialize_with = "de_hex")]
    pub gemini_r: Word,
    #[serde(deserialize_with = "de_hex")]
    pub shplonk_nu: Word,
    #[serde(deserialize_with = "de_hex")]
    pub shplonk_z: Word,
    /// ZK only.
    #[serde(default, deserialize_with = "de_hex")]
    pub libra_challenge: Option<Word>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Sumcheck {
    /// `logN + 1` entries: one per round, then the relation sum.
    #[serde(deserialize_with = "de_hex")]
    pub round_targets: Vec<Word>,
    #[serde(deserialize_with = "de_hex")]
    pub pow_partial_evaluation: Word,
    #[serde(deserialize_with = "de_hex")]
    pub subrelations: [Word; NUMBER_OF_SUBRELATIONS],
    #[serde(deserialize_with = "de_hex")]
    pub grand_honk_relation_sum: Word,
    /// ZK only.
    #[serde(default, deserialize_with = "de_hex")]
    pub row_disabling_product: Option<Word>,
    /// ZK only.
    #[serde(default, deserialize_with = "de_hex")]
    pub masked_relation_sum: Option<Word>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Shplemini {
    /// `logN` entries.
    #[serde(deserialize_with = "de_hex")]
    pub powers_of_evaluation_challenge: Vec<Word>,
    #[serde(deserialize_with = "de_hex")]
    pub unshifted_scalar: Word,
    #[serde(deserialize_with = "de_hex")]
    pub shifted_scalar: Word,
    #[serde(deserialize_with = "de_hex")]
    pub batched_evaluation: Word,
    /// `logN` entries.
    #[serde(deserialize_with = "de_hex")]
    pub fold_pos_evaluations: Vec<Word>,
    #[serde(deserialize_with = "de_hex")]
    pub constant_term_accumulator: Word,
    /// `Flavour::msm_size(logN)` entries.
    #[serde(deserialize_with = "de_hex")]
    pub scalars: Vec<Word>,
    /// `commitments[i]` is the point `scalars[i]` multiplies.
    #[serde(deserialize_with = "de_hex")]
    pub commitments: Vec<Point>,
    pub pairing_points_default: bool,
    /// Present exactly when `pairing_points_default` is false.
    pub fold: Option<Fold>,
    #[serde(rename = "P0", deserialize_with = "de_hex")]
    pub p0: Point,
    #[serde(rename = "P1", deserialize_with = "de_hex")]
    pub p1: Point,
    /// ZK only.
    #[serde(default, deserialize_with = "de_hex")]
    pub denominators: Option<[Word; NUM_SMALL_IPA_OPENING_CLAIMS]>,
    /// ZK only.
    #[serde(default, deserialize_with = "de_hex")]
    pub batching_scalars: Option<[Word; NUM_SMALL_IPA_OPENING_CLAIMS]>,
    /// ZK only.
    pub consistency: Option<Consistency>,
}

/// The proof's own pairing points, and how they fold into `P0` and `P1`.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fold {
    #[serde(rename = "P0BeforeFold", deserialize_with = "de_hex")]
    pub p0_before_fold: Point,
    #[serde(rename = "P1BeforeFold", deserialize_with = "de_hex")]
    pub p1_before_fold: Point,
    #[serde(rename = "P0Other", deserialize_with = "de_hex")]
    pub p0_other: Point,
    #[serde(rename = "P1Other", deserialize_with = "de_hex")]
    pub p1_other: Point,
    #[serde(rename = "recursionSeparator", deserialize_with = "de_hex")]
    pub recursion_separator: Word,
}

/// What bb's `checkEvalsConsistency` computes before it compares.
#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Consistency {
    #[serde(deserialize_with = "de_hex")]
    pub vanishing_poly_eval: Word,
    #[serde(deserialize_with = "de_hex")]
    pub challenge_poly_eval: Word,
    #[serde(deserialize_with = "de_hex")]
    pub lagrange_first: Word,
    #[serde(deserialize_with = "de_hex")]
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
        let file: File = serde_json::from_slice(json).map_err(|e| e.to_string())?;
        let reference = Self {
            meta: file.meta,
            challenges: file.challenges,
            public_inputs_delta: file.public_inputs_delta,
            sumcheck: file.sumcheck,
            shplemini: file.shplemini,
        };
        reference.check_origin(circuit, flavour, inputs)?;
        reference.check_lengths(flavour, inputs.proof.len())?;
        reference.check_flavour_values(flavour)?;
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
            let actual: Word = Sha256::digest(bytes).into();
            if actual != expected {
                return Err(format!(
                    "meta.{name}Sha256: reference values were not produced from this {name}"
                ));
            }
        }
        Ok(())
    }

    /// Checks every length that grows with the circuit.
    fn check_lengths(&self, flavour: Flavour, proof_len: usize) -> Result<(), String> {
        let log_n = self.meta.log_n;
        if log_n > CONST_PROOF_SIZE_LOG_N {
            return Err(format!(
                "meta.logN is {log_n}, above CONST_PROOF_SIZE_LOG_N = {CONST_PROOF_SIZE_LOG_N}"
            ));
        }
        let msm_size = flavour.msm_size(log_n);
        let (c, s, o) = (&self.challenges, &self.sumcheck, &self.shplemini);
        for (name, len, expected) in [
            ("the proof", proof_len, flavour.proof_bytes(log_n)),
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
    fn check_flavour_values(&self, flavour: Flavour) -> Result<(), String> {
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
    bb_version_in(&text)
        .unwrap_or_else(|| panic!("{}: no BB_VERSION line", path.display()))
        .to_owned()
}

/// The value of the first `BB_VERSION=` line, without surrounding whitespace,
/// `\r` or one pair of matching quotes.
fn bb_version_in(text: &str) -> Option<&str> {
    let value = text
        .lines()
        .find_map(|line| line.trim().strip_prefix("BB_VERSION="))?
        .trim();
    let unquoted = ['"', '\'']
        .into_iter()
        .find_map(|q| value.strip_prefix(q).and_then(|rest| rest.strip_suffix(q)));
    Some(unquoted.unwrap_or(value))
}

fn de_hex<'de, D: Deserializer<'de>, T: Hex>(d: D) -> Result<T, D::Error> {
    T::de(d)
}

/// A value written as `0x` hex strings: a byte array, or a container of them.
trait Hex: Sized {
    fn de<'de, D: Deserializer<'de>>(d: D) -> Result<Self, D::Error>;
}

/// Wraps a [`Hex`] value so that it can sit inside a serde container.
struct HexItem<T>(T);

impl<'de, T: Hex> Deserialize<'de> for HexItem<T> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        T::de(d).map(HexItem)
    }
}

/// `0x` followed by exactly `2 * N` hex digits.
impl<const N: usize> Hex for [u8; N] {
    fn de<'de, D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let s = String::deserialize(d)?;
        let mut out = [0; N];
        s.strip_prefix("0x")
            .and_then(|digits| hex::decode_to_slice(digits, &mut out).ok())
            .ok_or_else(|| D::Error::custom(format!("{s:?} is not 0x and {} hex digits", 2 * N)))?;
        Ok(out)
    }
}

impl<T: Hex> Hex for Vec<T> {
    fn de<'de, D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Ok(Vec::<HexItem<T>>::deserialize(d)?
            .into_iter()
            .map(|item| item.0)
            .collect())
    }
}

/// Exactly `M` entries.
impl<T: Hex, const M: usize> Hex for [T; M] {
    fn de<'de, D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let entries = Vec::<T>::de(d)?;
        let len = entries.len();
        entries
            .try_into()
            .map_err(|_| D::Error::invalid_length(len, &format!("{M} entries").as_str()))
    }
}

impl<T: Hex> Hex for Option<T> {
    fn de<'de, D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Ok(Option::<HexItem<T>>::deserialize(d)?.map(|item| item.0))
    }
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

    #[test]
    fn committed_files_parse() {
        for flavour in [Flavour::NonZk, Flavour::Zk] {
            let reference = Parts::of_simple_circuit(flavour)
                .try_parse_as(flavour)
                .unwrap();
            assert_eq!(reference.meta.log_n, 5);
        }
    }

    /// Errors that deserialisation reports, with the line and column.
    #[test]
    fn rejects_a_file_of_another_shape() {
        use Flavour::{NonZk, Zk};
        let cases: [Case; 12] = [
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
                "invalid length 29, expected 30 entries",
            ),
            (
                Zk,
                |j| pop(j, "/sumcheck/subrelations"),
                "invalid length 30, expected 31 entries",
            ),
            (
                Zk,
                |j| pop(j, "/shplemini/denominators"),
                "invalid length 4, expected 5 entries",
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
        let cases: [Case; 8] = [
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

    #[test]
    fn reads_bb_version_in_every_form_bash_sources() {
        for text in [
            "BB_VERSION=6.1.0\n",
            "BB_VERSION=\"6.1.0\"\n",
            "BB_VERSION='6.1.0'\n",
            "# comment\r\nBB_VERSION=6.1.0\r\nX=1\r\n",
            "BB_VERSION=\"6.1.0\"\r\n",
            "  BB_VERSION= 6.1.0  \n",
            "NOIR_VERSION=1.0.0\nBB_VERSION=6.1.0",
        ] {
            assert_eq!(bb_version_in(text), Some("6.1.0"), "{text:?}");
        }
        assert_eq!(bb_version_in("# BB_VERSION=6.1.0\n"), None);
        assert_eq!(bb_version_in("NOIR_VERSION=1.0.0\n"), None);
    }
}
