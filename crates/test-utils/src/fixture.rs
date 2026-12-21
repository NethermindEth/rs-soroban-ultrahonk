//! [`Fixture`]: a circuit's committed proof, key, public inputs and reference values.

use crate::{BbValues, Flavour};
use soroban_sdk::{Bytes, Env};
use std::{fs, path::PathBuf};

/// The circuit `load_default` loads. Tests rely on its shape: `log_n` 5, one
/// public input besides the 8 pairing-point limbs, and no pairing points to
/// fold.
pub const DEFAULT_CIRCUIT: &str = "simple_circuit";

/// The only circuit whose proof carries pairing points to fold.
pub const RECURSIVE_CIRCUIT: &str = "recursive";

/// One committed proof of a circuit, the inputs it verifies against, and the
/// values bb's own verifier computes for it.
pub struct Fixture {
    /// Binary proof for the selected flavour.
    pub proof: Vec<u8>,
    /// Binary verification key shared by both flavours of this circuit.
    pub vk: Vec<u8>,
    /// Circuit inputs in order, each encoded as a 32-byte big-endian field element.
    pub public_inputs: Vec<u8>,
    /// bb's reference values for `proof`.
    pub bb_values: BbValues,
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
    /// to the proof; see [`BbValues`] for what is checked.
    pub fn load(name: &str, flavour: Flavour) -> Self {
        let dir = fixtures_dir(name);
        let read = |file: &str| {
            fs::read(dir.join(file)).unwrap_or_else(|e| panic!("{}/{file}: {e}", dir.display()))
        };
        let stem = file_stem(flavour);
        let proof = read(&format!("{stem}.proof"));
        let vk = read("vk");
        let public_inputs = read("public_inputs");
        let bb_values = BbValues::parse(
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
            bb_values,
        }
    }

    /// Loads the fixture of [`DEFAULT_CIRCUIT`].
    pub fn load_default(flavour: Flavour) -> Self {
        Self::load(DEFAULT_CIRCUIT, flavour)
    }

    /// The key of [`DEFAULT_CIRCUIT`], from its non-ZK fixture.
    pub fn default_vk() -> Vec<u8> {
        Self::load_default(Flavour::NonZk).vk
    }

    /// Consume the fixture and return `(proof, vk, public_inputs)` as
    /// Soroban byte strings in `env`.
    pub fn into_bytes(self, env: &Env) -> (Bytes, Bytes, Bytes) {
        (
            Bytes::from_slice(env, &self.proof),
            Bytes::from_slice(env, &self.vk),
            Bytes::from_slice(env, &self.public_inputs),
        )
    }
}

/// The number of circuits in `circuits/`. Update it when you add or remove one.
const CIRCUIT_COUNT: usize = 10;

/// Returns every directory in `circuits/` that holds a circuit, sorted.
///
/// Panics if their number is not `CIRCUIT_COUNT`.
pub fn circuits() -> Vec<String> {
    let mut names: Vec<String> = fs::read_dir(circuits_dir())
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.join("Nargo.toml").is_file())
        .map(|path| path.file_name().unwrap().to_str().unwrap().to_owned())
        .collect();
    names.sort();
    assert_eq!(
        names.len(),
        CIRCUIT_COUNT,
        "circuits/ holds {names:?}; if that is right, update CIRCUIT_COUNT in {}",
        file!()
    );
    names
}

fn circuits_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../circuits")
}

pub(crate) fn fixtures_dir(name: &str) -> PathBuf {
    circuits_dir().join(name).join("fixtures")
}

/// The name `build_all.sh` gives the files of a flavour, as in `zk.proof`.
pub(crate) fn file_stem(flavour: Flavour) -> &'static str {
    match flavour {
        Flavour::NonZk => "non_zk",
        Flavour::Zk => "zk",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_circuit_loads_in_both_flavours() {
        for name in circuits() {
            for flavour in Flavour::all() {
                Fixture::load(&name, flavour);
            }
        }
    }

    /// simple_circuit verifies no other proof, so there is nothing to fold.
    #[test]
    fn simple_circuit_carries_no_pairing_points() {
        for flavour in Flavour::all() {
            let f = Fixture::load("simple_circuit", flavour);
            assert!(f.bb_values.flag("shplemini.pairingPointsDefault"));
            assert!(!f.bb_values.has("shplemini.fold"));
        }
    }

    /// recursive verifies a simple_circuit proof, so its pairing points need folding.
    #[test]
    fn recursive_carries_pairing_points() {
        for flavour in Flavour::all() {
            let f = Fixture::load(RECURSIVE_CIRCUIT, flavour);
            assert!(!f.bb_values.flag("shplemini.pairingPointsDefault"));
            assert!(f.bb_values.has("shplemini.fold"));
        }
    }
}
