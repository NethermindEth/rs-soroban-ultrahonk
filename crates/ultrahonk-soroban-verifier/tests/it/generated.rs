//! Proofs made by `tools/proof-corpus`, which are not committed.

use serde_json::Value;
use soroban_sdk::Bytes;
use std::{
    collections::BTreeSet,
    env, fs,
    path::{Path, PathBuf},
};
use ultrahonk_soroban_verifier::{Flavour, UltraHonkVerifier};
use ultrahonk_test_utils::test_env;

/// The directories in `dir`, sorted.
fn subdirs(dir: &Path) -> Vec<PathBuf> {
    let mut dirs: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.is_dir())
        .collect();
    dirs.sort();
    dirs
}

fn read(path: &Path) -> Vec<u8> {
    fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// The proofs the set's manifest lists, as paths relative to `set`. The
/// generator writes the manifest last, so an interrupted run has none.
fn listed_proofs(set: &Path) -> BTreeSet<PathBuf> {
    let manifest: Value = serde_json::from_slice(&read(&set.join("manifest.json"))).unwrap();
    manifest["sha256"]
        .as_object()
        .expect("manifest.json has no sha256 object")
        .keys()
        .filter(|path| path.ends_with(".proof"))
        .map(PathBuf::from)
        .collect()
}

/// Verifies the proofs in `PROOF_CORPUS` with one verifier per key and flavour.
/// Compares the proof paths found on disk with those in the manifest.
/// Use `generate.py check` to verify file checksums.
///
/// A relative path starts at the repository root. See `tools/proof-corpus/README.md`.
#[test]
#[ignore = "needs PROOF_CORPUS, a set made by tools/proof-corpus"]
fn every_generated_proof_verifies() {
    let set = env::var_os("PROOF_CORPUS").expect("PROOF_CORPUS is not set");
    let set = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(set);
    let listed = listed_proofs(&set);
    assert!(!listed.is_empty(), "{} lists no proofs", set.display());

    let mut found = BTreeSet::new();
    let mut failures = vec![];
    for circuit in subdirs(&set) {
        let vk = read(&circuit.join("vk"));
        for (flavour, file) in [(Flavour::NonZk, "non_zk.proof"), (Flavour::Zk, "zk.proof")] {
            let env = test_env();
            let verifier =
                UltraHonkVerifier::new(&env, flavour, &Bytes::from_slice(&env, &vk)).unwrap();
            for case in subdirs(&circuit) {
                let path = case.join(file);
                // A set can hold one flavour only. The manifest tells whether this one should
                // be here.
                if !path.exists() {
                    continue;
                }
                let proof = Bytes::from_slice(&env, &read(&path));
                let public_inputs = Bytes::from_slice(&env, &read(&case.join("public_inputs")));
                match verifier.verify(&proof, &public_inputs) {
                    Ok(()) => {}
                    Err(e) => failures.push(format!("{}: {e:?}", path.display())),
                }
                found.insert(path.strip_prefix(&set).unwrap().to_owned());
            }
        }
    }
    assert!(failures.is_empty(), "rejected:\n{}", failures.join("\n"));
    let missing: Vec<_> = listed.difference(&found).collect();
    let unlisted: Vec<_> = found.difference(&listed).collect();
    assert!(
        missing.is_empty() && unlisted.is_empty(),
        "{} does not match its manifest\nmissing: {missing:#?}\nnot listed: {unlisted:#?}",
        set.display()
    );
    println!("{} proofs verified", found.len());
}
