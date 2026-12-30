//! Proofs made by `tools/proof-corpus`, which are not committed.

use soroban_sdk::Bytes;
use ultrahonk_soroban_verifier::UltraHonkVerifier;
use ultrahonk_test_utils::{
    corpus::{proof_groups, read},
    test_env,
};

/// Verifies the proofs in `PROOF_CORPUS` with one verifier per key and flavour.
/// Compares the proof paths found on disk with those in the manifest.
/// Use `generate.py check` to verify file checksums.
///
/// A relative path starts at the repository root. See `tools/proof-corpus/README.md`.
#[test]
#[ignore = "needs PROOF_CORPUS, a set made by tools/proof-corpus"]
fn every_generated_proof_verifies() {
    let mut count = 0;
    let mut failures = vec![];
    for group in proof_groups() {
        let env = test_env();
        let vk = Bytes::from_slice(&env, &read(&group.circuit.join("vk")));
        let verifier = UltraHonkVerifier::new(&env, group.flavour, &vk).unwrap();
        for path in group.proofs {
            let proof = Bytes::from_slice(&env, &read(&path));
            let public_inputs =
                Bytes::from_slice(&env, &read(&path.with_file_name("public_inputs")));
            if let Err(e) = verifier.verify(&proof, &public_inputs) {
                failures.push(format!("{}: {e:?}", path.display()));
            }
            count += 1;
        }
    }
    assert!(failures.is_empty(), "rejected:\n{}", failures.join("\n"));
    println!("{count} proofs verified");
}
