//! `verify` end to end: every committed proof is accepted, and a proof checked
//! with another key or with a changed public input fails sumcheck.

use ruint::aliases::U256;
use soroban_sdk::{IntoVal, TryFromVal, Val};
use std::{fs, path::Path};
use ultrahonk_soroban_verifier::{BatchItem, Flavour, UltraHonkVerifier, VerifyError};
use ultrahonk_test_utils::{circuits, with_word, word_at, Harness, BN254_FR_MODULUS as R, WORD};

#[test]
fn every_committed_proof_verifies() {
    for name in &circuits() {
        for flavour in Flavour::all() {
            let harness = Harness::of(name, flavour);
            assert_eq!(
                harness.verify(&harness.fixture.proof, &harness.fixture.public_inputs),
                Ok(()),
                "{name} {flavour:?}"
            );
        }
    }
}

#[test]
fn a_reloaded_verifier_equals_the_original_and_gives_the_same_results() {
    for name in &circuits() {
        for flavour in Flavour::all() {
            let mut harness = Harness::of(name, flavour);
            let stored: Val = harness.verifier.into_val(&harness.env);
            let loaded = UltraHonkVerifier::try_from_val(&harness.env, &stored).unwrap();
            assert_eq!(loaded.flavour(), flavour, "{name}");
            let vk = harness.bytes(&harness.fixture.vk);
            assert_eq!(loaded.vk_bytes(), vk, "{name}");
            assert_eq!(loaded.vk_hash(), harness.verifier.vk_hash(), "{name}");
            harness.verifier = loaded;
            assert_eq!(
                harness.verify(&harness.fixture.proof, &harness.fixture.public_inputs),
                Ok(()),
                "{name} {flavour:?}"
            );
            assert_eq!(
                harness.verify_proof(&harness.proof_with_changed_first_univariate()),
                VerifyError::SumcheckFailed,
                "{name} {flavour:?}"
            );
        }
    }
}

#[test]
fn the_tornado_e2e_proof_verifies() {
    let harness = Harness::of("tornado", Flavour::Zk);
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../circuits/tornado/fixtures/e2e");
    let read = |file: &str| fs::read(dir.join(file)).unwrap();
    assert_eq!(
        harness.verify(&read("zk.proof"), &read("public_inputs")),
        Ok(())
    );
}

#[test]
fn a_proof_checked_against_another_key_fails_sumcheck() {
    for flavour in Flavour::all() {
        let case = Harness::default(flavour);
        let other = Harness::of("fib_chain", flavour);
        assert_eq!(other.log_n(), case.log_n());
        // Word 1 of the key's header counts the public inputs.
        assert_eq!(word_at(&other.fixture.vk, 1), word_at(&case.fixture.vk, 1));
        assert_ne!(other.verifier.vk_hash(), case.verifier.vk_hash());
        assert_eq!(
            other.verify(&case.fixture.proof, &case.fixture.public_inputs),
            Err(VerifyError::SumcheckFailed),
            "{flavour:?}"
        );
    }
}

#[test]
fn a_changed_public_input_fails_sumcheck() {
    for name in ["simple_circuit", "many_pubs"] {
        for flavour in Flavour::all() {
            let harness = Harness::of(name, flavour);
            let inputs = &harness.fixture.public_inputs;
            let last = inputs.len() / WORD - 1;
            let changed = with_word(inputs, last, word_at(inputs, last).add_mod(U256::ONE, R));
            assert_ne!(&changed, inputs);
            // `verify` checks the inputs before sumcheck, so this error shows they fit the key.
            assert_eq!(
                harness.verify(&harness.fixture.proof, &changed),
                Err(VerifyError::SumcheckFailed),
                "{name} {flavour:?}"
            );
        }
    }
}

#[test]
fn verify_batch_checks_every_position() {
    for flavour in Flavour::all() {
        let harness = Harness::default(flavour);
        let valid = BatchItem {
            proof: harness.bytes(&harness.fixture.proof),
            public_inputs: harness.bytes(&harness.fixture.public_inputs),
        };
        let bad = BatchItem {
            proof: harness.bytes(&harness.proof_with_changed_first_univariate()),
            ..valid.clone()
        };
        let items = soroban_sdk::vec![&harness.env, valid.clone()];
        assert_eq!(harness.verifier.verify_batch(&items), Ok(()), "{flavour:?}");
        for n in [1, 3] {
            let mut batch =
                soroban_sdk::Vec::from_iter(&harness.env, std::iter::repeat_n(valid.clone(), n));
            for i in 0..batch.len() {
                batch.set(i, bad.clone());
                assert_eq!(
                    harness.verifier.verify_batch(&batch),
                    Err(VerifyError::SumcheckFailed),
                    "{flavour:?} at index {i} of {n}"
                );
                batch.set(i, valid.clone());
            }
        }
    }
}
