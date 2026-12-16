//! `verify` end to end: every committed proof is accepted, and a proof checked
//! with another key or with a changed public input fails sumcheck.

use ruint::aliases::U256;
use std::{fs, path::Path};
use ultrahonk_soroban_verifier::{Flavour, VerifyError};
use ultrahonk_test_utils::{circuits, with_word, word_at, Harness, BN254_FR_MODULUS as R, WORD};

const FLAVOURS: [Flavour; 2] = [Flavour::NonZk, Flavour::Zk];

#[test]
fn every_committed_proof_verifies() {
    let names = circuits();
    assert!(names.len() >= 10);
    for name in &names {
        for flavour in FLAVOURS {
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
fn the_tornado_e2e_proof_verifies() {
    let harness = Harness::of("tornado", Flavour::NonZk);
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../circuits/tornado/fixtures/e2e");
    let read = |file: &str| fs::read(dir.join(file)).unwrap();
    assert_eq!(
        harness.verify(&read("non_zk.proof"), &read("public_inputs")),
        Ok(())
    );
}

#[test]
fn a_proof_checked_against_another_key_fails_sumcheck() {
    for flavour in FLAVOURS {
        let case = Harness::of("simple_circuit", flavour);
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
        for flavour in FLAVOURS {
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
