//! `verify`'s checks of the public inputs.

use ruint::aliases::U256;
use soroban_sdk::Bytes;
use ultrahonk_soroban_verifier::{Flavour, VerifyError};
use ultrahonk_test_utils::{with_word, word_at, Harness, BN254_FR_MODULUS as R, WORD};

#[test]
fn verify_rejects_public_inputs_of_another_count() {
    for name in ["simple_circuit", "many_pubs"] {
        let harness = Harness::of(name, Flavour::NonZk);
        let inputs = &harness.fixture.public_inputs;
        // Word 1 of the key's header counts the inputs and the 8 pairing-point limbs.
        assert_eq!(
            U256::from(inputs.len() / WORD + 8),
            word_at(&harness.fixture.vk, 1)
        );
        let mut one_more = inputs.clone();
        one_more.extend([0u8; WORD]);
        let mut one_byte_more = inputs.clone();
        one_byte_more.push(0);

        for wrong in [
            &inputs[..0],
            &inputs[..inputs.len() - WORD],
            &inputs[..inputs.len() - 1],
            &one_byte_more,
            &one_more,
        ] {
            assert_eq!(
                harness.verify_inputs(wrong),
                VerifyError::PublicInputsLength,
                "{name}, {} bytes",
                wrong.len()
            );
        }
        assert_eq!(
            harness.verify_inputs(inputs),
            VerifyError::NotImplemented,
            "{name}"
        );
    }
}

/// Audit L-02 and its follow-up: `v + r` is the same scalar as `v`. The
/// transcript would hash it as written and the delta would reduce it, so it
/// is rejected before either reads it.
#[test]
fn verify_rejects_a_public_input_at_or_above_r() {
    let harness = Harness::of("many_pubs", Flavour::NonZk);
    let inputs = &harness.fixture.public_inputs;
    for i in 0..inputs.len() / WORD {
        for word in [word_at(inputs, i) + R, R, U256::MAX] {
            assert_eq!(
                harness.verify_inputs(&with_word(inputs, i, word)),
                VerifyError::NonCanonicalField,
                "input {i}"
            );
        }
    }
    // The length is checked first, as in bb.
    let mut bad_and_short = with_word(inputs, 0, R);
    bad_and_short.truncate(inputs.len() - WORD);
    assert_eq!(
        harness.verify_inputs(&bad_and_short),
        VerifyError::PublicInputsLength
    );
}

#[test]
fn the_proof_is_read_before_the_public_inputs() {
    let harness = Harness::of("simple_circuit", Flavour::NonZk);
    assert!(!harness.fixture.public_inputs.is_empty());
    let proof = &harness.fixture.proof;
    let short = Bytes::from_slice(&harness.env, &proof[..proof.len() - WORD]);
    assert_eq!(
        harness.verifier.verify(&short, &Bytes::new(&harness.env)),
        Err(VerifyError::ProofLength)
    );
}
