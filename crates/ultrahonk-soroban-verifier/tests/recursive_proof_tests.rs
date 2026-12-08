//! Proofs whose pairing-point object is not the bb 0.87 default are rejected.
//!
//! A recursive proof carries the inner proof's deferred KZG accumulator in that
//! object. This verifier never checks it with a pairing, so it must reject it.

use soroban_sdk::{testutils::Ledger, Bytes, Env};
use ultrahonk_soroban_verifier::{types::PAIRING_POINTS_SIZE, UltraHonkVerifier, VerifyError};
use ultrahonk_test_utils::{mutate_byte, Fixture};

/// Every committed fixture produced by a circuit without recursion.
const DEFAULT_FIXTURES: [&str; 8] = [
    "fib_chain",
    "identity",
    "lookup_heavy",
    "many_pubs",
    "range_heavy",
    "simple_circuit",
    "small_circuit",
    "tornado",
];

fn test_env() -> Env {
    let env = Env::default();
    env.ledger().set_protocol_version(28);
    env.cost_estimate().budget().reset_unlimited();
    env
}

fn verify(proof: &[u8], f: &Fixture) -> Result<(), VerifyError> {
    let env = test_env();
    let v = UltraHonkVerifier::new(&env, &Bytes::from_slice(&env, &f.vk)).expect("VK parses");
    v.verify(
        &Bytes::from_slice(&env, proof),
        &Bytes::from_slice(&env, &f.public_inputs),
    )
}

fn pairing_object(proof: &[u8]) -> &[u8] {
    &proof[..PAIRING_POINTS_SIZE * 32]
}

/// Offset of the first sumcheck univariate word: 16 pairing words, then 8 G1 points.
const FIRST_UNIVARIATE: usize = 16 * 32 + 8 * 128;

#[test]
fn default_fixtures_share_one_pairing_object() {
    let expected = Fixture::load("simple_circuit").proof;
    for name in DEFAULT_FIXTURES {
        let f = Fixture::load(name);
        assert_eq!(
            pairing_object(&f.proof),
            pairing_object(&expected),
            "{name}"
        );
    }
}

#[test]
fn default_fixtures_still_verify() {
    for name in DEFAULT_FIXTURES {
        let f = Fixture::load(name);
        assert!(verify(&f.proof, &f).is_ok(), "{name} must verify");
    }
}

#[test]
fn recursive_fixture_is_rejected() {
    let f = Fixture::load("recursive");
    let default = Fixture::load("simple_circuit").proof;
    assert_ne!(
        pairing_object(&f.proof),
        pairing_object(&default),
        "fixture must carry a non-default pairing-point object"
    );
    // Without the pairing-point check this proof verifies.
    let got = verify(&f.proof, &f);
    assert!(matches!(got, Err(VerifyError::InvalidInput)), "got {got:?}");
}

/// A canonical one-bit change to a transcript word passes parsing and fails at sumcheck.
#[test]
fn mutated_univariate_word_fails_at_sumcheck() {
    let f = Fixture::load("simple_circuit");
    let bad = mutate_byte(&f.proof, FIRST_UNIVARIATE + 31, 0x01);
    let got = verify(&bad, &f);
    assert!(
        matches!(got, Err(VerifyError::SumcheckFailed)),
        "got {got:?}"
    );
}

/// The same change to a pairing word yields InvalidInput; without the check, SumcheckFailed.
#[test]
fn mutated_pairing_word_is_rejected() {
    let f = Fixture::load("simple_circuit");
    for word in [0, 1, 7, 8, 15] {
        let bad = mutate_byte(&f.proof, word * 32 + 31, 0x01);
        let got = verify(&bad, &f);
        assert!(
            matches!(got, Err(VerifyError::InvalidInput)),
            "word {word}: got {got:?}"
        );
    }
}
