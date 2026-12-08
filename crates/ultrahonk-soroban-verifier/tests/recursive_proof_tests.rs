use soroban_sdk::{testutils::Ledger, Bytes, Env};
use ultrahonk_soroban_verifier::{UltraHonkVerifier, VerifyError};
use ultrahonk_test_utils::Fixture;

#[test]
fn recursive_proof_is_rejected() {
    let env = Env::default();
    env.ledger().set_protocol_version(28);
    env.cost_estimate().budget().reset_unlimited();
    let f = Fixture::load("recursive");
    let verifier = UltraHonkVerifier::new(&env, &Bytes::from_slice(&env, &f.vk)).expect("VK");
    let got = verifier.verify(
        &Bytes::from_slice(&env, &f.proof),
        &Bytes::from_slice(&env, &f.public_inputs),
    );
    assert!(matches!(got, Err(VerifyError::InvalidInput)), "got {got:?}");
}
