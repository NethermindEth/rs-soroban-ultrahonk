use identity::{Error, IdentityContract, IdentityContractClient};
use soroban_sdk::{testutils::Ledger, Bytes, Env};
use ultrahonk_soroban_verifier::proof::load_proof;
use ultrahonk_test_utils::proof::{word_of, Element};
use ultrahonk_test_utils::{Fixture, Flavour, WORD};

fn test_env() -> Env {
    let env = Env::default();
    env.ledger().set_protocol_version(28);
    env.cost_estimate().budget().reset_unlimited();
    env
}

// =========================================================================
// Happy path
// =========================================================================

#[test]
fn identity_proof_verifies() {
    let env = test_env();
    let f = Fixture::load("identity", Flavour::NonZk);
    let (proof, vk, pi) = f.into_bytes(&env);

    let contract_id = env.register(IdentityContract, (vk.clone(),));
    let client = IdentityContractClient::new(&env, &contract_id);

    client.prove_identity(&pi, &proof);
}

// =========================================================================
// Constructor negative tests
// =========================================================================

fn constructor_panic(vk: &[u8]) -> String {
    let panic = std::panic::catch_unwind(|| {
        let env = test_env();
        let _ = env.register(IdentityContract, (Bytes::from_slice(&env, vk),));
    })
    .expect_err("expected constructor to panic");
    panic.downcast_ref::<String>().cloned().unwrap_or_default()
}

#[test]
fn constructor_rejects_empty_vk() {
    let msg = constructor_panic(&[]);
    assert!(
        msg.contains("Error(Contract, #1)"),
        "constructor should fail with VkInvalidLength (#1), got: {msg}"
    );
}

#[test]
fn constructor_rejects_truncated_vk() {
    let f = Fixture::load("identity", Flavour::NonZk);
    let msg = constructor_panic(&f.vk[..f.vk.len() - 1]);
    assert!(
        msg.contains("Error(Contract, #1)"),
        "constructor should fail with VkInvalidLength (#1), got: {msg}"
    );
}

#[test]
fn constructor_rejects_invalid_parameters() {
    let mut bad_vk = Fixture::load("identity", Flavour::NonZk).vk;
    bad_vk[31] = 26;
    let msg = constructor_panic(&bad_vk);
    assert!(
        msg.contains("Error(Contract, #2)"),
        "constructor should fail with VkInvalidParameters (#2), got: {msg}"
    );
}

#[test]
fn constructor_rejects_invalid_point() {
    let mut bad_vk = Fixture::load("identity", Flavour::NonZk).vk;
    bad_vk[1887] ^= 0x01;
    let msg = constructor_panic(&bad_vk);
    assert!(
        msg.contains("Error(Contract, #7)"),
        "constructor should fail with VkInvalidPoint (#7), got: {msg}"
    );
}

#[test]
fn constructor_stores_vk() {
    let env = test_env();
    let vk = Bytes::from_slice(&env, &Fixture::load("identity", Flavour::NonZk).vk);
    let contract_id = env.register(IdentityContract, (vk.clone(),));
    let client = IdentityContractClient::new(&env, &contract_id);
    assert_eq!(client.vk_bytes(), vk);
}

#[test]
fn constructor_rejects_double_initialization() {
    let env = test_env();
    let f = Fixture::load("identity", Flavour::NonZk);
    let vk = Bytes::from_slice(&env, &f.vk);

    let contract_id = env.register(IdentityContract, (vk.clone(),));

    // Attempt to call constructor again directly.
    let err = env
        .as_contract(&contract_id, || {
            IdentityContract::__constructor(env.clone(), vk.clone())
        })
        .expect_err("expected AlreadyInitialized");
    assert_eq!(err as u32, Error::AlreadyInitialized as u32);
}

// =========================================================================
// Verify-method negative tests
// =========================================================================

#[test]
fn prove_identity_with_bad_proof_length_fails() {
    let env = test_env();
    let f = Fixture::load("identity", Flavour::NonZk);
    let (_, vk, pi) = f.into_bytes(&env);

    let contract_id = env.register(IdentityContract, (vk.clone(),));

    let bad_proof = Bytes::from_slice(&env, &[0u8; 10]);
    let err = env
        .as_contract(&contract_id, || {
            IdentityContract::prove_identity(env.clone(), pi.clone(), bad_proof.clone())
        })
        .expect_err("expected ProofParseError");
    assert_eq!(err as u32, Error::ProofParseError as u32);
}

#[test]
fn prove_identity_with_mutated_proof_fails() {
    let env = test_env();
    let f = Fixture::load("identity", Flavour::NonZk);
    let log_n = f.bb_values.log_n();
    let (proof, vk, pi) = f.into_bytes(&env);

    let contract_id = env.register(IdentityContract, (vk.clone(),));

    // Last byte of sumcheck_univariates[0][0].
    let first = word_of(Flavour::NonZk, log_n, Element::SumcheckUnivariates);
    let byte = ((first + 1) * WORD - 1) as u32;
    let mut bad_proof = proof.clone();
    bad_proof.set(byte, proof.get(byte).unwrap() ^ 0x01);
    load_proof(&env, Flavour::NonZk, log_n, &bad_proof).expect("the mutated proof parses");
    let err = env
        .as_contract(&contract_id, || {
            IdentityContract::prove_identity(env.clone(), pi.clone(), bad_proof.clone())
        })
        .expect_err("expected VerificationFailed");
    assert_eq!(err as u32, Error::VerificationFailed as u32);
}
