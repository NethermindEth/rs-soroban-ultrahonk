use identity::{Error, IdentityContract, IdentityContractClient};
use soroban_sdk::{symbol_short, Bytes, InvokeError};
use ultrahonk_soroban_verifier::{UltraHonkVerifier, VerifyError};
use ultrahonk_test_utils::{test_env, Fixture, Flavour, Layout, Region, WORD};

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
        msg.contains("Error(Contract, #9101)"),
        "constructor should fail with InvalidLength (#9101), got: {msg}"
    );
}

#[test]
fn constructor_rejects_truncated_vk() {
    let f = Fixture::load("identity", Flavour::NonZk);
    let msg = constructor_panic(&f.vk[..f.vk.len() - 1]);
    assert!(
        msg.contains("Error(Contract, #9101)"),
        "constructor should fail with InvalidLength (#9101), got: {msg}"
    );
}

#[test]
fn constructor_rejects_invalid_parameters() {
    let mut bad_vk = Fixture::load("identity", Flavour::NonZk).vk;
    bad_vk[31] = 26;
    let msg = constructor_panic(&bad_vk);
    assert!(
        msg.contains("Error(Contract, #9102)"),
        "constructor should fail with InvalidParameters (#9102), got: {msg}"
    );
}

#[test]
fn constructor_rejects_invalid_point() {
    let mut bad_vk = Fixture::load("identity", Flavour::NonZk).vk;
    bad_vk[1887] ^= 0x01;
    let msg = constructor_panic(&bad_vk);
    assert!(
        msg.contains("Error(Contract, #9103)"),
        "constructor should fail with InvalidPoint (#9103), got: {msg}"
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
    let result = env.try_as_contract(&contract_id, || {
        IdentityContract::__constructor(env.clone(), vk.clone())
    });
    assert_eq!(result, Err(Ok(Error::AlreadyInitialized)));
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
        .expect_err("expected ProofLength");
    assert_eq!(err as u32, 9201);
}

/// Errors outside `prove_identity`'s return type still reach the caller with their own codes.
#[test]
fn prove_identity_reports_a_bad_stored_key() {
    let env = test_env();
    let (proof, vk, pi) = Fixture::load("identity", Flavour::NonZk).into_bytes(&env);
    let contract_id = env.register(IdentityContract, (vk,));
    let client = IdentityContractClient::new(&env, &contract_id);
    let key = symbol_short!("vk");

    env.as_contract(&contract_id, || {
        env.storage().instance().set(&key, &Bytes::new(&env))
    });
    assert_eq!(
        client.try_prove_identity(&pi, &proof),
        Err(Err(InvokeError::Contract(9101)))
    );
    env.as_contract(&contract_id, || env.storage().instance().remove(&key));
    assert_eq!(
        client.try_prove_identity(&pi, &proof),
        Err(Err(InvokeError::Contract(1)))
    );
}

#[test]
fn prove_identity_with_mutated_proof_fails() {
    let env = test_env();
    let f = Fixture::load("identity", Flavour::NonZk);
    let layout = Layout::new(Flavour::NonZk, f.bb_values.log_n());
    let (proof, vk, pi) = f.into_bytes(&env);

    let contract_id = env.register(IdentityContract, (vk.clone(),));

    // Last byte of sumcheck_univariates[0][0].
    let byte = (layout.offset(Region::Univariates, 0) + WORD - 1) as u32;
    let mut bad_proof = proof.clone();
    bad_proof.set(byte, proof.get(byte).unwrap() ^ 0x01);
    let verifier = UltraHonkVerifier::new(&env, Flavour::NonZk, &vk).unwrap();
    assert_eq!(
        verifier.verify(&bad_proof, &pi),
        Err(VerifyError::SumcheckFailed)
    );
    let err = env
        .as_contract(&contract_id, || {
            IdentityContract::prove_identity(env.clone(), pi.clone(), bad_proof.clone())
        })
        .expect_err("expected SumcheckFailed");
    assert_eq!(err as u32, 9208);
}
