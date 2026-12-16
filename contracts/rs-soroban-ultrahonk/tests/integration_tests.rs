use rs_soroban_ultrahonk::{
    Error, Flavour as ContractFlavour, UltraHonkVerifierContract, UltraHonkVerifierContractClient,
};
use soroban_sdk::{Bytes, Env};
use ultrahonk_soroban_verifier::proof::load_proof;
use ultrahonk_test_utils::{circuits, Fixture, Flavour, NON_ZK_FIRST_SUMCHECK_BYTE};

fn register_client<'a>(
    env: &'a Env,
    vk_bytes: &Bytes,
    flavour: ContractFlavour,
) -> UltraHonkVerifierContractClient<'a> {
    let contract_id = env.register(UltraHonkVerifierContract, (vk_bytes.clone(), flavour));
    UltraHonkVerifierContractClient::new(env, &contract_id)
}

#[test]
fn proof_verifies() {
    for name in circuits() {
        let env = Env::default();
        env.cost_estimate().budget().reset_unlimited();
        let (proof, vk, public_inputs) = Fixture::load(&name, Flavour::NonZk).into_bytes(&env);
        let client = register_client(&env, &vk, ContractFlavour::NonZk);
        if let Err(e) = client.try_verify_proof(&public_inputs, &proof) {
            panic!("{name}: {e:?}");
        }
    }
}

#[test]
#[ignore = "prints the budget and asserts nothing; run with --ignored --nocapture"]
fn print_budget_for_deploy_and_verify() {
    let Fixture {
        proof,
        vk,
        public_inputs,
        ..
    } = Fixture::load_default(Flavour::NonZk);

    let env = Env::default();

    // Measure deploy budget usage.
    env.cost_estimate().budget().reset_unlimited();
    let vk_bytes = Bytes::from_slice(&env, &vk);
    let client = register_client(&env, &vk_bytes, ContractFlavour::NonZk);

    println!("=== Deploy budget usage ===");
    env.cost_estimate().budget().print();

    // Prepare proof inputs
    let proof_bytes: Bytes = Bytes::from_slice(&env, &proof);
    let public_inputs: Bytes = Bytes::from_slice(&env, &public_inputs);

    // Measure verify_proof invocation budget usage in isolation.
    env.cost_estimate().budget().reset_unlimited();
    client.verify_proof(&public_inputs, &proof_bytes);
    println!("=== verify_proof budget usage ===");
    env.cost_estimate().budget().print();
}

// =========================================================================
// Constructor negative tests
// =========================================================================

fn constructor_panic(vk: &[u8], flavour: ContractFlavour) -> String {
    let panic = std::panic::catch_unwind(|| {
        let env = Env::default();
        env.cost_estimate().budget().reset_unlimited();
        let _ = register_client(&env, &Bytes::from_slice(&env, vk), flavour);
    })
    .expect_err("expected constructor to panic");
    panic.downcast_ref::<String>().cloned().unwrap_or_default()
}

#[test]
fn constructor_rejects_empty_vk() {
    let msg = constructor_panic(&[], ContractFlavour::NonZk);
    assert!(
        msg.contains("Error(Contract, #1)"),
        "constructor should fail with VkInvalidLength (#1), got: {msg}"
    );
}

#[test]
fn constructor_rejects_truncated_vk() {
    let vk_bytes_raw = Fixture::load_default(Flavour::NonZk).vk;
    let msg = constructor_panic(
        &vk_bytes_raw[..vk_bytes_raw.len() - 1],
        ContractFlavour::NonZk,
    );
    assert!(
        msg.contains("Error(Contract, #1)"),
        "constructor should fail with VkInvalidLength (#1), got: {msg}"
    );
}

#[test]
fn constructor_rejects_invalid_parameters() {
    let mut bad_vk = Fixture::load_default(Flavour::NonZk).vk;
    bad_vk[31] = 26;
    let msg = constructor_panic(&bad_vk, ContractFlavour::NonZk);
    assert!(
        msg.contains("Error(Contract, #2)"),
        "constructor should fail with VkInvalidParameters (#2), got: {msg}"
    );
}

#[test]
fn constructor_rejects_invalid_point() {
    let mut bad_vk = Fixture::load_default(Flavour::NonZk).vk;
    bad_vk[1887] ^= 0x01;
    let msg = constructor_panic(&bad_vk, ContractFlavour::NonZk);
    assert!(
        msg.contains("Error(Contract, #7)"),
        "constructor should fail with VkInvalidPoint (#7), got: {msg}"
    );
}

#[test]
fn constructor_stores_every_fixture_vk() {
    for name in circuits() {
        let env = Env::default();
        env.cost_estimate().budget().reset_unlimited();
        let vk = Bytes::from_slice(&env, &Fixture::load(&name, Flavour::NonZk).vk);
        let client = register_client(&env, &vk, ContractFlavour::NonZk);
        assert_eq!(client.vk_bytes(), vk, "{name}");
    }
}

#[test]
fn constructor_rejects_double_initialization() {
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let vk_bytes_raw = Fixture::load_default(Flavour::NonZk).vk;
    let vk = Bytes::from_slice(&env, &vk_bytes_raw);

    let contract_id = env.register(
        UltraHonkVerifierContract,
        (vk.clone(), ContractFlavour::NonZk),
    );

    let err = env
        .as_contract(&contract_id, || {
            UltraHonkVerifierContract::__constructor(
                env.clone(),
                vk.clone(),
                ContractFlavour::NonZk,
            )
        })
        .expect_err("expected AlreadyInitialized");
    assert_eq!(err as u32, Error::AlreadyInitialized as u32);
}

#[cfg(not(feature = "zk"))]
#[test]
fn constructor_rejects_zk_without_the_feature() {
    let vk = Fixture::load_default(Flavour::Zk).vk;
    let msg = constructor_panic(&vk, ContractFlavour::Zk);
    assert!(
        msg.contains("Error(Contract, #8)"),
        "constructor should fail with ZkNotEnabled (#8), got: {msg}"
    );
}

// =========================================================================
// Proof flavour
// =========================================================================

/// Deploys every circuit's key with `deployed` and sends it both proofs. The
/// proof of the deployed flavour must verify, and the proof of the other
/// flavour must be rejected for its length.
fn assert_flavour_is_enforced(deployed: ContractFlavour, accepted: Flavour, rejected: Flavour) {
    for name in circuits() {
        let env = Env::default();
        env.cost_estimate().budget().reset_unlimited();
        let (good, vk, public_inputs) = Fixture::load(&name, accepted).into_bytes(&env);
        let (bad, ..) = Fixture::load(&name, rejected).into_bytes(&env);
        let client = register_client(&env, &vk, deployed);
        assert_eq!(client.flavour(), deployed, "{name}");

        // The second round runs after calls that could have changed the state.
        for _ in 0..2 {
            assert_eq!(
                client.try_verify_proof(&public_inputs, &bad),
                Err(Ok(Error::ProofParseError)),
                "{name}: {rejected:?} proof"
            );
            assert_eq!(
                client.try_verify_proof(&public_inputs, &good),
                Ok(Ok(())),
                "{name}: {accepted:?} proof"
            );
        }
        assert_eq!(client.flavour(), deployed, "{name}");
        assert_eq!(client.vk_bytes(), vk, "{name}");
    }
}

#[test]
fn non_zk_instance_rejects_zk_proofs() {
    assert_flavour_is_enforced(ContractFlavour::NonZk, Flavour::NonZk, Flavour::Zk);
}

#[cfg(feature = "zk")]
#[test]
fn zk_instance_rejects_non_zk_proofs() {
    assert_flavour_is_enforced(ContractFlavour::Zk, Flavour::Zk, Flavour::NonZk);
}

/// A second constructor call cannot switch a deployed instance to the other
/// flavour.
#[test]
fn constructor_cannot_change_the_flavour() {
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let (_, vk, _) = Fixture::load_default(Flavour::NonZk).into_bytes(&env);
    let client = register_client(&env, &vk, ContractFlavour::NonZk);

    let err = env
        .as_contract(&client.address, || {
            UltraHonkVerifierContract::__constructor(env.clone(), vk, ContractFlavour::Zk)
        })
        .expect_err("expected AlreadyInitialized");
    assert_eq!(err, Error::AlreadyInitialized);
    assert_eq!(client.flavour(), ContractFlavour::NonZk);
}

// =========================================================================
// Verify-method negative tests
// =========================================================================

#[test]
fn verify_proof_with_bad_proof_length_fails() {
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let (_, vk, public_inputs) = Fixture::load_default(Flavour::NonZk).into_bytes(&env);

    let contract_id = env.register(
        UltraHonkVerifierContract,
        (vk.clone(), ContractFlavour::NonZk),
    );

    let bad_proof = Bytes::from_slice(&env, &[0u8; 10]);
    let err = env
        .as_contract(&contract_id, || {
            UltraHonkVerifierContract::verify_proof(
                env.clone(),
                public_inputs.clone(),
                bad_proof.clone(),
            )
        })
        .expect_err("expected ProofParseError");
    assert_eq!(err as u32, Error::ProofParseError as u32);
}

/// Changes the proof element at `first_sumcheck_byte`. The proof keeps its
/// length and still parses, so only the cryptographic checks can reject it.
fn assert_mutated_proof_fails(
    deployed: ContractFlavour,
    flavour: Flavour,
    first_sumcheck_byte: usize,
) {
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let fixture = Fixture::load_default(flavour);
    let log_n = fixture.reference.log_n();
    let (proof, vk, public_inputs) = fixture.into_bytes(&env);
    let client = register_client(&env, &vk, deployed);

    // Last byte of sumcheck_univariates[0][0].
    let byte = first_sumcheck_byte as u32 + 31;
    let mut bad_proof = proof.clone();
    bad_proof.set(byte, proof.get(byte).unwrap() ^ 0x01);
    load_proof(&env, flavour, log_n, &bad_proof).expect("the mutated proof parses");
    assert_eq!(
        client.try_verify_proof(&public_inputs, &bad_proof),
        Err(Ok(Error::VerificationFailed))
    );
}

#[test]
fn verify_proof_with_mutated_proof_fails() {
    assert_mutated_proof_fails(
        ContractFlavour::NonZk,
        Flavour::NonZk,
        NON_ZK_FIRST_SUMCHECK_BYTE,
    );
}

#[cfg(feature = "zk")]
#[test]
fn verify_proof_with_mutated_zk_proof_fails() {
    assert_mutated_proof_fails(
        ContractFlavour::Zk,
        Flavour::Zk,
        ultrahonk_test_utils::ZK_FIRST_SUMCHECK_BYTE,
    );
}
