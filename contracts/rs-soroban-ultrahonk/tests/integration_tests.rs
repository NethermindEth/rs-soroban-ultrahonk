use rs_soroban_ultrahonk::{Error, UltraHonkVerifierContract, UltraHonkVerifierContractClient};
use soroban_sdk::testutils::cost_estimate::{
    InvocationResourceLimits, NetworkInvocationResourceLimits,
};
use soroban_sdk::{Bytes, Env};
use std::fs;
use ultrahonk_soroban_verifier::proof::load_proof;
use ultrahonk_test_utils::{circuits, Fixture, Flavour, NON_ZK_FIRST_SUMCHECK_BYTE};

fn register_client<'a>(env: &'a Env, vk_bytes: &Bytes) -> UltraHonkVerifierContractClient<'a> {
    let contract_id = env.register(UltraHonkVerifierContract, (vk_bytes.clone(),));
    UltraHonkVerifierContractClient::new(env, &contract_id)
}

#[test]
fn proof_verifies() {
    for name in circuits() {
        let env = Env::default();
        env.cost_estimate().budget().reset_unlimited();
        let (proof, vk, public_inputs) = Fixture::load(&name, Flavour::NonZk).into_bytes(&env);
        let client = register_client(&env, &vk);
        if let Err(e) = client.try_verify_proof(&public_inputs, &proof) {
            panic!("{name}: {e:?}");
        }
    }
}

#[test]
fn verify_proof_fits_the_mainnet_limits() {
    let (name, fixture) = circuits()
        .into_iter()
        .map(|name| {
            let fixture = Fixture::load(&name, Flavour::NonZk);
            (name, fixture)
        })
        .max_by_key(|(_, fixture)| fixture.proof.len())
        .expect("at least one circuit");

    let env = Env::default();
    let limits = InvocationResourceLimits::mainnet();
    // The test binary is `<target>/<profile>/deps/<name>`; `stellar contract build` uses the same
    // `<target>`, wherever `CARGO_TARGET_DIR` or `build.target-dir` puts it.
    let test_binary = std::env::current_exe().expect("test binary path");
    let target_dir = test_binary
        .ancestors()
        .nth(3)
        .expect("test binary sits in <target>/<profile>/deps");
    let wasm_path = target_dir.join("wasm32v1-none/release/rs_soroban_ultrahonk.wasm");
    let wasm = fs::read(&wasm_path).unwrap_or_else(|e| {
        panic!(
            "{}: {e}; run `stellar contract build --optimize` first",
            wasm_path.display()
        )
    });
    let (proof, vk, public_inputs) = fixture.into_bytes(&env);
    let contract_id = env.register(wasm.as_slice(), (vk,));
    let client = UltraHonkVerifierContractClient::new(&env, &contract_id);

    env.cost_estimate()
        .budget()
        .reset_limits(limits.instructions as u64, limits.mem_bytes as u64);
    assert_eq!(
        client.try_verify_proof(&public_inputs, &proof),
        Ok(Ok(())),
        "{name}"
    );

    let used = env.cost_estimate().resources();
    let budget = env.cost_estimate().budget();
    println!(
        "{name}: verify_proof used {} instructions and {} memory bytes (budget {} / {}), \
         against 100,000,000 (test default) and {} / {} (mainnet)",
        used.instructions,
        used.mem_bytes,
        budget.cpu_instruction_cost(),
        budget.memory_bytes_cost(),
        limits.instructions,
        limits.mem_bytes,
    );
    assert!(
        used.instructions <= limits.instructions,
        "{name}: {} instructions over the mainnet limit of {}",
        used.instructions,
        limits.instructions
    );
    assert!(
        used.mem_bytes <= limits.mem_bytes,
        "{name}: {} memory bytes over the mainnet limit of {}",
        used.mem_bytes,
        limits.mem_bytes
    );
}

// =========================================================================
// Constructor negative tests
// =========================================================================

fn constructor_panic(vk: &[u8]) -> String {
    let panic = std::panic::catch_unwind(|| {
        let env = Env::default();
        env.cost_estimate().budget().reset_unlimited();
        let _ = env.register(UltraHonkVerifierContract, (Bytes::from_slice(&env, vk),));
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
    let vk_bytes_raw = Fixture::load_default(Flavour::NonZk).vk;
    let msg = constructor_panic(&vk_bytes_raw[..vk_bytes_raw.len() - 1]);
    assert!(
        msg.contains("Error(Contract, #1)"),
        "constructor should fail with VkInvalidLength (#1), got: {msg}"
    );
}

#[test]
fn constructor_rejects_invalid_parameters() {
    let mut bad_vk = Fixture::load_default(Flavour::NonZk).vk;
    bad_vk[31] = 26;
    let msg = constructor_panic(&bad_vk);
    assert!(
        msg.contains("Error(Contract, #2)"),
        "constructor should fail with VkInvalidParameters (#2), got: {msg}"
    );
}

#[test]
fn constructor_rejects_invalid_point() {
    let mut bad_vk = Fixture::load_default(Flavour::NonZk).vk;
    bad_vk[1887] ^= 0x01;
    let msg = constructor_panic(&bad_vk);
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
        let client = register_client(&env, &vk);
        assert_eq!(client.vk_bytes(), vk, "{name}");
    }
}

#[test]
fn constructor_rejects_double_initialization() {
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let vk_bytes_raw = Fixture::load_default(Flavour::NonZk).vk;
    let vk = Bytes::from_slice(&env, &vk_bytes_raw);

    let contract_id = env.register(UltraHonkVerifierContract, (vk.clone(),));

    let err = env
        .as_contract(&contract_id, || {
            UltraHonkVerifierContract::__constructor(env.clone(), vk.clone())
        })
        .expect_err("expected AlreadyInitialized");
    assert_eq!(err as u32, Error::AlreadyInitialized as u32);
}

// =========================================================================
// Verify-method negative tests
// =========================================================================

#[test]
fn verify_proof_with_bad_proof_length_fails() {
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let (_, vk, public_inputs) = Fixture::load_default(Flavour::NonZk).into_bytes(&env);

    let contract_id = env.register(UltraHonkVerifierContract, (vk.clone(),));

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

#[test]
fn verify_proof_with_mutated_proof_fails() {
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let fixture = Fixture::load_default(Flavour::NonZk);
    let log_n = fixture.reference.log_n();
    let (proof, vk, public_inputs) = fixture.into_bytes(&env);

    let contract_id = env.register(UltraHonkVerifierContract, (vk.clone(),));

    // Last byte of sumcheck_univariates[0][0].
    let byte = NON_ZK_FIRST_SUMCHECK_BYTE as u32 + 31;
    let mut bad_proof = proof.clone();
    bad_proof.set(byte, proof.get(byte).unwrap() ^ 0x01);
    load_proof(&env, Flavour::NonZk, log_n, &bad_proof).expect("the mutated proof parses");
    let err = env
        .as_contract(&contract_id, || {
            UltraHonkVerifierContract::verify_proof(
                env.clone(),
                public_inputs.clone(),
                bad_proof.clone(),
            )
        })
        .expect_err("expected VerificationFailed");
    assert_eq!(err as u32, Error::VerificationFailed as u32);
}
