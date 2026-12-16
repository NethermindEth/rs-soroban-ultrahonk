use rs_soroban_ultrahonk::{Error, UltraHonkVerifierContract, UltraHonkVerifierContractClient};
use soroban_sdk::testutils::cost_estimate::{
    InvocationResourceLimits, NetworkInvocationResourceLimits,
};
use soroban_sdk::xdr::ContractCostType;
use soroban_sdk::{Bytes, Env};
use std::fs;
use ultrahonk_soroban_verifier::proof::load_proof;
use ultrahonk_test_utils::{circuits, Fixture, Flavour};

const FLAVOURS: &[Flavour] = &[Flavour::NonZk];

/// Names the outcome of a `try_verify_proof` call: `Ok`, the contract error, or the host error.
fn outcome<E: std::fmt::Debug, H: std::fmt::Debug>(
    result: &Result<Result<(), E>, Result<Error, H>>,
) -> String {
    match result {
        Ok(Ok(())) => "Ok".to_owned(),
        Ok(Err(e)) => format!("{e:?}"),
        Err(Ok(e)) => format!("{e:?}"),
        Err(Err(e)) => format!("{e:?}"),
    }
}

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

/// Runs `verify_proof` on every proof in the optimised Wasm under the mainnet limits. With
/// `$COSTS_OUT` set, writes one `circuit flavour result instructions` row per proof there.
#[test]
fn verify_proof_fits_the_mainnet_limits() {
    const WASM: &str = "wasm32v1-none/release/rs_soroban_ultrahonk.wasm";
    // `stellar contract build` writes to the `<target>` that holds the test binary.
    let test_binary = std::env::current_exe().expect("test binary path");
    let wasm_path = test_binary
        .ancestors()
        .map(|dir| dir.join(WASM))
        .find(|path| path.is_file())
        .unwrap_or_else(|| panic!("no {WASM} above the test binary; run `stellar contract build`"));
    let wasm = fs::read(&wasm_path).unwrap();
    let limits = InvocationResourceLimits::mainnet();

    let mut rows = String::new();
    let mut failures = Vec::new();
    for &flavour in FLAVOURS {
        for name in circuits() {
            let env = Env::default();
            env.cost_estimate().enforce_resource_limits(limits.clone());
            let (proof, vk, public_inputs) = Fixture::load(&name, flavour).into_bytes(&env);
            let contract_id = env.register(wasm.as_slice(), (vk,));
            let client = UltraHonkVerifierContractClient::new(&env, &contract_id);
            let result = client.try_verify_proof(&public_inputs, &proof);

            let used = env.cost_estimate().resources();
            let budget = env.cost_estimate().budget();
            let in_wasm = budget.tracker(ContractCostType::WasmInsnExec).iterations > 0;
            let in_limits =
                used.instructions <= limits.instructions && used.mem_bytes <= limits.mem_bytes;
            if result != Ok(Ok(())) || !in_wasm || !in_limits {
                failures.push(format!(
                    "{flavour:?} {name}: {result:?}, Wasm {in_wasm}, limits {in_limits}"
                ));
            }
            let (cpu, mem) = (used.instructions, used.mem_bytes);
            println!("{flavour:?} {name}: {cpu} instructions, {mem} memory bytes");
            rows.push_str(&format!(
                "{name}\t{flavour:?}\t{}\t{cpu}\n",
                outcome(&result)
            ));
        }
    }

    if let Ok(path) = std::env::var("COSTS_OUT") {
        fs::write(&path, &rows).unwrap_or_else(|e| panic!("{path}: {e}"));
    }
    assert!(rows.lines().count() >= 10, "{} rows", rows.lines().count());
    assert!(failures.is_empty(), "{}", failures.join("\n"));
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

    // Last byte of word 24, sumcheck_univariates[0][0] in bb's loadProof.
    let mut bad_proof = proof.clone();
    bad_proof.set(24 * 32 + 31, proof.get(24 * 32 + 31).unwrap() ^ 0x01);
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
