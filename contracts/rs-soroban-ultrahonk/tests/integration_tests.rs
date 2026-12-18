use rs_soroban_ultrahonk::{Error, UltraHonkVerifierContract, UltraHonkVerifierContractClient};
use soroban_sdk::{Bytes, Env};
use std::fs;
use ultrahonk_soroban_verifier::proof::load_proof;
use ultrahonk_test_utils::{circuits, Fixture, Flavour, NON_ZK_FIRST_SUMCHECK_BYTE};

const FLAVOURS: &[Flavour] = &[Flavour::NonZk];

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

const WASM: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../target/wasm32v1-none/release/rs_soroban_ultrahonk.wasm"
);

fn read_wasm() -> Vec<u8> {
    fs::read(WASM).unwrap_or_else(|e| panic!("{WASM}: {e}; run `stellar contract build`"))
}

/// Deploys the optimised Wasm and verifies every proof under all mainnet limits, which
/// `Env::default()` enforces on each call.
#[test]
fn wasm_deploy_and_verify_fit_mainnet_limits() {
    let wasm = read_wasm();
    for &flavour in FLAVOURS {
        for name in circuits() {
            let env = Env::default();
            let (proof, vk, public_inputs) = Fixture::load(&name, flavour).into_bytes(&env);
            let contract_id = env.register(wasm.as_slice(), (vk,));
            let client = UltraHonkVerifierContractClient::new(&env, &contract_id);
            let result = client.try_verify_proof(&public_inputs, &proof);
            assert_eq!(result, Ok(Ok(())), "{flavour:?} {name}");
        }
    }
}

/// Measures the deploy and `verify_proof` calls of every proof in the optimised Wasm, with
/// limits off. With `$COSTS_OUT` set, writes one `circuit flavour result deploy verify` row
/// of instructions per proof there.
#[test]
#[ignore = "cost measurement; the Costs job runs it"]
fn verify_proof_costs() {
    let wasm = read_wasm();
    let mut rows = String::new();
    let mut failures = Vec::new();
    for &flavour in FLAVOURS {
        for name in circuits() {
            let env = Env::default();
            env.cost_estimate().disable_resource_limits();
            let (proof, vk, public_inputs) = Fixture::load(&name, flavour).into_bytes(&env);
            let contract_id = env.register(wasm.as_slice(), (vk,));
            let deploy = env.cost_estimate().resources();
            let client = UltraHonkVerifierContractClient::new(&env, &contract_id);
            let result = client.try_verify_proof(&public_inputs, &proof);
            let verify = env.cost_estimate().resources();

            let outcome = match &result {
                Ok(Ok(())) => "Ok".to_owned(),
                Err(Ok(e)) => format!("{e:?}"),
                other => format!("{other:?}"),
            };
            if outcome != "Ok" {
                failures.push(format!("{flavour:?} {name}: {outcome}"));
            }
            let (d, v) = (deploy.instructions, verify.instructions);
            println!(
                "{flavour:?} {name}: deploy {d} instructions, {} memory bytes; \
                 verify {v} instructions, {} memory bytes",
                deploy.mem_bytes, verify.mem_bytes
            );
            rows.push_str(&format!("{name}\t{flavour:?}\t{outcome}\t{d}\t{v}\n"));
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
