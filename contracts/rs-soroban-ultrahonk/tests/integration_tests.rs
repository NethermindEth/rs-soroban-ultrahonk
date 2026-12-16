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

/// Writes one `circuit flavour result instructions` row per proof to `$COSTS_OUT` when it is
/// set, then fails on any row that did not verify or broke a limit.
#[test]
fn verify_proof_fits_the_mainnet_limits() {
    macro_rules! table_line {
        ($($column:expr),* $(,)?) => {
            format!(
                "| {:<7} | {:<14} | {:>5} | {:>13} | {:>11} | {:<4} | {:<10} | {:>12} | {:>12} | {:>13} | {:>16} | {:>33} |",
                $($column),*
            )
        };
    }

    let limits = InvocationResourceLimits::mainnet();
    // `stellar contract build` writes to the `<target>` that holds the test binary. The binary
    // sits at a depth that depends on the Cargo version, so search its ancestors.
    const WASM: &str = "wasm32v1-none/release/rs_soroban_ultrahonk.wasm";
    let test_binary = std::env::current_exe().expect("test binary path");
    let wasm_path = test_binary
        .ancestors()
        .map(|dir| dir.join(WASM))
        .find(|path| path.is_file())
        .unwrap_or_else(|| {
            panic!(
                "no {WASM} above {}; run `stellar contract build --optimize` first",
                test_binary.display()
            )
        });
    let wasm = fs::read(&wasm_path).unwrap_or_else(|e| panic!("{}: {e}", wasm_path.display()));

    let mut rows = Vec::new();
    let mut costs = String::new();
    let mut failures = Vec::new();
    for &flavour in FLAVOURS {
        for name in circuits() {
            let fixture = Fixture::load(&name, flavour);
            let log_n = u64::from_be_bytes(fixture.vk[24..32].try_into().expect("VK word 0"));
            assert_eq!(
                log_n,
                fixture.reference.log_n() as u64,
                "{flavour:?} {name}"
            );
            let public_input_count = fixture.public_inputs.len() / 32;
            let proof_len = fixture.proof.len();
            let fold = !fixture.reference.flag("shplemini.pairingPointsDefault");

            let env = Env::default();
            env.cost_estimate().enforce_resource_limits(limits.clone());
            let (proof, vk, public_inputs) = fixture.into_bytes(&env);
            let contract_id = env.register(wasm.as_slice(), (vk,));
            let client = UltraHonkVerifierContractClient::new(&env, &contract_id);

            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                client.try_verify_proof(&public_inputs, &proof)
            }))
            .unwrap_or_else(|_| panic!("{flavour:?} {name}: verify_proof panicked"));
            let used = env.cost_estimate().resources();
            costs.push_str(&format!(
                "{name}\t{flavour:?}\t{}\t{}\n",
                outcome(&result),
                used.instructions
            ));
            if result != Ok(Ok(())) {
                failures.push(format!("{flavour:?} {name}: {result:?}"));
            }
            if env
                .cost_estimate()
                .budget()
                .tracker(ContractCostType::WasmInsnExec)
                .iterations
                == 0
            {
                failures.push(format!("{flavour:?} {name}: not run in the Wasm VM"));
            }
            if used.instructions > limits.instructions {
                failures.push(format!(
                    "{flavour:?} {name}: {} instructions over the mainnet limit of {}",
                    used.instructions, limits.instructions
                ));
            }
            if used.mem_bytes > limits.mem_bytes {
                failures.push(format!(
                    "{flavour:?} {name}: {} memory bytes over the mainnet limit of {}",
                    used.mem_bytes, limits.mem_bytes
                ));
            }

            let line = table_line!(
                format!("{flavour:?}"),
                name,
                log_n,
                public_input_count,
                proof_len,
                if fold { "yes" } else { "no" },
                format!("{result:?}"),
                used.instructions,
                used.mem_bytes,
                limits.instructions - used.instructions,
                limits.mem_bytes - used.mem_bytes,
                env.cost_estimate().fee().total,
            );
            rows.push(((flavour.is_zk(), log_n, public_input_count), line));
        }
    }
    assert!(rows.len() >= 10, "{} rows", rows.len());
    rows.sort_by_key(|(key, _)| *key);

    let mut table = vec![
        table_line!(
            "flavour",
            "circuit",
            "log n",
            "public inputs",
            "proof bytes",
            "fold",
            "result",
            "instructions",
            "memory bytes",
            "CPU remaining",
            "memory remaining",
            "invocation resource fee (stroops)",
        ),
        "| ------- | -------------- | ----: | ------------: | ----------: | ---- | ---------- | -----------: | -----------: | ------------: | ---------------: | --------------------------------: |".to_owned(),
    ];
    table.extend(rows.into_iter().map(|(_, line)| line));
    table.push(format!(
        "limits: InvocationResourceLimits::mainnet() = {} instructions, {} memory bytes; \
         invocation resource fee = cost_estimate().fee().total at the SDK's mainnet rates, \
         without the transaction-size and historical-data fees that RPC simulation adds",
        limits.instructions, limits.mem_bytes
    ));
    println!("{}", table.join("\n"));

    if let Ok(path) = std::env::var("COSTS_OUT") {
        fs::write(&path, costs).unwrap_or_else(|e| panic!("{path}: {e}"));
    }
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
