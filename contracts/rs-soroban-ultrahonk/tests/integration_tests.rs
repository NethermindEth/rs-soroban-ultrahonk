use rs_soroban_ultrahonk::{Error, UltraHonkVerifierContract, UltraHonkVerifierContractClient};
use soroban_sdk::testutils::cost_estimate::{
    InvocationResourceLimits, NetworkInvocationResourceLimits,
};
use soroban_sdk::xdr::ContractCostType;
use soroban_sdk::{Bytes, Env};
use std::fs;
use std::path::Path;
use std::process::Command;
use std::sync::LazyLock;
use ultrahonk_soroban_verifier::{UltraHonkVerifier, VerifyError};
use ultrahonk_test_utils::{circuits, Fixture, Flavour, Layout, Region, WORD};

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

static WASM: LazyLock<Vec<u8>> = LazyLock::new(|| {
    // Build the contract under test, so the rows never measure a stale or unoptimised Wasm.
    let out_dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("rs-soroban-ultrahonk");
    let status = Command::new("stellar")
        .args([
            "contract",
            "build",
            "--optimize",
            "--package",
            "rs-soroban-ultrahonk",
        ])
        .arg("--out-dir")
        .arg(&out_dir)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .status()
        .expect("run the stellar CLI");
    assert!(status.success(), "stellar contract build failed");
    fs::read(out_dir.join("rs_soroban_ultrahonk.wasm")).expect("built Wasm")
});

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
    let mut rows = Vec::new();
    for &flavour in FLAVOURS {
        for name in circuits() {
            let fixture = Fixture::load(&name, flavour);
            let log_n = fixture.bb_values.log_n();
            let public_input_count = fixture.public_inputs.len() / WORD;
            let proof_len = fixture.proof.len();
            let fold = !fixture.bb_values.flag("shplemini.pairingPointsDefault");

            let env = Env::default();
            env.cost_estimate().enforce_resource_limits(limits.clone());
            let (proof, vk, public_inputs) = fixture.into_bytes(&env);
            let contract_id = env.register(WASM.as_slice(), (vk,));
            let client = UltraHonkVerifierContractClient::new(&env, &contract_id);

            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                client.try_verify_proof(&public_inputs, &proof)
            }))
            .unwrap_or_else(|_| panic!("{flavour:?} {name}: verify_proof panicked"));
            assert_eq!(result, Ok(Ok(())), "{flavour:?} {name}");
            assert!(
                env.cost_estimate()
                    .budget()
                    .tracker(ContractCostType::WasmInsnExec)
                    .iterations
                    > 0,
                "{flavour:?} {name}: not run in the Wasm VM"
            );
            let used = env.cost_estimate().resources();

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
    assert!(!rows.is_empty());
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
}

/// Measures the deploy and `verify_proof` calls of every proof in the optimised Wasm, with
/// limits off. With `$COSTS_OUT` set, writes one `circuit flavour result deploy verify` row
/// of instructions per proof there.
#[test]
#[ignore = "cost measurement; the Costs job runs it"]
fn verify_proof_costs() {
    let mut rows = String::new();
    let mut failures = Vec::new();
    for &flavour in FLAVOURS {
        for name in circuits() {
            let env = Env::default();
            env.cost_estimate().disable_resource_limits();
            let (proof, vk, public_inputs) = Fixture::load(&name, flavour).into_bytes(&env);
            let contract_id = env.register(WASM.as_slice(), (vk,));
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
    let layout = Layout::new(Flavour::NonZk, fixture.bb_values.log_n());
    let (proof, vk, public_inputs) = fixture.into_bytes(&env);

    let contract_id = env.register(UltraHonkVerifierContract, (vk.clone(),));

    // Last byte of sumcheck_univariates[0][0].
    let byte = (layout.offset(Region::Univariates, 0) + WORD - 1) as u32;
    let mut bad_proof = proof.clone();
    bad_proof.set(byte, proof.get(byte).unwrap() ^ 0x01);
    let verifier = UltraHonkVerifier::new(&env, Flavour::NonZk, &vk).unwrap();
    assert_eq!(
        verifier.verify(&bad_proof, &public_inputs),
        Err(VerifyError::SumcheckFailed)
    );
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
