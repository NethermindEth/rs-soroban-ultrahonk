use rs_soroban_ultrahonk::{UltraHonkVerifierContract, UltraHonkVerifierContractClient};
use soroban_sdk::testutils::cost_estimate::{
    InvocationResourceLimits, NetworkInvocationResourceLimits,
};
use soroban_sdk::xdr::ContractCostType;
use soroban_sdk::{symbol_short, Bytes, Env, IntoVal, InvokeError, TryFromVal};
use std::fs;
use std::path::Path;
use std::process::Command;
use std::sync::LazyLock;
use ultrahonk_soroban_verifier::BatchItem;
use ultrahonk_test_utils::{
    circuits, Fixture, Flavour, Harness, VerifyError, RECURSIVE_CIRCUIT, WORD,
};

fn register_client<'a>(
    env: &'a Env,
    vk_bytes: &Bytes,
    flavour: Flavour,
) -> UltraHonkVerifierContractClient<'a> {
    let contract_id = env.register(UltraHonkVerifierContract, (vk_bytes.clone(), flavour));
    UltraHonkVerifierContractClient::new(env, &contract_id)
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
        .args(if cfg!(feature = "experimental-recursive-batch") {
            &["--features", "experimental-recursive-batch"][..]
        } else {
            &[]
        })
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
    for flavour in Flavour::all() {
        for name in circuits() {
            let fixture = Fixture::load(&name, flavour);
            let log_n = fixture.bb_values.log_n();
            let public_input_count = fixture.public_inputs.len() / WORD;
            let proof_len = fixture.proof.len();
            let fold = !fixture.bb_values.flag("shplemini.pairingPointsDefault");

            let env = Env::default();
            env.cost_estimate().enforce_resource_limits(limits.clone());
            let (proof, vk, public_inputs) = fixture.into_bytes(&env);
            let contract_id = env.register(WASM.as_slice(), (vk, flavour));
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

/// Measures the deploy and `verify_proof` calls of every proof in the optimised Wasm, and what
/// one more copy of it adds to a `verify_batch` call, with limits off. With `$COSTS_OUT` set,
/// writes one `circuit flavour result deploy verify extra_in_batch` row of instructions per
/// proof there.
#[test]
#[ignore = "cost measurement; the Costs job runs it"]
fn verify_proof_costs() {
    let mut rows = String::new();
    let mut failures = Vec::new();
    for flavour in Flavour::all() {
        for name in circuits() {
            let env = Env::default();
            env.cost_estimate().disable_resource_limits();
            let (proof, vk, public_inputs) = Fixture::load(&name, flavour).into_bytes(&env);
            let contract_id = env.register(WASM.as_slice(), (vk, flavour));
            let deploy = env.cost_estimate().resources();
            let client = UltraHonkVerifierContractClient::new(&env, &contract_id);
            let result = client.try_verify_proof(&public_inputs, &proof);
            let verify = env.cost_estimate().resources();

            let mut outcome = match &result {
                Ok(Ok(())) => "Ok".to_owned(),
                Err(Ok(e)) => format!("{e:?}"),
                other => format!("{other:?}"),
            };
            // Three proofs minus two leaves out what a batch pays once.
            let mut batch = |n: usize| {
                let item = BatchItem {
                    proof: proof.clone(),
                    public_inputs: public_inputs.clone(),
                };
                let items = soroban_sdk::Vec::from_iter(&env, std::iter::repeat_n(item, n));
                let result = client.try_verify_batch(&items);
                if outcome == "Ok" && result != Ok(Ok(())) {
                    outcome = format!("batch of {n}: {result:?}");
                }
                env.cost_estimate().resources().instructions
            };
            let extra = batch(3) - batch(2);
            if outcome != "Ok" {
                failures.push(format!("{flavour:?} {name}: {outcome}"));
            }
            let (d, v) = (deploy.instructions, verify.instructions);
            println!(
                "{flavour:?} {name}: deploy {d} instructions, {} memory bytes; \
                 verify {v} instructions, {} memory bytes; \
                 one more proof in a batch {extra} instructions",
                deploy.mem_bytes, verify.mem_bytes
            );
            rows.push_str(&format!(
                "{name}\t{flavour:?}\t{outcome}\t{d}\t{v}\t{extra}\n"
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

fn constructor_panic(vk: &[u8], flavour: Flavour) -> String {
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
    let msg = constructor_panic(&[], Flavour::NonZk);
    assert!(
        msg.contains("Error(Contract, #9101)"),
        "constructor should fail with InvalidLength (#9101), got: {msg}"
    );
}

#[test]
fn constructor_rejects_truncated_vk() {
    let vk_bytes_raw = Fixture::load_default(Flavour::NonZk).vk;
    let msg = constructor_panic(&vk_bytes_raw[..vk_bytes_raw.len() - 1], Flavour::NonZk);
    assert!(
        msg.contains("Error(Contract, #9101)"),
        "constructor should fail with InvalidLength (#9101), got: {msg}"
    );
}

#[test]
fn constructor_rejects_invalid_parameters() {
    let mut bad_vk = Fixture::load_default(Flavour::NonZk).vk;
    bad_vk[31] = 26;
    let msg = constructor_panic(&bad_vk, Flavour::NonZk);
    assert!(
        msg.contains("Error(Contract, #9102)"),
        "constructor should fail with InvalidParameters (#9102), got: {msg}"
    );
}

#[test]
fn constructor_rejects_invalid_point() {
    let mut bad_vk = Fixture::load_default(Flavour::NonZk).vk;
    bad_vk[1887] ^= 0x01;
    let msg = constructor_panic(&bad_vk, Flavour::NonZk);
    assert!(
        msg.contains("Error(Contract, #9103)"),
        "constructor should fail with InvalidPoint (#9103), got: {msg}"
    );
}

#[test]
fn constructor_stores_every_fixture_vk() {
    for name in circuits() {
        let env = Env::default();
        env.cost_estimate().budget().reset_unlimited();
        let vk = Bytes::from_slice(&env, &Fixture::load(&name, Flavour::NonZk).vk);
        let client = register_client(&env, &vk, Flavour::NonZk);
        assert_eq!(client.vk_bytes(), vk, "{name}");
    }
}

// =========================================================================
// Proof flavour
// =========================================================================

/// Deploys every circuit's key with `deployed` and sends it both proofs. The
/// proof of the deployed flavour must verify, and the proof of the other
/// flavour must be rejected for its length.
fn assert_flavour_is_enforced(deployed: Flavour, rejected: Flavour) {
    for name in circuits() {
        let env = Env::default();
        env.cost_estimate().budget().reset_unlimited();
        let (good, vk, public_inputs) = Fixture::load(&name, deployed).into_bytes(&env);
        let (bad, ..) = Fixture::load(&name, rejected).into_bytes(&env);
        let client = register_client(&env, &vk, deployed);
        assert_eq!(client.flavour(), deployed, "{name}");

        assert_eq!(
            client.try_verify_proof(&public_inputs, &bad),
            Err(Ok(VerifyError::ProofLength)),
            "{name}: {rejected:?} proof"
        );
        assert_eq!(
            client.try_verify_proof(&public_inputs, &good),
            Ok(Ok(())),
            "{name}: {deployed:?} proof"
        );
        assert_eq!(client.flavour(), deployed, "{name}");
        assert_eq!(client.vk_bytes(), vk, "{name}");
    }
}

#[test]
fn non_zk_instance_rejects_zk_proofs() {
    assert_flavour_is_enforced(Flavour::NonZk, Flavour::Zk);
}

#[test]
fn zk_instance_rejects_non_zk_proofs() {
    assert_flavour_is_enforced(Flavour::Zk, Flavour::NonZk);
}

// =========================================================================
// Verify-method negative tests
// =========================================================================

#[test]
fn verify_proof_with_bad_proof_length_fails() {
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let (_, vk, public_inputs) = Fixture::load_default(Flavour::NonZk).into_bytes(&env);

    let contract_id = env.register(UltraHonkVerifierContract, (vk.clone(), Flavour::NonZk));

    let bad_proof = Bytes::from_slice(&env, &[0u8; 10]);
    let err = env
        .as_contract(&contract_id, || {
            UltraHonkVerifierContract::verify_proof(
                env.clone(),
                public_inputs.clone(),
                bad_proof.clone(),
            )
        })
        .expect_err("expected ProofLength");
    assert_eq!(err as u32, 9201);
}

/// A stored entry of another shape traps and is never used to verify.
#[test]
fn verify_proof_traps_on_a_malformed_stored_verifier() {
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let (proof, vk, public_inputs) = Fixture::load_default(Flavour::NonZk).into_bytes(&env);
    let client = register_client(&env, &vk, Flavour::NonZk);

    // The raw key, without the flavour and the hash.
    env.as_contract(&client.address, || {
        env.storage()
            .instance()
            .set(&symbol_short!("verifier"), &vk)
    });
    assert_eq!(
        client.try_verify_proof(&public_inputs, &proof),
        Err(Err(InvokeError::Abort))
    );
}

/// A mutation in the first sumcheck word must reach the sumcheck verifier.
fn assert_mutated_proof_fails(flavour: Flavour) {
    let harness = Harness::default(flavour);
    let bad_proof = harness.proof_with_changed_first_univariate();
    assert_eq!(
        harness.verify_proof(&bad_proof),
        VerifyError::SumcheckFailed
    );

    let vk = harness.bytes(&harness.fixture.vk);
    let public_inputs = harness.bytes(&harness.fixture.public_inputs);
    let client = register_client(&harness.env, &vk, flavour);
    assert_eq!(
        client.try_verify_proof(&public_inputs, &harness.bytes(&bad_proof)),
        Err(Ok(VerifyError::SumcheckFailed))
    );
}

#[test]
fn verify_proof_with_mutated_proof_fails() {
    assert_mutated_proof_fails(Flavour::NonZk);
}

#[test]
fn verify_proof_with_mutated_zk_proof_fails() {
    assert_mutated_proof_fails(Flavour::Zk);
}

#[test]
fn recursive_batch_uses_the_selected_schedule_in_wasm() {
    check_recursive_batch_schedule(true);
}

#[test]
fn native_batch_uses_the_contract_feature() {
    // Native tests share Cargo's dependency graph with the verifier.
    check_recursive_batch_schedule(false);
}

fn check_recursive_batch_schedule(wasm: bool) {
    // Both schedules accept the same fixture. The MSM count distinguishes
    // two shared sums from two individual openings followed by two sums.
    let expected_msms = if cfg!(feature = "experimental-recursive-batch") {
        2
    } else {
        4
    };
    for flavour in Flavour::all() {
        let env = Env::default();
        env.cost_estimate()
            .enforce_resource_limits(InvocationResourceLimits::mainnet());
        let (proof, vk, public_inputs) = Fixture::load(RECURSIVE_CIRCUIT, flavour).into_bytes(&env);
        let client = if wasm {
            let id = env.register(WASM.as_slice(), (vk, flavour));
            UltraHonkVerifierContractClient::new(&env, &id)
        } else {
            register_client(&env, &vk, flavour)
        };
        let item = BatchItem {
            proof,
            public_inputs,
        };
        client.verify_batch(&soroban_sdk::Vec::from_array(&env, [item.clone(), item]));

        let calls = |ty| env.cost_estimate().budget().tracker(ty).iterations;
        assert_eq!(
            calls(ContractCostType::WasmInsnExec) > 0,
            wasm,
            "{flavour:?}"
        );
        assert_eq!(
            calls(ContractCostType::Bn254G1Msm),
            expected_msms,
            "{flavour:?}"
        );
        assert_eq!(calls(ContractCostType::Bn254Pairing), 1, "{flavour:?}");
    }
}

#[test]
fn batch_rejects_invalid_items_at_either_position() {
    for flavour in Flavour::all() {
        let env = Env::default();
        env.cost_estimate().disable_resource_limits();
        let (proof, vk, public_inputs) = Fixture::load_default(flavour).into_bytes(&env);
        let id = env.register(WASM.as_slice(), (vk, flavour));
        let client = UltraHonkVerifierContractClient::new(&env, &id);
        let mut items = soroban_sdk::Vec::new(&env);
        assert_eq!(
            client.try_verify_batch(&items),
            Err(Ok(VerifyError::InvalidBatch))
        );
        let valid = BatchItem {
            proof,
            public_inputs,
        };
        let empty_proof = BatchItem {
            proof: Bytes::new(&env),
            ..valid.clone()
        };
        items.push_back(empty_proof.clone());
        assert_eq!(
            client.try_verify_batch(&items),
            Err(Ok(VerifyError::ProofLength))
        );
        items.push_back(valid.clone());
        assert_eq!(
            client.try_verify_batch(&items),
            Err(Ok(VerifyError::ProofLength))
        );
        items.set(0, valid.clone());
        client.verify_batch(&items);

        let mut raw = items.to_vals();
        raw.set(1, 1u32.into_val(&env));
        let malformed = soroban_sdk::Vec::<BatchItem>::try_from_val(&env, raw.as_val()).unwrap();
        assert_eq!(
            client.try_verify_batch(&malformed.slice(1..)),
            Err(Ok(VerifyError::InvalidBatch))
        );
        assert_eq!(
            client.try_verify_batch(&malformed),
            Err(Ok(VerifyError::InvalidBatch))
        );

        items.set(1, empty_proof);
        assert_eq!(
            client.try_verify_batch(&items),
            Err(Ok(VerifyError::ProofLength))
        );
        items.set(
            1,
            BatchItem {
                public_inputs: Bytes::from_slice(&env, &[1]),
                ..valid
            },
        );
        assert_eq!(
            client.try_verify_batch(&items),
            Err(Ok(VerifyError::PublicInputsLength))
        );
    }
}

#[test]
#[ignore = "batch cost comparison in optimized Wasm"]
fn batch_costs() {
    let limits = InvocationResourceLimits::mainnet();
    println!("batch_csv,circuit,flavour,n,single_calls_cpu,batch_cpu,single_calls_mem,batch_mem,single_calls_fee,batch_fee,cpu_per_proof,fee_per_proof,cpu_saved_pct,within_cpu_memory");
    for flavour in Flavour::all() {
        for name in circuits() {
            let env = Env::default();
            env.cost_estimate().disable_resource_limits();
            let (proof, vk, public_inputs) = Fixture::load(&name, flavour).into_bytes(&env);
            let id = env.register(WASM.as_slice(), (vk, flavour));
            let client = UltraHonkVerifierContractClient::new(&env, &id);
            let mut items = soroban_sdk::Vec::new(&env);
            let (mut cpu, mut mem, mut fee) = (0, 0, 0);
            for n in 1..=16 {
                client.verify_proof(&public_inputs, &proof);
                let single = env.cost_estimate().resources();
                cpu += single.instructions;
                mem += single.mem_bytes;
                fee += env.cost_estimate().fee().total;
                items.push_back(BatchItem {
                    proof: proof.clone(),
                    public_inputs: public_inputs.clone(),
                });
                client.verify_batch(&items);
                let used = env.cost_estimate().resources();
                let batch_fee = env.cost_estimate().fee().total;
                assert!(
                    env.cost_estimate()
                        .budget()
                        .tracker(ContractCostType::WasmInsnExec)
                        .iterations
                        > 0
                );
                let fits =
                    used.instructions <= limits.instructions && used.mem_bytes <= limits.mem_bytes;
                println!("batch_csv,{name},{flavour:?},{n},{cpu},{},{mem},{},{fee},{batch_fee},{:.1},{:.2},{:.3},{fits}",
                    used.instructions, used.mem_bytes, used.instructions as f64 / n as f64,
                    batch_fee as f64 / n as f64, 100.0*(1.0-used.instructions as f64/cpu as f64));
                if !fits {
                    break;
                }
            }
        }
    }
}
