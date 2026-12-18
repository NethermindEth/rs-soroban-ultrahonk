use rs_soroban_ultrahonk::{
    Error, Flavour as ContractFlavour, UltraHonkVerifierContract, UltraHonkVerifierContractClient,
};
use soroban_sdk::testutils::cost_estimate::{
    InvocationResourceLimits, NetworkInvocationResourceLimits,
};
use soroban_sdk::xdr::ContractCostType;
use soroban_sdk::{Bytes, Env};
use std::fs;
use std::path::Path;
use std::process::Command;
use ultrahonk_soroban_verifier::{UltraHonkVerifier, VerifyError};
use ultrahonk_test_utils::{circuits, Fixture, Flavour, Layout, Region, WORD};

const FLAVOURS: &[Flavour] = &[
    Flavour::NonZk,
    #[cfg(feature = "zk")]
    Flavour::Zk,
];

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
    // Build the contract under test, so the rows never measure a stale or unoptimised Wasm.
    let out_dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("rs-soroban-ultrahonk");
    let mut build = Command::new("stellar");
    build.args([
        "contract",
        "build",
        "--optimize",
        "--package",
        "rs-soroban-ultrahonk",
    ]);
    if cfg!(feature = "zk") {
        build.args(["--features", "zk"]);
    }
    let status = build
        .arg("--out-dir")
        .arg(&out_dir)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .status()
        .expect("run the stellar CLI");
    assert!(status.success(), "stellar contract build failed");
    let wasm = fs::read(out_dir.join("rs_soroban_ultrahonk.wasm")).expect("built Wasm");

    let mut rows = Vec::new();
    for &flavour in FLAVOURS {
        let deployed = match flavour {
            Flavour::NonZk => ContractFlavour::NonZk,
            Flavour::Zk => ContractFlavour::Zk,
        };
        for name in circuits() {
            let fixture = Fixture::load(&name, flavour);
            let log_n = fixture.bb_values.log_n();
            let public_input_count = fixture.public_inputs.len() / WORD;
            let proof_len = fixture.proof.len();
            let fold = !fixture.bb_values.flag("shplemini.pairingPointsDefault");

            let env = Env::default();
            env.cost_estimate().enforce_resource_limits(limits.clone());
            let (proof, vk, public_inputs) = fixture.into_bytes(&env);
            let contract_id = env.register(wasm.as_slice(), (vk, deployed));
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

/// A mutation in the first sumcheck word must reach the sumcheck verifier.
fn assert_mutated_proof_fails(deployed: ContractFlavour, flavour: Flavour) {
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let fixture = Fixture::load_default(flavour);
    let layout = Layout::new(flavour, fixture.bb_values.log_n());
    let (proof, vk, public_inputs) = fixture.into_bytes(&env);
    let client = register_client(&env, &vk, deployed);

    // Last byte of sumcheck_univariates[0][0].
    let byte = (layout.offset(Region::Univariates, 0) + WORD - 1) as u32;
    let mut bad_proof = proof.clone();
    bad_proof.set(byte, proof.get(byte).unwrap() ^ 0x01);
    let verifier = UltraHonkVerifier::new(&env, flavour, &vk).unwrap();
    assert_eq!(
        verifier.verify(&bad_proof, &public_inputs),
        Err(VerifyError::SumcheckFailed)
    );
    assert_eq!(
        client.try_verify_proof(&public_inputs, &bad_proof),
        Err(Ok(Error::VerificationFailed))
    );
}

#[test]
fn verify_proof_with_mutated_proof_fails() {
    assert_mutated_proof_fails(ContractFlavour::NonZk, Flavour::NonZk);
}

#[cfg(feature = "zk")]
#[test]
fn verify_proof_with_mutated_zk_proof_fails() {
    assert_mutated_proof_fails(ContractFlavour::Zk, Flavour::Zk);
}
