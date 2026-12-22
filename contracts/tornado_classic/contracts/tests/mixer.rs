use soroban_env_host::DiagnosticLevel;
use soroban_poseidon::{poseidon2_hash, Field};
use soroban_sdk::{
    crypto::BnScalar, testutils::Address as TestAddress, Address, Bytes, BytesN, Env,
    Vec as SorobanVec, U256,
};

use std::{
    fs,
    path::Path,
    process::Command,
    sync::{Mutex, OnceLock},
};

use rs_soroban_ultrahonk::{Flavour, UltraHonkVerifierContract};
use tornado_classic_contracts::mixer::{MixerContract, MixerContractClient, MixerError};

const TREE_DEPTH_TEST: u32 = 20;

fn verify_lock() -> &'static Mutex<()> {
    static LOCK: OnceLock<Mutex<()>> = OnceLock::new();
    LOCK.get_or_init(|| Mutex::new(()))
}

fn vk_bytes(env: &Env) -> Bytes {
    Bytes::from_slice(
        env,
        include_bytes!("../../../../circuits/tornado/fixtures/vk"),
    )
}

/// `nullifier` and `secret` in `circuits/tornado/Prover.toml`.
const NULLIFIER: u64 = 6364136223846793006;
const SECRET: u64 = 13885033948157127959;

/// The two deposits behind the fixture proof, which spends the second. The proof's root
/// matches only after both, in this order.
fn fixture_deposits(env: &Env) -> [BytesN<32>; 2] {
    let second = hash2(env, &be32_from_u64(NULLIFIER), &be32_from_u64(SECRET));
    [be32_from_u64(1), second].map(|leaf| BytesN::from_array(env, &leaf))
}

fn deposit_all(env: &Env, mixer_id: &Address, commitments: &[BytesN<32>]) {
    for commitment in commitments {
        env.as_contract(mixer_id, || {
            MixerContract::deposit(env.clone(), commitment.clone())
        })
        .unwrap();
    }
}

fn be32_from_u64(x: u64) -> [u8; 32] {
    let mut a = [0u8; 32];
    a[24..32].copy_from_slice(&x.to_be_bytes());
    a
}

fn hash2(env: &Env, a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    let a_bytes = Bytes::from_array(env, a);
    let b_bytes = Bytes::from_array(env, b);
    let modulus = <BnScalar as Field>::modulus(env);
    let mut inputs = SorobanVec::new(env);
    inputs.push_back(U256::from_be_bytes(env, &a_bytes).rem_euclid(&modulus));
    inputs.push_back(U256::from_be_bytes(env, &b_bytes).rem_euclid(&modulus));
    let out = poseidon2_hash::<4, BnScalar>(env, &inputs);
    let out_bytes = out.to_be_bytes();
    let mut out_arr = [0u8; 32];
    out_bytes.copy_into_slice(&mut out_arr);
    out_arr
}

fn zero_at(env: &Env, level: u32) -> [u8; 32] {
    let mut z = [0u8; 32];
    for _ in 0..level {
        let zz = z;
        z = hash2(env, &zz, &zz);
    }
    z
}

fn frontier_root_from_leaves(env: &Env, leaves: &[[u8; 32]], depth: u32) -> [u8; 32] {
    let mut frontier: Vec<Option<[u8; 32]>> = vec![None; depth as usize];
    let mut root = zero_at(env, depth);
    for (i, leaf) in leaves.iter().enumerate() {
        let idx = i as u32;
        let mut cur = *leaf;
        let mut level = 0u32;
        while level < depth {
            let bit = (idx >> level) & 1;
            if bit == 0 {
                frontier[level as usize] = Some(cur);
                let z = zero_at(env, level);
                cur = hash2(env, &cur, &z);
            } else {
                let left = frontier[level as usize]
                    .as_ref()
                    .copied()
                    .unwrap_or_else(|| zero_at(env, level));
                cur = hash2(env, &left, &cur);
            }
            level += 1;
        }
        root = cur;
    }
    root
}

fn register_verifier(env: &Env, vk_bytes: &Bytes) -> Address {
    env.register(UltraHonkVerifierContract, (vk_bytes.clone(), Flavour::Zk))
}
fn register_mixer(env: &Env, verifier: Address) -> Address {
    env.register(MixerContract, (verifier,))
}

/// Builds the optimised Wasm of a workspace contract with the stellar CLI.
fn build_wasm(package: &str) -> Vec<u8> {
    let out_dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(package);
    let status = Command::new("stellar")
        .args(["contract", "build", "--optimize", "--package", package])
        .arg("--out-dir")
        .arg(&out_dir)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .status()
        .expect("run the stellar CLI");
    assert!(status.success(), "stellar contract build failed");
    let file = format!("{}.wasm", package.replace('-', "_"));
    fs::read(out_dir.join(file)).expect("built Wasm")
}

/// Deposits a sequence of leaves and checks the contract frontier updates match a reference implementation.
#[test]
fn merkle_frontier_updates_root_matches_reference() {
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let _ = env.host().set_diagnostic_level(DiagnosticLevel::None);
    let verifier_id = <Address as TestAddress>::generate(&env);
    let mixer_id: Address = register_mixer(&env, verifier_id);

    let mut leaves: Vec<[u8; 32]> = Vec::new();
    for i in 0u64..8 {
        let a = be32_from_u64(i);
        let b = be32_from_u64(i + 100);
        leaves.push(hash2(&env, &a, &b));
    }

    for (n, leaf) in leaves.iter().enumerate() {
        env.as_contract(&mixer_id, || {
            MixerContract::deposit(env.clone(), BytesN::from_array(&env, leaf))
        })
        .unwrap();
        let onchain_root = env
            .as_contract(&mixer_id, || MixerContract::get_root(env.clone()))
            .unwrap();
        let expected_root = frontier_root_from_leaves(&env, &leaves[0..=n], TREE_DEPTH_TEST);
        assert_eq!(onchain_root, BytesN::from_array(&env, &expected_root));
    }
}

/// Deposits, withdraws, then confirms that a second withdrawal is rejected.
#[test]
fn mixer_withdraw_and_double_spend_rejected() {
    let _guard = verify_lock().lock().unwrap();
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let _ = env.host().set_diagnostic_level(DiagnosticLevel::None);

    // Artifacts
    let vk_bin: &[u8] = include_bytes!("../../../../circuits/tornado/fixtures/vk");
    let proof_bin: &[u8] = include_bytes!("../../../../circuits/tornado/fixtures/zk.proof");
    let pub_inputs_bin: &[u8] =
        include_bytes!("../../../../circuits/tornado/fixtures/public_inputs");

    let vk_bytes: Bytes = Bytes::from_slice(&env, vk_bin);
    // Register contracts
    let verifier_id: Address = register_verifier(&env, &vk_bytes);
    let mixer_id: Address = register_mixer(&env, verifier_id.clone());

    deposit_all(&env, &mixer_id, &fixture_deposits(&env));

    let proof_bytes: Bytes = Bytes::from_slice(&env, proof_bin);
    let public_inputs: Bytes = Bytes::from_slice(&env, pub_inputs_bin);

    env.as_contract(&mixer_id, || {
        MixerContract::withdraw(env.clone(), public_inputs.clone(), proof_bytes.clone())
    })
    .expect("withdraw ok");
    let nf = BytesN::from_array(&env, pub_inputs_bin[32..64].try_into().unwrap());
    assert!(env.as_contract(&mixer_id, || {
        MixerContract::is_nullifier_used(env.clone(), nf)
    }));

    // Double-spend attempt with same nullifier must fail
    let err = env
        .as_contract(&mixer_id, || {
            MixerContract::withdraw(env.clone(), public_inputs.clone(), proof_bytes.clone())
        })
        .expect_err("expected error");
    assert_eq!(err as u32, MixerError::NullifierUsed as u32);
}

/// Verifies that tampering with public inputs causes the withdraw to fail and leaves the nullifier unused.
#[test]
fn withdraw_rejects_invalid_public_inputs() {
    let _guard = verify_lock().lock().unwrap();
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let _ = env.host().set_diagnostic_level(DiagnosticLevel::None);

    let vk_bin: &[u8] = include_bytes!("../../../../circuits/tornado/fixtures/vk");
    let proof_bin: &[u8] = include_bytes!("../../../../circuits/tornado/fixtures/zk.proof");
    let pub_inputs_bin: &[u8] =
        include_bytes!("../../../../circuits/tornado/fixtures/public_inputs");

    let vk_bytes: Bytes = Bytes::from_slice(&env, vk_bin);
    let verifier_id: Address = register_verifier(&env, &vk_bytes);
    let mixer_id: Address = register_mixer(&env, verifier_id.clone());

    deposit_all(&env, &mixer_id, &fixture_deposits(&env));

    let proof_bytes: Bytes = Bytes::from_slice(&env, proof_bin);
    let mut corrupted_inputs = pub_inputs_bin.to_vec();
    corrupted_inputs[63] ^= 0x01;
    let public_inputs: Bytes = Bytes::from_slice(&env, &corrupted_inputs);
    let err = env
        .as_contract(&mixer_id, || {
            MixerContract::withdraw(env.clone(), public_inputs.clone(), proof_bytes.clone())
        })
        .expect_err("expected verification failure");
    assert_eq!(err as u32, MixerError::VerificationFailed as u32);

    let mut nf_arr = [0u8; 32];
    nf_arr.copy_from_slice(&pub_inputs_bin[32..64]);
    let nf_from_proof = BytesN::from_array(&env, &nf_arr);
    let used = env.as_contract(&mixer_id, || {
        MixerContract::is_nullifier_used(env.clone(), nf_from_proof.clone())
    });
    assert!(!used, "nullifier should remain unused after invalid inputs");
}

/// Verifies that public inputs shorter than 64 bytes are rejected with InvalidPublicInputs.
#[test]
fn withdraw_rejects_short_public_inputs() {
    let _guard = verify_lock().lock().unwrap();
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let _ = env.host().set_diagnostic_level(DiagnosticLevel::None);

    let vk_bin: &[u8] = include_bytes!("../../../../circuits/tornado/fixtures/vk");
    let proof_bin: &[u8] = include_bytes!("../../../../circuits/tornado/fixtures/zk.proof");

    let vk_bytes: Bytes = Bytes::from_slice(&env, vk_bin);
    let verifier_id: Address = register_verifier(&env, &vk_bytes);
    let mixer_id: Address = register_mixer(&env, verifier_id.clone());

    let commitment = BytesN::from_array(&env, &[0x22; 32]);
    env.as_contract(&mixer_id, || {
        MixerContract::deposit(env.clone(), commitment)
    })
    .unwrap();

    let proof_bytes: Bytes = Bytes::from_slice(&env, proof_bin);
    let short_inputs = Bytes::from_slice(&env, &[0u8; 63]);

    let err = env
        .as_contract(&mixer_id, || {
            MixerContract::withdraw(env.clone(), short_inputs.clone(), proof_bytes.clone())
        })
        .expect_err("expected InvalidPublicInputs");
    assert_eq!(err as u32, MixerError::InvalidPublicInputs as u32);
}

/// Verifies that public inputs longer than 64 bytes are rejected with InvalidPublicInputs.
#[test]
fn withdraw_rejects_long_public_inputs() {
    let _guard = verify_lock().lock().unwrap();
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let _ = env.host().set_diagnostic_level(DiagnosticLevel::None);

    let vk_bin: &[u8] = include_bytes!("../../../../circuits/tornado/fixtures/vk");
    let proof_bin: &[u8] = include_bytes!("../../../../circuits/tornado/fixtures/zk.proof");

    let vk_bytes: Bytes = Bytes::from_slice(&env, vk_bin);
    let verifier_id: Address = register_verifier(&env, &vk_bytes);
    let mixer_id: Address = register_mixer(&env, verifier_id.clone());

    let commitment = BytesN::from_array(&env, &[0x22; 32]);
    env.as_contract(&mixer_id, || {
        MixerContract::deposit(env.clone(), commitment)
    })
    .unwrap();

    let proof_bytes: Bytes = Bytes::from_slice(&env, proof_bin);
    let long_inputs = Bytes::from_slice(&env, &[0u8; 65]);

    let err = env
        .as_contract(&mixer_id, || {
            MixerContract::withdraw(env.clone(), long_inputs.clone(), proof_bytes.clone())
        })
        .expect_err("expected InvalidPublicInputs");
    assert_eq!(err as u32, MixerError::InvalidPublicInputs as u32);
}

/// Confirms withdraw fails if the proof root differs from the stored root and does not consume the nullifier.
#[test]
fn withdraw_rejects_root_mismatch() {
    let _guard = verify_lock().lock().unwrap();
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let _ = env.host().set_diagnostic_level(DiagnosticLevel::None);

    let proof_bin: &[u8] = include_bytes!("../../../../circuits/tornado/fixtures/zk.proof");
    let pub_inputs_bin: &[u8] =
        include_bytes!("../../../../circuits/tornado/fixtures/public_inputs");

    let vk_bytes: Bytes = vk_bytes(&env);
    let verifier_id: Address = register_verifier(&env, &vk_bytes);
    let mixer_id: Address = register_mixer(&env, verifier_id.clone());

    deposit_all(&env, &mixer_id, &fixture_deposits(&env));
    // A later deposit makes the proof's root stale.
    let later = BytesN::from_array(&env, &[0x33; 32]);
    deposit_all(&env, &mixer_id, &[later]);

    let proof_bytes: Bytes = Bytes::from_slice(&env, proof_bin);
    let public_inputs: Bytes = Bytes::from_slice(&env, pub_inputs_bin);

    let err = env
        .as_contract(&mixer_id, || {
            MixerContract::withdraw(env.clone(), public_inputs.clone(), proof_bytes.clone())
        })
        .expect_err("expected root mismatch");
    assert_eq!(err as u32, MixerError::RootMismatch as u32);

    let mut nf_arr = [0u8; 32];
    nf_arr.copy_from_slice(&pub_inputs_bin[32..64]);
    let nf = BytesN::from_array(&env, &nf_arr);
    let spent = env.as_contract(&mixer_id, || {
        MixerContract::is_nullifier_used(env.clone(), nf.clone())
    });
    assert!(!spent, "nullifier should remain unused after root mismatch");
}

/// Prints the cost of a deposit and a withdrawal in the optimised Wasm, with limits off.
#[test]
#[ignore = "cost measurement; run it by hand with the stellar CLI on PATH"]
fn mixer_costs() {
    let env = Env::default();
    env.cost_estimate().disable_resource_limits();
    let verifier = build_wasm("rs-soroban-ultrahonk");
    let verifier_id = env.register(verifier.as_slice(), (vk_bytes(&env), Flavour::Zk));
    let mixer = build_wasm("tornado_classic_contracts");
    let mixer_id = env.register(mixer.as_slice(), (verifier_id,));
    let client = MixerContractClient::new(&env, &mixer_id);
    let print_cost = |call: &str| {
        let used = env.cost_estimate().resources();
        println!(
            "{call}: {} instructions, {} memory bytes",
            used.instructions, used.mem_bytes
        );
    };

    for commitment in fixture_deposits(&env) {
        client.deposit(&commitment);
        print_cost("deposit");
    }

    let proof = include_bytes!("../../../../circuits/tornado/fixtures/zk.proof");
    let public_inputs = include_bytes!("../../../../circuits/tornado/fixtures/public_inputs");
    client.withdraw(
        &Bytes::from_slice(&env, public_inputs),
        &Bytes::from_slice(&env, proof),
    );
    print_cost("withdraw");
}

#[test]
fn deposit_rejects_duplicate_commitment() {
    let env = Env::default();
    env.cost_estimate().budget().reset_unlimited();
    let _ = env.host().set_diagnostic_level(DiagnosticLevel::None);
    let verifier_id = <Address as TestAddress>::generate(&env);
    let mixer_id: Address = register_mixer(&env, verifier_id);

    let cm = BytesN::from_array(&env, &[0x55; 32]);
    env.as_contract(&mixer_id, || {
        MixerContract::deposit(env.clone(), cm.clone())
    })
    .expect("first deposit ok");

    let err = env
        .as_contract(&mixer_id, || {
            MixerContract::deposit(env.clone(), cm.clone())
        })
        .expect_err("expected duplicate commitment error");
    assert_eq!(err as u32, MixerError::CommitmentExists as u32);
}
