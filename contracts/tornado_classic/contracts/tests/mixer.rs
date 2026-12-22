use std::{fs, path::Path, process::Command};

use rs_soroban_ultrahonk::{Flavour, UltraHonkVerifierContract};
use soroban_poseidon::poseidon2_hash;
use soroban_sdk::{crypto::BnScalar, vec, Bytes, BytesN, Env, U256};
use tornado_classic_contracts::mixer::{MixerContract, MixerContractClient, MixerError};
use ultrahonk_test_utils::{test_env, Fixture};

const TREE_DEPTH: u32 = 20;

/// `nullifier` and `secret` in `circuits/tornado/Prover.toml`.
const NULLIFIER: u128 = 6364136223846793006;
const SECRET: u128 = 13885033948157127959;

/// Returns the ZK proof, the key and the public inputs of the tornado circuit.
fn fixture(env: &Env) -> (Bytes, Bytes, Bytes) {
    Fixture::load("tornado", Flavour::Zk).into_bytes(env)
}

/// Registers the verifier and an empty mixer.
fn setup() -> (Env, MixerContractClient<'static>) {
    let env = test_env();
    let (_, vk, _) = fixture(&env);
    let verifier = env.register(UltraHonkVerifierContract, (vk, Flavour::Zk));
    let mixer = env.register(MixerContract, (verifier,));
    let client = MixerContractClient::new(&env, &mixer);
    (env, client)
}

fn hash2(env: &Env, a: &U256, b: &U256) -> U256 {
    poseidon2_hash::<4, BnScalar>(env, &vec![env, a.clone(), b.clone()])
}

fn to_bytes32(value: &U256) -> BytesN<32> {
    value.to_be_bytes().try_into().unwrap()
}

/// The two deposits behind the fixture proof, which spends the second. The proof's root
/// matches only after both, in this order.
fn fixture_deposits(env: &Env) -> [BytesN<32>; 2] {
    let [first, nullifier, secret] = [1, NULLIFIER, SECRET].map(|x| U256::from_u128(env, x));
    [first, hash2(env, &nullifier, &secret)].map(|leaf| to_bytes32(&leaf))
}

fn nullifier_hash(public_inputs: &Bytes) -> BytesN<32> {
    public_inputs.slice(32..).try_into().unwrap()
}

/// Computes the root layer by layer, padding each odd layer with the empty subtree's hash.
fn reference_root(env: &Env, leaves: &[U256]) -> BytesN<32> {
    let mut layer = leaves.to_vec();
    let mut empty = U256::from_u32(env, 0);
    for _ in 0..TREE_DEPTH {
        if layer.len() % 2 == 1 {
            layer.push(empty.clone());
        }
        layer = layer
            .chunks(2)
            .map(|pair| hash2(env, &pair[0], &pair[1]))
            .collect();
        empty = hash2(env, &empty, &empty);
    }
    to_bytes32(&layer[0])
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

#[test]
fn deposit_updates_the_root() {
    let (env, client) = setup();
    let leaves: Vec<U256> = (1..=8).map(|x| U256::from_u32(&env, x)).collect();
    for n in 1..=leaves.len() {
        client.deposit(&to_bytes32(&leaves[n - 1]));
        assert_eq!(client.get_root(), Some(reference_root(&env, &leaves[..n])));
    }
}

#[test]
fn deposit_rejects_duplicate_commitment() {
    let (env, client) = setup();
    let commitment = BytesN::from_array(&env, &[0x55; 32]);
    client.deposit(&commitment);
    assert_eq!(
        client.try_deposit(&commitment),
        Err(Ok(MixerError::CommitmentExists))
    );
}

#[test]
fn mixer_withdraw_and_double_spend_rejected() {
    let (env, client) = setup();
    let (proof, _, public_inputs) = fixture(&env);
    for leaf in fixture_deposits(&env) {
        client.deposit(&leaf);
    }

    client.withdraw(&public_inputs, &proof);
    assert!(client.is_nullifier_used(&nullifier_hash(&public_inputs)));

    assert_eq!(
        client.try_withdraw(&public_inputs, &proof),
        Err(Ok(MixerError::NullifierUsed))
    );
}

#[test]
fn withdraw_rejects_tampered_public_inputs() {
    let (env, client) = setup();
    let (proof, _, public_inputs) = fixture(&env);
    for leaf in fixture_deposits(&env) {
        client.deposit(&leaf);
    }

    let mut tampered = public_inputs.clone();
    tampered.set(63, public_inputs.get(63).unwrap() ^ 0x01);
    assert_eq!(
        client.try_withdraw(&tampered, &proof),
        Err(Ok(MixerError::VerificationFailed))
    );
    for inputs in [&public_inputs, &tampered] {
        assert!(!client.is_nullifier_used(&nullifier_hash(inputs)));
    }
}

#[test]
fn withdraw_rejects_wrong_public_inputs_length() {
    let (env, client) = setup();
    let (proof, _, _) = fixture(&env);
    for len in [63, 65] {
        let public_inputs = Bytes::from_slice(&env, &[0; 65][..len]);
        assert_eq!(
            client.try_withdraw(&public_inputs, &proof),
            Err(Ok(MixerError::InvalidPublicInputs)),
            "{len} bytes"
        );
    }
}

#[test]
fn withdraw_rejects_stale_root() {
    let (env, client) = setup();
    let (proof, _, public_inputs) = fixture(&env);
    for leaf in fixture_deposits(&env) {
        client.deposit(&leaf);
    }
    client.deposit(&BytesN::from_array(&env, &[0x33; 32]));

    assert_eq!(
        client.try_withdraw(&public_inputs, &proof),
        Err(Ok(MixerError::RootMismatch))
    );
    assert!(!client.is_nullifier_used(&nullifier_hash(&public_inputs)));
}

/// Prints the cost of a deposit and a withdrawal in the optimised Wasm, with limits off.
#[test]
#[ignore = "cost measurement; run it by hand with the stellar CLI on PATH"]
fn mixer_costs() {
    let env = Env::default();
    env.cost_estimate().disable_resource_limits();
    let (proof, vk, public_inputs) = fixture(&env);
    let verifier = build_wasm("rs-soroban-ultrahonk");
    let verifier_id = env.register(verifier.as_slice(), (vk, Flavour::Zk));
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
    client.withdraw(&public_inputs, &proof);
    print_cost("withdraw");
}
