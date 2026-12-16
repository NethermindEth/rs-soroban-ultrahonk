use ruint::{aliases::U256, uint};
use soroban_sdk::{testutils::Ledger, Bytes, Env};
use ultrahonk_soroban_verifier::types::{VerificationKey, Wire};
use ultrahonk_soroban_verifier::{Flavour, UltraHonkVerifier, VkLoadError};
use ultrahonk_test_utils::{circuits, Fixture};

const VK_BYTES: usize = 1888;
const FIRST_POINT: usize = 96;
/// BN254 base-field modulus `Q` of bb's Solidity verifier.
const P: U256 = uint!(0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47_U256);

/// bb v6.1.0: honk_contract.hpp, verifyShplemini, `commitments[1..=28]`.
const WIRES: [Wire; 28] = [
    Wire::Sigma1,
    Wire::Sigma2,
    Wire::Sigma3,
    Wire::Sigma4,
    Wire::Id1,
    Wire::Id2,
    Wire::Id3,
    Wire::Id4,
    Wire::LagrangeFirst,
    Wire::LagrangeLast,
    Wire::QLookup,
    Wire::Table1,
    Wire::Table2,
    Wire::Table3,
    Wire::Table4,
    Wire::Qm,
    Wire::Qr,
    Wire::Qo,
    Wire::Qc,
    Wire::Ql,
    Wire::Q4,
    Wire::QArith,
    Wire::QRange,
    Wire::QElliptic,
    Wire::QMemory,
    Wire::QNnf,
    Wire::QPoseidon2External,
    Wire::QPoseidon2Internal,
];

fn test_env() -> Env {
    let env = Env::default();
    env.ledger().set_protocol_version(28);
    env.cost_estimate().budget().reset_unlimited();
    env
}

fn load(env: &Env, vk: &[u8]) -> Result<VerificationKey, VkLoadError> {
    UltraHonkVerifier::new(env, Flavour::NonZk, &Bytes::from_slice(env, vk)).map(|v| v.vk().clone())
}

fn reserialise(vk: &VerificationKey) -> Vec<u8> {
    let mut out = Vec::with_capacity(VK_BYTES);
    for word in [
        vk.log_circuit_size,
        vk.num_public_inputs,
        vk.pub_inputs_offset,
    ] {
        out.extend([0u8; 24]);
        out.extend(word.to_be_bytes());
    }
    for point in &vk.commitments {
        out.extend(point.to_bytes());
    }
    out
}

fn simple_circuit_vk() -> Vec<u8> {
    Fixture::load("simple_circuit", Flavour::NonZk).vk
}

fn with(vk: &[u8], at: usize, bytes: &[u8]) -> Vec<u8> {
    let mut out = vk.to_vec();
    out[at..at + bytes.len()].copy_from_slice(bytes);
    out
}

#[test]
fn every_fixture_vk_loads() {
    let env = test_env();
    for name in circuits() {
        for flavour in [Flavour::NonZk, Flavour::Zk] {
            let f = Fixture::load(&name, flavour);
            let v = UltraHonkVerifier::new(&env, flavour, &Bytes::from_slice(&env, &f.vk))
                .unwrap_or_else(|e| panic!("{name} {flavour:?}: {e:?}"));
            assert_eq!(v.flavour(), flavour);
            let vk = v.vk();
            assert_eq!(
                vk.log_circuit_size,
                f.reference.log_n() as u64,
                "{name} {flavour:?}"
            );
            // bb's verify: publicInputs.length == publicInputsSize - PAIRING_POINTS_SIZE (8).
            assert_eq!(
                vk.num_public_inputs,
                (f.public_inputs.len() / 32 + 8) as u64,
                "{name} {flavour:?}"
            );
            assert_eq!(vk.pub_inputs_offset, 5, "{name}");
            assert_eq!(
                reserialise(vk),
                f.vk,
                "{name} {flavour:?}: not re-serialised"
            );
        }
    }
}

#[test]
fn vk_points_match_bb() {
    let env = test_env();
    for name in circuits() {
        let f = Fixture::load(&name, Flavour::NonZk);
        let vk = load(&env, &f.vk).unwrap();
        let commitments = f.reference.points("shplemini.commitments");
        for (i, wire) in WIRES.into_iter().enumerate() {
            assert_eq!(
                vk.commitment(wire).unwrap().to_bytes(),
                commitments[1 + i],
                "{name} {wire:?}"
            );
        }
    }
}

#[test]
fn vk_hash_equals_bb_for_every_fixture() {
    let env = test_env();
    for name in circuits() {
        for flavour in [Flavour::NonZk, Flavour::Zk] {
            let f = Fixture::load(&name, flavour);
            let v = UltraHonkVerifier::new(&env, flavour, &Bytes::from_slice(&env, &f.vk)).unwrap();
            assert_eq!(
                v.vk_hash().to_bytes(),
                f.reference.word("meta.vkHash"),
                "{name} {flavour:?}"
            );
        }
    }
}

#[test]
fn every_length_but_1888_is_rejected() {
    let env = test_env();
    let raw = simple_circuit_vk();
    for len in 0..=VK_BYTES + 2 {
        let mut vk = raw.clone();
        vk.resize(len, 0);
        let got = load(&env, &vk).err();
        if len == VK_BYTES {
            assert_eq!(got, None);
        } else {
            assert_eq!(got, Some(VkLoadError::InvalidLength), "length {len}");
        }
    }
}

#[test]
fn log_n_zero_is_rejected() {
    let env = test_env();
    let vk = with(&simple_circuit_vk(), 31, &[0]);
    assert_eq!(load(&env, &vk).err(), Some(VkLoadError::InvalidParameters));
}

#[test]
fn log_n_above_25_is_rejected() {
    let env = test_env();
    let vk = with(&simple_circuit_vk(), 31, &[26]);
    assert_eq!(load(&env, &vk).err(), Some(VkLoadError::InvalidParameters));
}

#[test]
fn log_n_25_loads() {
    let env = test_env();
    let vk = with(&simple_circuit_vk(), 31, &[25]);
    assert_eq!(load(&env, &vk).unwrap().log_circuit_size, 25);
}

#[test]
fn header_high_bytes_are_rejected() {
    let env = test_env();
    let raw = simple_circuit_vk();
    for w in 0..3 {
        for (at, byte) in [(32 * w, 0x80), (32 * w + 23, 0x01)] {
            assert_eq!(
                load(&env, &with(&raw, at, &[byte])).err(),
                Some(VkLoadError::InvalidParameters),
                "byte {at}"
            );
        }
    }
}

#[test]
fn offset_other_than_5_is_rejected() {
    let env = test_env();
    let raw = simple_circuit_vk();
    for offset in [4, 6, u64::MAX] {
        assert_eq!(
            load(&env, &with(&raw, 88, &offset.to_be_bytes())).err(),
            Some(VkLoadError::InvalidParameters),
            "offset {offset}"
        );
    }
}

#[test]
fn public_input_count_below_8_is_rejected() {
    let env = test_env();
    let vk = with(&simple_circuit_vk(), 63, &[7]);
    assert_eq!(load(&env, &vk).err(), Some(VkLoadError::InvalidParameters));
}

#[test]
fn public_input_count_8_loads() {
    let env = test_env();
    let vk = with(&simple_circuit_vk(), 63, &[8]);
    assert_eq!(load(&env, &vk).unwrap().num_public_inputs, 8);
}

#[test]
fn coordinate_at_or_above_p_is_rejected() {
    let env = test_env();
    let raw = simple_circuit_vk();
    for i in 0..28 {
        let vk = with(&raw, FIRST_POINT + 64 * i, &P.to_be_bytes::<32>());
        assert_eq!(
            load(&env, &vk).err(),
            Some(VkLoadError::InvalidPoint),
            "slot {i} x = p"
        );
    }
    for (at, value) in [
        (FIRST_POINT + 32, P),
        (FIRST_POINT, P + P),
        (FIRST_POINT, U256::MAX),
    ] {
        let vk = with(&raw, at, &value.to_be_bytes::<32>());
        assert_eq!(
            load(&env, &vk).err(),
            Some(VkLoadError::InvalidPoint),
            "byte {at}"
        );
    }
}

#[test]
fn off_curve_point_in_every_slot_is_rejected() {
    let env = test_env();
    let raw = simple_circuit_vk();
    for i in 0..28 {
        let mut vk = raw.clone();
        vk[FIRST_POINT + 64 * i + 63] ^= 0x01;
        assert_eq!(
            load(&env, &vk).err(),
            Some(VkLoadError::InvalidPoint),
            "slot {i}"
        );
    }
}

#[test]
fn single_bit_flips_have_exact_outcomes() {
    let env = test_env();
    let raw = simple_circuit_vk();
    for b in 0..VK_BYTES {
        let mut vk = raw.clone();
        vk[b] ^= 0x01;
        let got = load(&env, &vk);
        match b {
            31 => assert_eq!(got.as_ref().unwrap().log_circuit_size, 4),
            56..64 => assert_eq!(
                got.as_ref().unwrap().num_public_inputs,
                9 ^ (1 << (8 * (63 - b))),
                "byte {b}"
            ),
            0..FIRST_POINT => assert_eq!(
                got.as_ref().err(),
                Some(&VkLoadError::InvalidParameters),
                "byte {b}"
            ),
            _ => assert_eq!(
                got.as_ref().err(),
                Some(&VkLoadError::InvalidPoint),
                "byte {b}"
            ),
        }
        if let Ok(key) = got {
            assert_eq!(reserialise(&key), vk, "byte {b}");
        }
    }
}
