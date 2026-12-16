use ruint::aliases::U256;
use soroban_sdk::{Bytes, Env};
use ultrahonk_soroban_verifier::{Flavour, UltraHonkVerifier, VkLoadError};
use ultrahonk_test_utils::{
    circuits, test_env, Fixture, BN254_FP_MODULUS, NUMBER_OF_PRECOMPUTED_ENTITIES, VK_BYTES,
    VK_FIRST_POINT,
};

fn load_err(env: &Env, vk: &[u8]) -> Option<VkLoadError> {
    UltraHonkVerifier::new(env, Flavour::NonZk, &Bytes::from_slice(env, vk)).err()
}

fn default_vk() -> Vec<u8> {
    Fixture::load_default(Flavour::NonZk).vk
}

fn with(vk: &[u8], at: usize, bytes: &[u8]) -> Vec<u8> {
    let mut out = vk.to_vec();
    out[at..at + bytes.len()].copy_from_slice(bytes);
    out
}

#[test]
fn vk_hash_equals_bb_for_every_fixture() {
    let env = test_env();
    for name in circuits() {
        for flavour in Flavour::all() {
            let f = Fixture::load(&name, flavour);
            let v = UltraHonkVerifier::new(&env, flavour, &Bytes::from_slice(&env, &f.vk)).unwrap();
            assert_eq!(
                v.vk_hash(),
                f.bb_values.word("meta.vkHash"),
                "{name} {flavour:?}"
            );
        }
    }
}

#[test]
fn every_length_but_1888_is_rejected() {
    let env = test_env();
    let raw = default_vk();
    for len in 0..=VK_BYTES + 2 {
        let mut vk = raw.clone();
        vk.resize(len, 0);
        let got = load_err(&env, &vk);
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
    let vk = with(&default_vk(), 31, &[0]);
    assert_eq!(load_err(&env, &vk), Some(VkLoadError::InvalidParameters));
}

#[test]
fn log_n_above_25_is_rejected() {
    let env = test_env();
    let vk = with(&default_vk(), 31, &[26]);
    assert_eq!(load_err(&env, &vk), Some(VkLoadError::InvalidParameters));
}

#[test]
fn header_high_bytes_are_rejected() {
    let env = test_env();
    let raw = default_vk();
    for w in 0..3 {
        for (at, byte) in [(32 * w, 0x80), (32 * w + 23, 0x01)] {
            assert_eq!(
                load_err(&env, &with(&raw, at, &[byte])),
                Some(VkLoadError::InvalidParameters),
                "byte {at}"
            );
        }
    }
}

#[test]
fn offset_other_than_5_is_rejected() {
    let env = test_env();
    let raw = default_vk();
    for offset in [4, 6, u64::MAX] {
        assert_eq!(
            load_err(&env, &with(&raw, 88, &offset.to_be_bytes())),
            Some(VkLoadError::InvalidParameters),
            "offset {offset}"
        );
    }
}

#[test]
fn public_input_count_below_8_is_rejected() {
    let env = test_env();
    let vk = with(&default_vk(), 63, &[7]);
    assert_eq!(load_err(&env, &vk), Some(VkLoadError::InvalidParameters));
}

#[test]
fn coordinate_at_or_above_p_is_rejected() {
    let env = test_env();
    let raw = default_vk();
    for i in 0..NUMBER_OF_PRECOMPUTED_ENTITIES {
        let vk = with(
            &raw,
            VK_FIRST_POINT + 64 * i,
            &BN254_FP_MODULUS.to_be_bytes::<32>(),
        );
        assert_eq!(
            load_err(&env, &vk),
            Some(VkLoadError::InvalidPoint),
            "slot {i} x = p"
        );
    }
    for (at, value) in [
        (VK_FIRST_POINT + 32, BN254_FP_MODULUS),
        (VK_FIRST_POINT, BN254_FP_MODULUS + BN254_FP_MODULUS),
        (VK_FIRST_POINT, U256::MAX),
    ] {
        let vk = with(&raw, at, &value.to_be_bytes::<32>());
        assert_eq!(
            load_err(&env, &vk),
            Some(VkLoadError::InvalidPoint),
            "byte {at}"
        );
    }
}

#[test]
fn off_curve_point_in_every_slot_is_rejected() {
    let env = test_env();
    let raw = default_vk();
    for i in 0..NUMBER_OF_PRECOMPUTED_ENTITIES {
        let mut vk = raw.clone();
        vk[VK_FIRST_POINT + 64 * i + 63] ^= 0x01;
        assert_eq!(
            load_err(&env, &vk),
            Some(VkLoadError::InvalidPoint),
            "slot {i}"
        );
    }
}
