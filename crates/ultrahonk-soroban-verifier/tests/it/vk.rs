use ruint::aliases::U256;
use soroban_sdk::{Bytes, Env, IntoVal, Map, Symbol, TryFromVal, Val};
use ultrahonk_soroban_verifier::{Flavour, UltraHonkVerifier, VkLoadError};
use ultrahonk_test_utils::{
    circuits, test_env, vk, with_bytes, with_word, word_at, Fixture, BN254_FP_MODULUS as Q, WORD,
};

fn load_err(env: &Env, vk: &[u8]) -> Option<VkLoadError> {
    UltraHonkVerifier::new(env, Flavour::NonZk, &Bytes::from_slice(env, vk)).err()
}

/// Indices of the words of a key that hold `slot`.
fn key_words(slot: vk::Slot) -> Vec<usize> {
    let slots = vk::layout();
    (0..slots.len()).filter(|&i| slots[i] == slot).collect()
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
    let raw = Fixture::default_vk();
    for len in 0..=vk::BYTES + 2 {
        let mut vk = raw.clone();
        vk.resize(len, 0);
        let got = load_err(&env, &vk);
        if len == vk::BYTES {
            assert_eq!(got, None);
        } else {
            assert_eq!(got, Some(VkLoadError::InvalidLength), "length {len}");
        }
    }
}

/// The stored form of a non-ZK verifier, with `field` set to `value`.
fn stored_with(env: &Env, field: &str, value: Val) -> Val {
    let vk = Bytes::from_slice(env, &Fixture::default_vk());
    let verifier = UltraHonkVerifier::new(env, Flavour::NonZk, &vk).unwrap();
    let stored: Val = verifier.into_val(env);
    let mut fields = Map::<Symbol, Val>::try_from_val(env, &stored).unwrap();
    assert_eq!(fields.len(), 3);
    let field = Symbol::new(env, field);
    assert!(fields.contains_key(field.clone()));
    fields.set(field, value);
    fields.into_val(env)
}

#[test]
fn a_stored_value_of_another_shape_does_not_load() {
    let env = test_env();
    let zeros = |len| Bytes::from_slice(&env, &vec![0; len]).into_val(&env);
    let load = |val: Val| UltraHonkVerifier::try_from_val(&env, &val);
    let loads = |val: Val| load(val).is_ok();

    for len in [0, vk::BYTES - 1, vk::BYTES, vk::BYTES + 1] {
        let val = stored_with(&env, "vk_bytes", zeros(len));
        assert_eq!(loads(val), len == vk::BYTES, "key length {len}");
    }
    for len in [0, WORD - 1, WORD, WORD + 1] {
        let val = stored_with(&env, "vk_hash", zeros(len));
        assert_eq!(loads(val), len == WORD, "hash length {len}");
    }
    for (number, flavour) in [Some(Flavour::NonZk), Some(Flavour::Zk), None]
        .into_iter()
        .enumerate()
    {
        let val = stored_with(&env, "flavour", (number as u32).into_val(&env));
        assert_eq!(load(val).ok().map(|v| v.flavour()), flavour, "{number}");
    }
    for field in ["flavour", "vk_bytes", "vk_hash"] {
        assert!(
            !loads(stored_with(&env, field, ().into_val(&env))),
            "{field}"
        );
    }
    assert!(!loads(zeros(vk::BYTES)));
}

/// Loads a key that `new` rejects, then a hash that is not the key's.
#[test]
fn a_stored_verifier_is_not_checked_again() {
    let env = test_env();
    let vk = Bytes::from_slice(&env, &with_bytes(&Fixture::default_vk(), 95, &[6]));
    assert!(UltraHonkVerifier::new(&env, Flavour::NonZk, &vk).is_err());
    let load = |val: Val| UltraHonkVerifier::try_from_val(&env, &val).unwrap();
    let verifier = load(stored_with(&env, "vk_bytes", vk.into_val(&env)));
    assert_eq!(verifier.vk_bytes(), vk);
    let hash = [7; WORD];
    let val = Bytes::from_slice(&env, &hash).into_val(&env);
    assert_eq!(load(stored_with(&env, "vk_hash", val)).vk_hash(), hash);
}

#[test]
fn log_n_zero_is_rejected() {
    let env = test_env();
    let vk = with_bytes(&Fixture::default_vk(), 31, &[0]);
    assert_eq!(load_err(&env, &vk), Some(VkLoadError::InvalidParameters));
}

#[test]
fn log_n_above_25_is_rejected() {
    let env = test_env();
    let vk = with_bytes(&Fixture::default_vk(), 31, &[26]);
    assert_eq!(load_err(&env, &vk), Some(VkLoadError::InvalidParameters));
}

#[test]
fn header_high_bytes_are_rejected() {
    let env = test_env();
    let raw = Fixture::default_vk();
    for w in key_words(vk::Slot::Header) {
        for (at, byte) in [(WORD * w, 0x80), (WORD * w + 23, 0x01)] {
            assert_eq!(
                load_err(&env, &with_bytes(&raw, at, &[byte])),
                Some(VkLoadError::InvalidParameters),
                "byte {at}"
            );
        }
    }
}

#[test]
fn offset_other_than_5_is_rejected() {
    let env = test_env();
    let raw = Fixture::default_vk();
    for offset in [4, 6, u64::MAX] {
        assert_eq!(
            load_err(&env, &with_bytes(&raw, 88, &offset.to_be_bytes())),
            Some(VkLoadError::InvalidParameters),
            "offset {offset}"
        );
    }
}

#[test]
fn public_input_count_below_8_is_rejected() {
    let env = test_env();
    let vk = with_bytes(&Fixture::default_vk(), 63, &[7]);
    assert_eq!(load_err(&env, &vk), Some(VkLoadError::InvalidParameters));
}

#[test]
fn coordinate_at_or_above_p_is_rejected() {
    let env = test_env();
    let raw = Fixture::default_vk();
    let xs = key_words(vk::Slot::PointX);
    assert_eq!(xs.len(), vk::POINTS);
    for &i in &xs {
        assert_eq!(
            load_err(&env, &with_word(&raw, i, Q)),
            Some(VkLoadError::InvalidPoint),
            "word {i}, x = p"
        );
    }
    for (i, word) in [(xs[0] + 1, Q), (xs[0], Q + Q), (xs[0], U256::MAX)] {
        assert_eq!(
            load_err(&env, &with_word(&raw, i, word)),
            Some(VkLoadError::InvalidPoint),
            "word {i}"
        );
    }
}

#[test]
fn off_curve_point_in_every_slot_is_rejected() {
    let env = test_env();
    let raw = Fixture::default_vk();
    let ys = key_words(vk::Slot::PointY);
    assert_eq!(ys.len(), vk::POINTS);
    for i in ys {
        // With y changed and x kept, the point is off the curve.
        let off_curve = word_at(&raw, i) ^ U256::ONE;
        assert_eq!(
            load_err(&env, &with_word(&raw, i, off_curve)),
            Some(VkLoadError::InvalidPoint),
            "word {i}"
        );
    }
}

#[test]
fn key_with_every_commitment_at_infinity_is_rejected() {
    let env = test_env();
    let mut vk = Fixture::default_vk();
    vk[vk::FIRST_POINT..].fill(0);
    for flavour in Flavour::all() {
        let got = UltraHonkVerifier::new(&env, flavour, &Bytes::from_slice(&env, &vk)).err();
        assert_eq!(got, Some(VkLoadError::InvalidPoint), "{flavour:?}");
    }
}
