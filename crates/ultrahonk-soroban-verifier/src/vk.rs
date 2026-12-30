use crate::field::Fr;
use crate::host::SorobanHost;
use crate::types::{G1Point, VerificationKey};
use crate::verifier::VkLoadError;
use soroban_sdk::{Bytes, Env};
use ultrahonk_core::vk::{load_vk, reload_vk, store_vk, StoredVk, VK_BYTES};

/// [`load_vk`] of the host's bytes: the parsed key and its hash.
pub(crate) fn load_vk_from_bytes(
    env: &Env,
    bytes: &Bytes,
) -> Result<(VerificationKey, Fr), VkLoadError> {
    if bytes.len() as usize != VK_BYTES {
        return Err(VkLoadError::InvalidLength);
    }
    let mut buf = [0u8; VK_BYTES];
    bytes.copy_into_slice(&mut buf);
    Ok(load_vk(
        &mut SorobanHost(env, ()),
        &G1Point::infinity(env),
        &buf,
    )?)
}

/// The bytes that a contract stores for a key that [`load_vk_from_bytes`] accepted.
pub(crate) fn store(env: &Env, vk: &VerificationKey, vk_hash: &Fr) -> StoredVk {
    store_vk(&SorobanHost(env, ()), vk, vk_hash)
}

/// The key and hash of [`store`], unchecked.
pub(crate) fn reload(env: &Env, stored: &StoredVk) -> (VerificationKey, Fr) {
    reload_vk(&SorobanHost(env, ()), &G1Point::infinity(env), stored)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{
        VkBytes, Wire, FIELD_ELEMENT_SIZE, GROUP_ELEMENT_SIZE, NUMBER_OF_PRECOMPUTED_ENTITIES,
        PAIRING_POINTS_SIZE,
    };
    use crate::{Flavour, UltraHonkVerifier};
    use ultrahonk_test_utils::{
        circuits, test_env, with_bytes, Fixture, Flavour as FixtureFlavour,
    };

    const VK_HEADER_WORDS: usize = 3;
    const FIRST_POINT: usize = VK_HEADER_WORDS * FIELD_ELEMENT_SIZE;

    fn load(env: &Env, vk: &[u8]) -> Result<VerificationKey, VkLoadError> {
        UltraHonkVerifier::new(env, Flavour::NonZk, &Bytes::from_slice(env, vk))
            .map(|v| v.vk().clone())
    }

    /// The bytes of an accepted key after [`store`] and [`reload`].
    fn reloaded(env: &Env, vk: &[u8]) -> Vec<u8> {
        let (key, hash) = load_vk_from_bytes(env, &Bytes::from_slice(env, vk)).unwrap();
        let (key, reloaded_hash) = reload(env, &store(env, &key, &hash));
        assert_eq!(reloaded_hash.to_bytes(), hash.to_bytes());
        key.to_bytes()
    }

    #[test]
    fn every_fixture_vk_loads() {
        let env = test_env();
        for name in circuits() {
            for flavour in Flavour::all() {
                let f = Fixture::load(&name, flavour.into());
                let v = UltraHonkVerifier::new(&env, flavour, &Bytes::from_slice(&env, &f.vk))
                    .unwrap_or_else(|e| panic!("{name} {flavour:?}: {e:?}"));
                assert_eq!(v.flavour(), flavour);
                let vk = v.vk();
                assert_eq!(
                    vk.log_circuit_size,
                    f.bb_values.log_n() as u64,
                    "{name} {flavour:?}"
                );
                // bb's verify: publicInputs.length == publicInputsSize - PAIRING_POINTS_SIZE (8).
                assert_eq!(
                    vk.num_public_inputs,
                    (f.public_inputs.len() / FIELD_ELEMENT_SIZE + PAIRING_POINTS_SIZE) as u64,
                    "{name} {flavour:?}"
                );
                assert_eq!(vk.pub_inputs_offset, 5, "{name}");
                assert_eq!(vk.to_bytes(), f.vk, "{name} {flavour:?}: not re-serialised");
            }
        }
    }

    #[test]
    fn vk_points_match_bb() {
        let env = test_env();
        for name in circuits() {
            let f = Fixture::load(&name, FixtureFlavour::NonZk);
            let vk = load(&env, &f.vk).unwrap();
            let commitments = f.bb_values.points("shplemini.commitments");
            for (i, point) in vk.commitments.iter().enumerate() {
                assert_eq!(point.to_bytes(), commitments[1 + i], "{name} slot {i}");
            }
        }
    }

    #[test]
    fn log_n_25_loads() {
        let env = test_env();
        let vk = with_bytes(&Fixture::default_vk(), 31, &[25]);
        assert_eq!(load(&env, &vk).unwrap().log_circuit_size, 25);
    }

    #[test]
    fn public_input_count_8_loads() {
        let env = test_env();
        let vk = with_bytes(&Fixture::default_vk(), 63, &[8]);
        assert_eq!(load(&env, &vk).unwrap().num_public_inputs, 8);
    }

    #[test]
    fn single_bit_flips_have_exact_outcomes() {
        let env = test_env();
        let raw = Fixture::default_vk();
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
                assert_eq!(key.to_bytes(), vk, "byte {b}");
                assert_eq!(reloaded(&env, &vk), vk, "byte {b}");
            }
        }
    }

    #[test]
    fn only_selectors_and_tables_may_be_at_infinity() {
        let env = test_env();
        // No commitment of this key is at infinity.
        let raw = Fixture::load("coverage", FixtureFlavour::NonZk).vk;
        let infinity = G1Point::infinity(&env).to_bytes();
        for slot in 0..NUMBER_OF_PRECOMPUTED_ENTITIES {
            let at = FIRST_POINT + slot * GROUP_ELEMENT_SIZE;
            let vk = with_bytes(&raw, at, &infinity);
            assert_ne!(vk, raw, "slot {slot}");
            let expected = (slot < Wire::QLookup.index()).then_some(VkLoadError::InvalidPoint);
            let got = load(&env, &vk);
            assert_eq!(got.as_ref().err(), expected.as_ref(), "slot {slot}");
            if let Ok(key) = got {
                assert_eq!(key.to_bytes(), vk, "slot {slot}");
                assert_eq!(reloaded(&env, &vk), vk, "slot {slot}");
            }
        }
    }

    #[test]
    fn test_utils_vk_layout_matches_the_crate() {
        use ultrahonk_test_utils::vk;
        assert_eq!(vk::BYTES, VK_BYTES);
        assert_eq!(vk::FIRST_POINT, FIRST_POINT);
        assert_eq!(vk::POINTS, NUMBER_OF_PRECOMPUTED_ENTITIES);
        assert_eq!(vk::layout().len() * FIELD_ELEMENT_SIZE, VK_BYTES);
    }
}
