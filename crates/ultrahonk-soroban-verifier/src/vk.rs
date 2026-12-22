use crate::types::{
    G1Point, VerificationKey, Wire, CONST_PROOF_SIZE_LOG_N, FIELD_ELEMENT_SIZE, GROUP_ELEMENT_SIZE,
    NUMBER_OF_PRECOMPUTED_ENTITIES, PAIRING_POINTS_SIZE,
};
use crate::verifier::VkLoadError;
use soroban_sdk::{Bytes, Env};

const VK_HEADER_WORDS: usize = 3;
pub(crate) const VK_BYTES: usize =
    VK_HEADER_WORDS * FIELD_ELEMENT_SIZE + NUMBER_OF_PRECOMPUTED_ENTITIES * GROUP_ELEMENT_SIZE;
const _: () = assert!(VK_BYTES.is_multiple_of(FIELD_ELEMENT_SIZE));

// bb v6.1.0: honk_contract.hpp, loadVerificationKey; flavor.hpp, to_field_elements
pub(crate) fn load_vk_from_bytes(env: &Env, bytes: &Bytes) -> Result<VerificationKey, VkLoadError> {
    if bytes.len() as usize != VK_BYTES {
        return Err(VkLoadError::InvalidLength);
    }
    let mut buf = [[0u8; FIELD_ELEMENT_SIZE]; VK_BYTES / FIELD_ELEMENT_SIZE];
    bytes.copy_into_slice(buf.as_flattened_mut());
    let [w0, w1, w2, points @ ..] = &buf;

    let log_circuit_size = header_word(w0)?;
    let num_public_inputs = header_word(w1)?;
    let pub_inputs_offset = header_word(w2)?;
    if !(1..=CONST_PROOF_SIZE_LOG_N as u64).contains(&log_circuit_size)
        || num_public_inputs < PAIRING_POINTS_SIZE as u64
        || pub_inputs_offset != 5
    {
        return Err(VkLoadError::InvalidParameters);
    }

    let infinity = G1Point::infinity(env);
    let mut commitments: [G1Point; NUMBER_OF_PRECOMPUTED_ENTITIES] =
        core::array::from_fn(|_| infinity.clone());
    for (commitment, point) in commitments
        .iter_mut()
        .zip(points.as_flattened().as_chunks::<GROUP_ELEMENT_SIZE>().0)
    {
        *commitment = G1Point::try_from_bytes(env, point).map_err(|_| VkLoadError::InvalidPoint)?;
    }
    // An all-zero key accepts an all-zero proof for any public inputs. bb never puts these
    // commitments at infinity, only those of unused selectors and tables, so the rest may be.
    if commitments[Wire::Sigma1.index()..=Wire::LagrangeLast.index()].contains(&infinity) {
        return Err(VkLoadError::InvalidPoint);
    }

    Ok(VerificationKey {
        log_circuit_size,
        num_public_inputs,
        pub_inputs_offset,
        commitments,
    })
}

/// Reads a key that [`load_vk_from_bytes`] accepted. Panics on a wrong length, its only check.
pub(crate) fn load_vk_unchecked(env: &Env, bytes: &Bytes) -> VerificationKey {
    let mut buf = [[0u8; FIELD_ELEMENT_SIZE]; VK_BYTES / FIELD_ELEMENT_SIZE];
    bytes.copy_into_slice(buf.as_flattened_mut());
    let [w0, w1, w2, points @ ..] = &buf;
    let points = points.as_flattened().as_chunks::<GROUP_ELEMENT_SIZE>().0;
    let low_u64 = |w: &[u8; FIELD_ELEMENT_SIZE]| {
        u64::from_be_bytes(*w.last_chunk().expect("a word has 32 bytes"))
    };

    VerificationKey {
        log_circuit_size: low_u64(w0),
        num_public_inputs: low_u64(w1),
        pub_inputs_offset: low_u64(w2),
        commitments: core::array::from_fn(|i| G1Point::from_bytes(env, &points[i])),
    }
}

fn header_word(w: &[u8; FIELD_ELEMENT_SIZE]) -> Result<u64, VkLoadError> {
    match w.split_last_chunk::<8>() {
        Some((high, low)) if high.iter().all(|&b| b == 0) => Ok(u64::from_be_bytes(*low)),
        _ => Err(VkLoadError::InvalidParameters),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Flavour, UltraHonkVerifier};
    use ultrahonk_test_utils::{
        circuits, test_env, with_bytes, Fixture, Flavour as FixtureFlavour,
    };

    const FIRST_POINT: usize = VK_HEADER_WORDS * FIELD_ELEMENT_SIZE;

    fn load(env: &Env, vk: &[u8]) -> Result<VerificationKey, VkLoadError> {
        UltraHonkVerifier::new(env, Flavour::NonZk, &Bytes::from_slice(env, vk))
            .map(|v| v.vk().clone())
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
                let bytes = Bytes::from_slice(&env, &f.vk);
                assert_eq!(vk.to_bytes(&env), bytes, "{name} {flavour:?}");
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
                let vk = Bytes::from_slice(&env, &vk);
                assert_eq!(key.to_bytes(&env), vk, "byte {b}");
                let unchecked = load_vk_unchecked(&env, &vk);
                assert_eq!(unchecked.to_bytes(&env), vk, "byte {b}");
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
                let vk = Bytes::from_slice(&env, &vk);
                assert_eq!(key.to_bytes(&env), vk, "slot {slot}");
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
