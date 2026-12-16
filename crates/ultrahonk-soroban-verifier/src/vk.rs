use crate::types::{
    G1Point, VerificationKey, CONST_PROOF_SIZE_LOG_N, FIELD_ELEMENT_SIZE, GROUP_ELEMENT_SIZE,
    NUMBER_OF_PRECOMPUTED_ENTITIES, PAIRING_POINTS_SIZE,
};
use crate::verifier::VkLoadError;
use soroban_sdk::{Bytes, Env};

const VK_HEADER_WORDS: usize = 3;
const VK_BYTES: usize =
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

    Ok(VerificationKey {
        log_circuit_size,
        num_public_inputs,
        pub_inputs_offset,
        commitments,
    })
}

fn header_word(w: &[u8; FIELD_ELEMENT_SIZE]) -> Result<u64, VkLoadError> {
    match w.split_last_chunk::<8>() {
        Some((high, low)) if high.iter().all(|&b| b == 0) => Ok(u64::from_be_bytes(*low)),
        _ => Err(VkLoadError::InvalidParameters),
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use crate::{Flavour, UltraHonkVerifier};
    use std::vec::Vec;
    use ultrahonk_test_utils::{circuits, test_env, Fixture, Flavour as FixtureFlavour};

    const FIRST_POINT: usize = VK_HEADER_WORDS * FIELD_ELEMENT_SIZE;

    fn load(env: &Env, vk: &[u8]) -> Result<VerificationKey, VkLoadError> {
        UltraHonkVerifier::new(env, Flavour::NonZk, &Bytes::from_slice(env, vk))
            .map(|v| v.vk().clone())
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
        Fixture::load("simple_circuit", FixtureFlavour::NonZk).vk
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
            for fixture_flavour in [FixtureFlavour::NonZk, FixtureFlavour::Zk] {
                let flavour: Flavour = fixture_flavour.into();
                let f = Fixture::load(&name, fixture_flavour);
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
            let f = Fixture::load(&name, FixtureFlavour::NonZk);
            let vk = load(&env, &f.vk).unwrap();
            let commitments = f.reference.points("shplemini.commitments");
            for (i, point) in vk.commitments.iter().enumerate() {
                assert_eq!(point.to_bytes(), commitments[1 + i], "{name} slot {i}");
            }
        }
    }

    #[test]
    fn log_n_25_loads() {
        let env = test_env();
        let vk = with(&simple_circuit_vk(), 31, &[25]);
        assert_eq!(load(&env, &vk).unwrap().log_circuit_size, 25);
    }

    #[test]
    fn public_input_count_8_loads() {
        let env = test_env();
        let vk = with(&simple_circuit_vk(), 63, &[8]);
        assert_eq!(load(&env, &vk).unwrap().num_public_inputs, 8);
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

    #[test]
    fn test_utils_vk_constants_match_the_crate() {
        assert_eq!(ultrahonk_test_utils::VK_BYTES, VK_BYTES);
        assert_eq!(ultrahonk_test_utils::VK_FIRST_POINT, FIRST_POINT);
    }
}
