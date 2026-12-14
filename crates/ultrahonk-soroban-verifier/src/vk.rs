use crate::field::Fr;
use crate::hash::hash32;
use crate::types::{
    G1Point, VerificationKey, CONST_PROOF_SIZE_LOG_N, FIELD_ELEMENT_SIZE, GROUP_ELEMENT_SIZE,
    NUMBER_OF_PRECOMPUTED_ENTITIES, PAIRING_POINTS_SIZE,
};
use crate::verifier::VkLoadError;
use soroban_sdk::{crypto::bn254::Bn254Fr, Bytes, Env};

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

// bb v6.1.0: flavor.hpp, NativeVerificationKey_::hash
pub(crate) fn compute_vk_hash(vk_bytes: &Bytes) -> Fr {
    Fr(Bn254Fr::from_bytes(hash32(vk_bytes)))
}
