//! Reference key loading: develop's (f5b60dd, 0.2.0-beta.1) `load_vk_from_bytes` and
//! `load_vk_unchecked` in `vk.rs`, `VerificationKey::to_bytes` in `types.rs`, and
//! `UltraHonkVerifier::new` and its stored form in `verifier.rs`.
//!
//! Values and points are those of `reference_transcript`, and the curve check is
//! [`CurveCheck`], as in `reference_proof`. develop copies the key out of the host into words and
//! takes them with patterns, chunks and iterators; here [`Reader`] reads the words in the same
//! order. Each other change is marked `// differs:`.

pub use crate::reference_shplemini::VerificationKey;

use crate::host_log::HostLog;
use crate::reference_proof::{any_nonzero, from_xy, is_infinity, read_points, CurveCheck};
use crate::reference_public_inputs::from_u64;
use crate::reference_shplemini::NUMBER_OF_PRECOMPUTED_ENTITIES;
use crate::reference_transcript::{
    be_number, decode, encode, Point, Reader, CONST_PROOF_SIZE_LOG_N, FIELD_ELEMENT_SIZE,
    GROUP_ELEMENT_SIZE, PAIRING_POINTS_SIZE,
};
use crypto_bigint::U256;
use ultrahonk_core::host::Host;

/// Three header words and 28 points.
pub const VK_BYTES: usize = 1888;
/// develop `Wire::Sigma1.index()..=Wire::LagrangeLast.index()`: the first ten commitments.
pub const SIGMA1_TO_LAGRANGE_LAST: usize = 10;

/// develop `VkLoadError`, the same variants in the same order.
// differs: without the codes 9101 to 9103, which only the contract interface reads.
#[derive(Clone, Copy)]
pub enum VkLoadError {
    InvalidLength,
    InvalidParameters,
    InvalidPoint,
}

/// develop `UltraHonkVerifier`, the fields that `new` computes.
// differs: without the host handle, and without the flavour, which `reference_verify::verify`
// takes as an argument.
pub struct Verifier {
    pub vk: VerificationKey,
    pub vk_hash: U256,
}

/// develop `StoredVerifier`.
// differs: without the flavour, which develop stores and reads unchanged.
pub struct StoredVerifier {
    pub vk_bytes: [u8; VK_BYTES],
    pub vk_hash: [u8; 32],
}

/// develop `u64::from_be_bytes` of the last eight bytes of `w`.
// differs: the lowest 64-bit word of the number that crypto-bigint holds.
pub fn low_u64(w: &[u8; 32]) -> u64 {
    be_number(w).to_words()[0]
}

/// develop `header_word`: the first 24 bytes must be zero.
pub fn header_word(w: &[u8; 32]) -> Result<u64, VkLoadError> {
    if any_nonzero(w, 24) {
        return Err(VkLoadError::InvalidParameters);
    }
    Ok(low_u64(w))
}

/// develop `commitments[Sigma1..=LagrangeLast].contains(&infinity)`.
pub fn contains_infinity(commitments: &[Point; NUMBER_OF_PRECOMPUTED_ENTITIES]) -> bool {
    let mut i = 0;
    while i < SIGMA1_TO_LAGRANGE_LAST {
        if is_infinity(&commitments[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// develop `load_vk_from_bytes`.
pub fn load_vk_from_bytes<H: CurveCheck>(
    host: &H,
    bytes: &[u8],
) -> Result<VerificationKey, VkLoadError> {
    if bytes.len() != VK_BYTES {
        return Err(VkLoadError::InvalidLength);
    }
    let mut r = Reader { pos: 0 };
    let log_circuit_size = header_word(&r.word(bytes))?;
    let num_public_inputs = header_word(&r.word(bytes))?;
    let pub_inputs_offset = header_word(&r.word(bytes))?;
    // differs: develop's `(1..=25).contains` as two comparisons.
    if log_circuit_size == 0
        || log_circuit_size > CONST_PROOF_SIZE_LOG_N as u64
        || num_public_inputs < PAIRING_POINTS_SIZE as u64
        || pub_inputs_offset != 5
    {
        return Err(VkLoadError::InvalidParameters);
    }

    let mut commitments = [[0u8; GROUP_ELEMENT_SIZE]; NUMBER_OF_PRECOMPUTED_ENTITIES];
    let count = NUMBER_OF_PRECOMPUTED_ENTITIES;
    // differs: the parser's loop over points, whose only error is `InvalidPoint`.
    match read_points(&mut r, bytes, host, &mut commitments, count) {
        Ok(()) => {}
        Err(_) => return Err(VkLoadError::InvalidPoint),
    }
    if contains_infinity(&commitments) {
        return Err(VkLoadError::InvalidPoint);
    }
    Ok(VerificationKey {
        log_circuit_size,
        num_public_inputs,
        pub_inputs_offset,
        commitments,
    })
}

/// develop `UltraHonkVerifier::new`: the parsed key, then `hash_to_fr` of its bytes.
// differs: the host's `keccak` for `hash_to_fr`, which is `decode` of the digest.
pub fn new(log: &mut HostLog, vk_bytes: &[u8]) -> Result<Verifier, VkLoadError> {
    let vk = load_vk_from_bytes(&*log, vk_bytes)?;
    let vk_hash = decode(&log.keccak(vk_bytes));
    Ok(Verifier { vk, vk_hash })
}

/// Copies `bytes` into `out` from `at` on.
pub fn put(out: &mut [u8; VK_BYTES], at: usize, bytes: &[u8]) {
    let mut i = 0;
    while i < bytes.len() {
        out[at + i] = bytes[i];
        i += 1;
    }
}

/// develop `VerificationKey::to_bytes`.
// differs: writes into an array; develop appends to a host `Bytes`. `encode` of the number is
// develop's 24 zero bytes and `to_be_bytes`.
pub fn to_bytes(vk: &VerificationKey) -> [u8; VK_BYTES] {
    let mut out = [0u8; VK_BYTES];
    put(&mut out, 0, &encode(&from_u64(vk.log_circuit_size)));
    put(&mut out, 32, &encode(&from_u64(vk.num_public_inputs)));
    put(&mut out, 64, &encode(&from_u64(vk.pub_inputs_offset)));
    let mut i = 0;
    while i < NUMBER_OF_PRECOMPUTED_ENTITIES {
        put(
            &mut out,
            3 * FIELD_ELEMENT_SIZE + i * GROUP_ELEMENT_SIZE,
            &vk.commitments[i],
        );
        i += 1;
    }
    out
}

/// develop `load_vk_unchecked`.
// differs: the length is in the type; develop panics on another one.
pub fn load_vk_unchecked(bytes: &[u8; VK_BYTES]) -> VerificationKey {
    let mut r = Reader { pos: 0 };
    let log_circuit_size = low_u64(&r.word(bytes));
    let num_public_inputs = low_u64(&r.word(bytes));
    let pub_inputs_offset = low_u64(&r.word(bytes));
    let mut commitments = [[0u8; GROUP_ELEMENT_SIZE]; NUMBER_OF_PRECOMPUTED_ENTITIES];
    let mut i = 0;
    while i < NUMBER_OF_PRECOMPUTED_ENTITIES {
        let x = r.word(bytes);
        let y = r.word(bytes);
        commitments[i] = from_xy(&x, &y);
        i += 1;
    }
    VerificationKey {
        log_circuit_size,
        num_public_inputs,
        pub_inputs_offset,
        commitments,
    }
}

/// develop `TryFromVal<Env, UltraHonkVerifier> for Val`: the verifier as a contract stores it.
pub fn store(verifier: &Verifier) -> StoredVerifier {
    StoredVerifier {
        vk_bytes: to_bytes(&verifier.vk),
        vk_hash: encode(&verifier.vk_hash),
    }
}

/// develop `TryFromVal<Env, Val> for UltraHonkVerifier`: the verifier from storage, unchecked.
pub fn reload(stored: &StoredVerifier) -> Verifier {
    Verifier {
        vk: load_vk_unchecked(&stored.vk_bytes),
        vk_hash: decode(&stored.vk_hash),
    }
}
