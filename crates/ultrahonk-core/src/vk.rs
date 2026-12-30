//! Reading a bb 6.1 verification key from its bytes, and the hash that binds a proof to it.
//!
//! bb writes a key as 32-byte big-endian words: `log_circuit_size`, the public-input count and
//! the offset of the first public input, then the 28 precomputed commitments, `x` then `y`.

use crate::field::{be_words, Fr};
use crate::host::Host;
use crate::proof::{Curve, Reader, Word};
use crate::types::{
    Wire, CONST_PROOF_SIZE_LOG_N, FIELD_ELEMENT_SIZE, GROUP_ELEMENT_SIZE,
    NUMBER_OF_PRECOMPUTED_ENTITIES, PAIRING_POINTS_SIZE,
};
use core::array::repeat;

/// Bytes of a key: three header words and [`NUMBER_OF_PRECOMPUTED_ENTITIES`] points.
pub const VK_BYTES: usize = 1888;

/// The only row of the first public input that bb writes.
const PUB_INPUTS_OFFSET: u64 = 5;

/// The commitments that bb never puts at infinity: the first ones, sigmas, IDs and Lagranges.
const NEVER_AT_INFINITY: usize = Wire::LagrangeLast.index() + 1;

/// A parsed verification key, with points of type `P`.
///
/// BB: `Honk.VerificationKey`
#[derive(Clone, Debug)]
pub struct VerificationKey<P> {
    pub log_circuit_size: u64,
    /// Includes the eight limbs of the pairing-point object.
    pub num_public_inputs: u64,
    pub pub_inputs_offset: u64,
    /// Commitments to the precomputed polynomials, indexed by [`Wire`].
    pub commitments: [P; NUMBER_OF_PRECOMPUTED_ENTITIES],
}

/// Why [`load_vk`] rejected a key.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum VkError {
    /// The key is not [`VK_BYTES`] long.
    InvalidLength,
    /// The header holds out-of-range or inconsistent values.
    InvalidParameters,
    /// [`checked_point`](crate::proof::checked_point) rejected a commitment, or a sigma, ID or
    /// Lagrange commitment is at infinity.
    InvalidPoint,
}

/// A header word, which must fit 64 bits.
fn header_word(word: &Word) -> Result<u64, VkError> {
    let w = be_words(word);
    if w[1] != 0 || w[2] != 0 || w[3] != 0 {
        return Err(VkError::InvalidParameters);
    }
    Ok(w[0])
}

/// Whether one of the first `count` of `points` is at infinity.
fn any_at_infinity<C: Curve>(
    curve: &C,
    points: &[C::Point; NUMBER_OF_PRECOMPUTED_ENTITIES],
    count: usize,
) -> bool {
    let mut i = 0;
    while i < count {
        if curve.is_infinity(&points[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Parses and checks a key. `infinity` only fills the array that the commitments are read into.
///
/// # Errors
///
/// The error of the first check that fails, in this order:
///
/// - [`VkError::InvalidLength`] unless `data` is [`VK_BYTES`] long.
/// - [`VkError::InvalidParameters`] if a header word exceeds 64 bits, `log_circuit_size` is
///   outside `1..=CONST_PROOF_SIZE_LOG_N`, the public-input count is below eight or the offset
///   is not 5.
/// - [`VkError::InvalidPoint`] if [`checked_point`](crate::proof::checked_point) rejects a
///   commitment, or a sigma, ID or Lagrange commitment is at infinity.
// bb v6.1.0: honk_contract.hpp, loadVerificationKey; flavor.hpp, to_field_elements
pub fn parse_vk<C: Curve>(
    curve: &C,
    infinity: &C::Point,
    data: &[u8],
) -> Result<VerificationKey<C::Point>, VkError> {
    if data.len() != VK_BYTES {
        return Err(VkError::InvalidLength);
    }
    let mut r = Reader { pos: 0 };
    let log_circuit_size = header_word(r.word(data))?;
    let num_public_inputs = header_word(r.word(data))?;
    let pub_inputs_offset = header_word(r.word(data))?;
    if log_circuit_size == 0
        || log_circuit_size > CONST_PROOF_SIZE_LOG_N as u64
        || num_public_inputs < PAIRING_POINTS_SIZE as u64
        || pub_inputs_offset != PUB_INPUTS_OFFSET
    {
        return Err(VkError::InvalidParameters);
    }

    let mut commitments = repeat(infinity.clone());
    match r.points(
        data,
        curve,
        &mut commitments,
        NUMBER_OF_PRECOMPUTED_ENTITIES,
    ) {
        Ok(()) => {}
        Err(_) => return Err(VkError::InvalidPoint),
    }
    // An all-zero key accepts an all-zero proof for any public inputs. bb never puts these
    // commitments at infinity, only those of unused selectors and tables, so the rest may be.
    if any_at_infinity(curve, &commitments, NEVER_AT_INFINITY) {
        return Err(VkError::InvalidPoint);
    }
    Ok(VerificationKey {
        log_circuit_size,
        num_public_inputs,
        pub_inputs_offset,
        commitments,
    })
}

/// [`parse_vk`], then the key's hash: Keccak-256 of its bytes, reduced modulo r.
///
/// # Errors
///
/// Those of [`parse_vk`]. A rejected key is not hashed.
// bb v6.1.0: flavor.hpp, NativeVerificationKey_::hash
pub fn load_vk<H: Host>(
    host: &mut H,
    infinity: &H::Point,
    data: &[u8],
) -> Result<(VerificationKey<H::Point>, Fr), VkError> {
    let vk = parse_vk(&*host, infinity, data)?;
    let hash = Fr::from_array(&host.keccak(data));
    Ok((vk, hash))
}

/// Bytes of the header, before the commitments.
const HEADER_BYTES: usize = 96;

/// A key that [`load_vk`] accepted, with its hash, as the bytes that a contract stores.
#[derive(Clone, Debug)]
pub struct StoredVk {
    /// The key in bb's layout, as [`load_vk`] read it.
    pub vk_bytes: [u8; VK_BYTES],
    /// The key's hash, big-endian.
    pub vk_hash: [u8; FIELD_ELEMENT_SIZE],
}

/// Copies `bytes` into `out` from byte `at` on.
fn put(out: &mut [u8; VK_BYTES], at: usize, bytes: &[u8]) {
    let mut i = 0;
    while i < bytes.len() {
        out[at + i] = bytes[i];
        i += 1;
    }
}

/// The key in bb's layout: the inverse of [`parse_vk`].
pub fn vk_to_bytes<H: Host>(host: &H, vk: &VerificationKey<H::Point>) -> [u8; VK_BYTES] {
    let mut out = [0u8; VK_BYTES];
    // Each number fills the last eight bytes of its word.
    put(&mut out, 24, &vk.log_circuit_size.to_be_bytes());
    put(&mut out, 56, &vk.num_public_inputs.to_be_bytes());
    put(&mut out, 88, &vk.pub_inputs_offset.to_be_bytes());
    let mut i = 0;
    while i < NUMBER_OF_PRECOMPUTED_ENTITIES {
        put(
            &mut out,
            HEADER_BYTES + i * GROUP_ELEMENT_SIZE,
            &host.point_bytes(&vk.commitments[i]),
        );
        i += 1;
    }
    out
}

/// Reads a key that [`parse_vk`] accepted, without checking it again. `infinity` only fills the
/// array that the commitments are read into.
pub fn load_vk_unchecked<H: Host>(
    host: &H,
    infinity: &H::Point,
    data: &[u8; VK_BYTES],
) -> VerificationKey<H::Point> {
    let mut r = Reader { pos: 0 };
    let log_circuit_size = be_words(r.word(data))[0];
    let num_public_inputs = be_words(r.word(data))[0];
    let pub_inputs_offset = be_words(r.word(data))[0];
    let mut commitments = repeat(infinity.clone());
    let mut i = 0;
    while i < NUMBER_OF_PRECOMPUTED_ENTITIES {
        let start = HEADER_BYTES + i * GROUP_ELEMENT_SIZE;
        // Slot first, so no point is live across the bounds check; Aeneas needs that.
        let slot = &mut commitments[i];
        let point = <&[u8; GROUP_ELEMENT_SIZE]>::try_from(&data[start..start + GROUP_ELEMENT_SIZE]);
        *slot = host.point_from_bytes(point.unwrap());
        i += 1;
    }
    VerificationKey {
        log_circuit_size,
        num_public_inputs,
        pub_inputs_offset,
        commitments,
    }
}

/// The stored form of the key and hash that [`load_vk`] returned.
pub fn store_vk<H: Host>(host: &H, vk: &VerificationKey<H::Point>, vk_hash: &Fr) -> StoredVk {
    StoredVk {
        vk_bytes: vk_to_bytes(host, vk),
        vk_hash: vk_hash.to_bytes(),
    }
}

/// The key and hash that [`store_vk`] stored. It checks nothing and makes no logged host call,
/// so `stored` must come from the contract's own storage, never from a caller.
pub fn reload_vk<H: Host>(
    host: &H,
    infinity: &H::Point,
    stored: &StoredVk,
) -> (VerificationKey<H::Point>, Fr) {
    (
        load_vk_unchecked(host, infinity, &stored.vk_bytes),
        Fr::from_array(&stored.vk_hash),
    )
}
