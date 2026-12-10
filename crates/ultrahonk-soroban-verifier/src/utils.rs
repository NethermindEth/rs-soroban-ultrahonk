//! What is left of the bb 0.87 loading code: two helpers that later stages
//! will take over. The module is not compiled. bb 6.1 proofs are read by
//! `crate::proof` and keys by `crate::vk`.

use crate::types::fr_is_canonical;
use soroban_sdk::Bytes;

#[inline]
pub(crate) fn read_bytes<const N: usize>(bytes: &Bytes, idx: &mut u32) -> [u8; N] {
    let mut out = [0u8; N];
    let end = *idx + N as u32;
    bytes.slice(*idx..end).copy_into_slice(&mut out);
    *idx = end;
    out
}

/// Reject non-canonical public-input encodings.
///
/// Unlike the proof scalars (L-02), public inputs are **not** a malleability
/// surface: `generate_eta_challenge` absorbs the raw public-input bytes into the
/// transcript, so `v` and `v + k*r` already produce different challenges and a
/// proof for one does not verify against the other. Verification fails closed
/// either way.
///
/// What this removes is an internal asymmetry. The transcript binds the raw bytes
/// while `compute_public_input_delta` decodes through `Fr::from_array`, which
/// reduces. For a non-canonical input the two paths therefore disagree about what
/// the value is. That is harmless today only because the transcript mismatch
/// rejects first. Enforcing canonicality here makes "both paths see the same
/// value" an enforced invariant rather than an accident of ordering, so that a
/// later change to how the transcript absorbs public inputs cannot silently
/// introduce the malleability that L-02 exists to remove.
///
/// The honest pipeline is unaffected: bb serialises public inputs as canonical
/// field elements.
pub fn validate_public_inputs_canonical(public_inputs: &Bytes) -> Result<(), &'static str> {
    let mut idx = 0u32;
    while idx < public_inputs.len() {
        let mut w = [0u8; 32];
        public_inputs.slice(idx..idx + 32).copy_into_slice(&mut w);
        if !fr_is_canonical(&w) {
            return Err("non-canonical public input encoding");
        }
        idx += 32;
    }
    Ok(())
}
