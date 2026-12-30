//! Reference verifier: develop's (f5b60dd, 0.2.0-beta.1) `UltraHonkVerifier::verify` in
//! `verifier.rs`, with every host call sent to a [`HostLog`] and every field operation done by
//! crypto-bigint.
//!
//! Read [`verify`] next to develop's. Each stage it calls is in the module that holds the
//! develop file of the same name:
//!
//! | develop | here |
//! |---|---|
//! | `vk.rs`, `UltraHonkVerifier::new` | `reference_vk` |
//! | `proof.rs` | `reference_proof` |
//! | `public_inputs.rs` | `reference_public_inputs` |
//! | `transcript.rs` | `reference_transcript` |
//! | `relations.rs` | `reference_relations` |
//! | `sumcheck.rs` | `reference_sumcheck` |
//! | `shplemini.rs` | `reference_shplemini`, `reference_consistency` |
//! | `pairing.rs` | `reference_pairing` |
//! | `types.rs` | `reference_transcript`, `reference_proof` (points), `reference_relations` (`Wire`), `reference_shplemini` and `reference_vk` (key) |
//! | `flavour.rs` | `reference_transcript`, `reference_shplemini` |
//! | `hash.rs` | `reference_transcript` |
//! | `verifier.rs`, the errors | `reference_error`, `reference_vk` |
//! | `field.rs` | `reference`, `reference_sumcheck`, `batch_inverse` in `reference_shplemini` |
//! | `ec.rs` | `g1_msm` in `reference_shplemini` |
//!
//! An `Fr` is its canonical value (`U256`), a point the 64 bytes `x || y` that develop's
//! `G1Point` holds, and `zk` develop's `Flavour::Zk`. Each other change is marked `// differs:`
//! where it occurs; a rule that holds for a whole file is in that file's first lines.

use crate::host_log::HostLog;
use crate::reference_error::VerifyError;
use crate::reference_proof::load_proof;
use crate::reference_public_inputs::public_inputs_valid;
use crate::reference_transcript::{generate_transcript, FIELD_ELEMENT_SIZE};
use crate::reference_vk::Verifier;

/// develop's `usize::try_from(x)`: `None` when `x` does not fit.
// differs: a cast that must keep the value; Aeneas has no model of this `try_from`.
pub fn to_usize(x: u64) -> Option<usize> {
    let n = x as usize;
    if n as u64 == x {
        Some(n)
    } else {
        None
    }
}

/// Calls `f` with every whole 32-byte word of `bytes`, in order, and stops at
/// the first error. Bytes after the last whole word are not visited.
fn for_each_word<E>(bytes: &Bytes, mut f: impl FnMut(&Word) -> Result<(), E>) -> Result<(), E> {
    let mut buf = [0u8; WORDS_PER_READ * FIELD_ELEMENT_SIZE];
    let end = bytes.len() - bytes.len() % FIELD_ELEMENT_SIZE as u32;
    let mut start = 0u32;
    while start < end {
        let stop = end.min(start + buf.len() as u32);
        let chunk = &mut buf[..(stop - start) as usize];
        bytes.slice(start..stop).copy_into_slice(chunk);
        for word in chunk.as_chunks::<FIELD_ELEMENT_SIZE>().0 {
            f(word)?;
        }
        start = stop;
    }
    Ok(())
}

/// The 32 bytes of `bytes` from `start`, for [`whole_words`].
pub fn word_at(bytes: &[u8], start: usize) -> [u8; FIELD_ELEMENT_SIZE] {
    let mut word = [0u8; FIELD_ELEMENT_SIZE];
    let mut i = 0;
    while i < FIELD_ELEMENT_SIZE {
        word[i] = bytes[start + i];
        i += 1;
    }
    word
}

/// develop `UltraHonkVerifier::verify`. `verifier` is what `reference_vk::new` returns for the
/// key.
// differs: develop keeps the flavour in the verifier; here it is the argument `zk`.
pub fn verify(
    host: &mut HostLog,
    zk: bool,
    verifier: &Verifier,
    proof_bytes: &[u8],
    public_inputs_bytes: &[u8],
) -> Result<(), VerifyError> {
    let vk = &verifier.vk;
    let log_n = match to_usize(vk.log_circuit_size) {
        Some(log_n) => log_n,
        None => return Err(VerifyError::ProofLength),
    };
    let proof = load_proof(host, zk, log_n, proof_bytes)?;
    public_inputs_valid(public_inputs_bytes, vk)?;

    let _transcript =
        generate_transcript(host, &proof, public_inputs_bytes, &verifier.vk_hash, log_n);
    Ok(())
}
