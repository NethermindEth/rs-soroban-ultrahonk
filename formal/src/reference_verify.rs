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
use crate::reference_pairing::fold_and_check_pairing;
use crate::reference_proof::load_proof;
use crate::reference_public_inputs::{compute_public_input_delta, public_inputs_valid};
use crate::reference_shplemini::verify_shplemini;
use crate::reference_sumcheck::verify_sumcheck;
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

/// develop `for_each_word`: the whole 32-byte words of `bytes`, in order.
// differs: returns the words; develop passes each to a closure, which Aeneas does not translate.
pub fn whole_words(bytes: &[u8]) -> Vec<[u8; FIELD_ELEMENT_SIZE]> {
    let mut words = Vec::new();
    let count = bytes.len() / FIELD_ELEMENT_SIZE;
    let mut i = 0;
    while i < count {
        words.push(word_at(bytes, i * FIELD_ELEMENT_SIZE));
        i += 1;
    }
    words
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

    let mut transcript =
        generate_transcript(host, &proof, public_inputs_bytes, &verifier.vk_hash, log_n);
    transcript.rel_params.public_inputs_delta = compute_public_input_delta(
        &whole_words(public_inputs_bytes),
        &proof.pairing_point_object,
        &transcript.rel_params.beta,
        &transcript.rel_params.gamma,
        vk.pub_inputs_offset,
    )?;

    verify_sumcheck(&proof, &transcript, vk)?;
    let (p0, p1) = verify_shplemini(host, &proof, vk, &transcript)?;
    fold_and_check_pairing(host, &proof.pairing_point_object, &p0, &p1)
}
