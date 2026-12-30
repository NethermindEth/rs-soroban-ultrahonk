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
use crate::reference_transcript::FIELD_ELEMENT_SIZE;
use crate::reference_vk::Verifier;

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
    _host: &mut HostLog,
    _zk: bool,
    _verifier: &Verifier,
    _proof_bytes: &[u8],
    _public_inputs_bytes: &[u8],
) -> Result<(), VerifyError> {
    // No stage yet: the next steps add them here and to the optimised `verify`.
    Ok(())
}
