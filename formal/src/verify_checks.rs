//! The end-to-end claim: the optimised verifier (the core's key loading, then
//! `ultrahonk_core::verify::verify`) makes the same host calls as develop's verifier
//! (`reference_vk`, then `reference_verify::verify`) and ends the same way.
//!
//! Each side runs on its own fresh [`HostLog`] over the same rejected points, public inputs and
//! host answers. The claim covers every host that meets the conditions in `README.md`, "What the
//! host must do". The core's inverse hints are not calls: develop computes its inverses exactly.
//! When a hint answer is wrong, the claim asks only that the core rejects; develop's side does
//! not run. `check.sh` requires a Lean proof that the claim returns `true` for every input. It
//! returns `true` without a comparison above [`MAX_PUBLIC_INPUT_BYTES`].

use crate::host_log::{same_calls, Answers, Bytes64, HostLog, Words};
use crate::reference::{mul_mod, same};
use crate::reference_error::VerifyError as RefError;
use crate::reference_transcript::{decode, Point};
use crate::reference_verify;
use crate::reference_vk::{self, VkLoadError};
use crypto_bigint::U256;
use ultrahonk_core::field::Fr;
use ultrahonk_core::verify::{self as core_verify, VerifyError};
use ultrahonk_core::vk::{self as core_vk, VkError};

/// Entry `i` of `a`, or zeros past the end, as `HostLog` answers.
fn answer_at(a: &[[u8; 32]], i: usize) -> [u8; 32] {
    if i < a.len() {
        a[i]
    } else {
        [0u8; 32]
    }
}

/// Whether hint `k` got the inverse of its scalar as `inverses[k]`, read modulo r, for every
/// `k`: the scalar times the answer is 1 modulo r.
pub fn hints_correct(hints: &[Words], inverses: &[[u8; 32]]) -> bool {
    let one = U256::ONE;
    let mut k = 0;
    while k < hints.len() {
        let product = mul_mod(
            &U256::from_words(hints[k]),
            &decode(&answer_at(inverses, k)),
        );
        if !same(&product, &one) {
            return false;
        }
        k += 1;
    }
    true
}

/// The key and hash that the optimised contract verifies with: its constructor loads and stores
/// the key, and `verify_proof` reloads it unchecked.
pub fn stored_key(
    log: &mut HostLog,
    vk_bytes: &[u8],
) -> Result<(core_vk::VerificationKey<Bytes64>, Fr), VkError> {
    let infinity = Bytes64([0u8; 64]);
    let (vk, hash) = core_vk::load_vk(log, &infinity, vk_bytes)?;
    let stored = core_vk::store_vk(log, &vk, &hash);
    Ok(core_vk::reload_vk(log, &infinity, &stored))
}

/// `ours` is the variant of the same name as `theirs`.
pub fn same_vk_error(ours: VkError, theirs: VkLoadError) -> bool {
    matches!(
        (ours, theirs),
        (VkError::InvalidLength, VkLoadError::InvalidLength)
            | (VkError::InvalidParameters, VkLoadError::InvalidParameters)
            | (VkError::InvalidPoint, VkLoadError::InvalidPoint)
    )
}

/// The claim's bound on the public inputs. The verifiers hash fewer than 4,096 bytes together with
/// them, so every length stays below `usize::MAX`, also where `usize` has 32 bits.
pub const MAX_PUBLIC_INPUT_BYTES: usize = 1 << 31;

/// `ours` is the variant of the same name as `theirs`.
pub fn same_verify_error(ours: VerifyError, theirs: RefError) -> bool {
    matches!(
        (ours, theirs),
        (VerifyError::ProofLength, RefError::ProofLength)
            | (
                VerifyError::PublicInputsLength,
                RefError::PublicInputsLength
            )
            | (VerifyError::NonCanonicalField, RefError::NonCanonicalField)
            | (VerifyError::LimbOutOfRange, RefError::LimbOutOfRange)
            | (VerifyError::InvalidPoint, RefError::InvalidPoint)
            | (VerifyError::PointAtInfinity, RefError::PointAtInfinity)
            | (VerifyError::InvertOfZero, RefError::InvertOfZero)
            | (VerifyError::SumcheckFailed, RefError::SumcheckFailed)
            | (
                VerifyError::GeminiChallengeInSubgroup,
                RefError::GeminiChallengeInSubgroup
            )
            | (
                VerifyError::ConsistencyCheckFailed,
                RefError::ConsistencyCheckFailed
            )
            | (VerifyError::ShpleminiFailed, RefError::ShpleminiFailed)
    )
}

/// Both accept, both reject the key with the variant of the same name, or both reject the proof
/// with the variant of the same name.
pub fn same_outcome(
    ours: Result<Result<(), VerifyError>, VkError>,
    theirs: Result<Result<(), RefError>, VkLoadError>,
) -> bool {
    match (ours, theirs) {
        (Ok(Ok(())), Ok(Ok(()))) => true,
        (Ok(Err(e)), Ok(Err(f))) => same_verify_error(e, f),
        (Err(e), Err(f)) => same_vk_error(e, f),
        _ => false,
    }
}

/// The optimised verifier equals develop's, for every key, proof, flavour, set of rejected points
/// and host answers, and for public inputs of at most [`MAX_PUBLIC_INPUT_BYTES`]. Where a host
/// answer to an inverse request is wrong, the claim says only that the core rejects.
///
/// `vk_bytes` is the key as the contract receives it, `zk` the flavour. The point check rejects
/// exactly the points in `bad`, each `x || y`; `answers` holds every host answer, served in call
/// order. If every inverse hint the core requested got the inverse as its answer
/// ([`hints_correct`]), both sides make the same calls and end with the same outcome
/// ([`same_outcome`]). Otherwise the core rejects the proof.
///
/// Each side checks the key once, stores it and reloads it unchecked, as its contract does: the
/// optimised side in [`stored_key`], develop with `new`, `store` and `reload`.
///
/// Inputs the claim does not cover:
/// - More than [`MAX_PUBLIC_INPUT_BYTES`] of `public_inputs`: the claim returns `true`. The
///   first hash copies the key hash, the inputs and a tail into one `Vec`, and that length must
///   stay below `usize::MAX`. A contract has less than 4 GiB of memory.
///
/// Every other input needs no bound. Both sides reject `vk_bytes` unless it is exactly 1,888
/// bytes, and `proof` unless it has the expected length, before they hash either. `bad` and
/// `answers` are only indexed. The calls and the hints grow by one entry for each host call or
/// inverse, and their count has a bound set by `log_n` ≤ 25.
pub fn check_verify(
    vk_bytes: &[u8],
    proof: &[u8],
    public_inputs: &[u8],
    zk: bool,
    bad: &[Point],
    answers: Answers,
) -> bool {
    if public_inputs.len() > MAX_PUBLIC_INPUT_BYTES {
        return true;
    }
    let mut ours = HostLog::new(bad, public_inputs, answers);
    let a = match stored_key(&mut ours, vk_bytes) {
        Ok((vk, vk_hash)) => Ok(core_verify::verify(&mut ours, zk, &vk, &vk_hash, proof)),
        Err(e) => Err(e),
    };
    if !hints_correct(&ours.hints, answers.inverses) {
        return matches!(a, Ok(Err(_)));
    }
    let mut theirs = HostLog::new(bad, public_inputs, answers);
    let b = match reference_vk::new(&mut theirs, vk_bytes) {
        Ok(verifier) => {
            let reloaded = reference_vk::reload(&reference_vk::store(&verifier));
            Ok(reference_verify::verify(
                &mut theirs,
                zk,
                &reloaded,
                proof,
                public_inputs,
            ))
        }
        Err(e) => Err(e),
    };
    same_calls(&ours.calls, &theirs.calls) && same_outcome(a, b)
}
