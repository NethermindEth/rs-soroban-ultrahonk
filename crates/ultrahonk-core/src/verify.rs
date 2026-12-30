//! The whole verification of one proof, over any [`Host`].

use crate::field::{Fr, Plain};
use crate::host::Host;
use crate::pairing::fold_and_check_pairing;
use crate::point::negate_y;
use crate::proof::{load_proof, Proof, ProofError, Word};
use crate::public_inputs::{
    check_public_inputs, compute_public_input_delta, PublicInputs, PublicInputsError,
};
use crate::shplemini::verify_shplemini;
use crate::sumcheck::verify_sumcheck;
use crate::transcript::{generate_transcript, Keccak};
use crate::types::{Transcript, CONST_PROOF_SIZE_LOG_N, GROUP_ELEMENT_SIZE};
use crate::vk::VerificationKey;
use crate::CheckError;

/// Why [`verify`] rejected a proof: every error of its stages, by name.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum VerifyError {
    /// [`ProofError::ProofLength`].
    ProofLength,
    /// [`PublicInputsError::PublicInputsLength`].
    PublicInputsLength,
    /// [`ProofError::NonCanonicalField`] or [`PublicInputsError::NonCanonicalField`].
    NonCanonicalField,
    /// [`ProofError::LimbOutOfRange`].
    LimbOutOfRange,
    /// [`ProofError::InvalidPoint`].
    InvalidPoint,
    /// [`ProofError::PointAtInfinity`].
    PointAtInfinity,
    /// The denominator of the public-input delta is zero, or its inverse hint is wrong.
    InvertOfZero,
    /// [`CheckError::SumcheckFailed`].
    SumcheckFailed,
    /// [`CheckError::GeminiChallengeInSubgroup`].
    GeminiChallengeInSubgroup,
    /// [`CheckError::ConsistencyCheckFailed`].
    ConsistencyCheckFailed,
    /// [`CheckError::ShpleminiFailed`], or the pairing check failed.
    ShpleminiFailed,
}

impl From<ProofError> for VerifyError {
    fn from(error: ProofError) -> Self {
        match error {
            ProofError::ProofLength => Self::ProofLength,
            ProofError::LimbOutOfRange => Self::LimbOutOfRange,
            ProofError::NonCanonicalField => Self::NonCanonicalField,
            ProofError::InvalidPoint => Self::InvalidPoint,
            ProofError::PointAtInfinity => Self::PointAtInfinity,
        }
    }
}

impl From<PublicInputsError> for VerifyError {
    fn from(error: PublicInputsError) -> Self {
        match error {
            PublicInputsError::PublicInputsLength => Self::PublicInputsLength,
            PublicInputsError::NonCanonicalField => Self::NonCanonicalField,
        }
    }
}

impl From<CheckError> for VerifyError {
    fn from(error: CheckError) -> Self {
        match error {
            CheckError::SumcheckFailed => Self::SumcheckFailed,
            CheckError::GeminiChallengeInSubgroup => Self::GeminiChallengeInSubgroup,
            CheckError::ConsistencyCheckFailed => Self::ConsistencyCheckFailed,
            CheckError::ShpleminiFailed => Self::ShpleminiFailed,
        }
    }
}

/// The bytes of the G1 generator `(1, 2)`.
fn generator_bytes() -> [u8; GROUP_ELEMENT_SIZE] {
    let mut bytes = [0u8; GROUP_ELEMENT_SIZE];
    bytes[31] = 1;
    bytes[63] = 2;
    bytes
}

/// `-point`. The `y` coordinate of `point` must be below `p`, as the parser's point check
/// ensures.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, negateInplace
fn negate<H: Host>(host: &H, point: &H::Point) -> H::Point {
    let mut bytes = host.point_bytes(point);
    let mut y: Word = [0; 32];
    y.copy_from_slice(&bytes[32..]);
    bytes[32..].copy_from_slice(&negate_y(&y));
    host.point_from_bytes(&bytes)
}

/// [`verify_sumcheck`] of a parsed proof.
fn sumcheck<P>(proof: &Proof<P>, tp: &Transcript, log_n: usize) -> Result<(), CheckError> {
    let zero = Fr::ZERO;
    let plain_zero = Plain::ZERO;
    let (libra_sum, libra_evaluation) = match &proof.zk {
        None => (&plain_zero, &zero),
        Some(zk) => (&zk.libra_sum, &zk.libra_evaluation),
    };
    verify_sumcheck(
        log_n,
        &proof.sumcheck_univariates,
        &proof.sumcheck_evaluations,
        libra_sum,
        libra_evaluation,
        tp,
    )
}

/// Verifies the proof `proof_bytes` of the flavour `zk` against `vk`, whose hash is `vk_hash`,
/// both from [`crate::vk::load_vk`]. `host` holds the circuit's public inputs, the same ones
/// for [`PublicInputs`] and [`Keccak::hash_first`].
///
/// # Errors
///
/// The error of the first check that fails, in the order of the calls below.
// bb v6.1.0: honk_contract.hpp, verify; honk_zk_contract.hpp, verify
pub fn verify<H: Host + Keccak + PublicInputs>(
    host: &mut H,
    zk: bool,
    vk: &VerificationKey<H::Point>,
    vk_hash: &Fr,
    proof_bytes: &[u8],
) -> Result<(), VerifyError> {
    // Checked before the cast, which would drop the high bits on a 32-bit target.
    if vk.log_circuit_size > CONST_PROOF_SIZE_LOG_N as u64 {
        return Err(VerifyError::ProofLength);
    }
    let log_n = vk.log_circuit_size as usize;
    let infinity = host.point_from_bytes(&[0u8; GROUP_ELEMENT_SIZE]);
    let mut proof = Proof::empty(&infinity);
    load_proof(host, zk, log_n, proof_bytes, &mut proof)?;
    check_public_inputs(host, vk.num_public_inputs)?;

    let mut tp = generate_transcript(host, zk, proof_bytes, vk_hash, log_n);
    tp.rel_params.public_inputs_delta = match compute_public_input_delta(
        host,
        &proof.pairing_point_object,
        &tp.rel_params.beta,
        &tp.rel_params.gamma,
        vk.pub_inputs_offset,
    ) {
        Some(delta) => delta,
        None => return Err(VerifyError::InvertOfZero),
    };

    sumcheck(&proof, &tp, log_n)?;
    let generator = host.point_from_bytes(&generator_bytes());
    let p0 = verify_shplemini(
        host,
        &proof,
        vk.log_circuit_size,
        &vk.commitments,
        &tp,
        &generator,
    )?;
    let p1 = negate(host, &proof.kzg_quotient);
    if fold_and_check_pairing(host, &proof.pairing_point_object, &p0, &p1)? {
        Ok(())
    } else {
        Err(VerifyError::ShpleminiFailed)
    }
}
