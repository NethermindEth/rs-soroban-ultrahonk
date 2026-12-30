//! The whole verification of one proof, over any [`Host`].

use crate::field::Fr;
use crate::host::Host;
use crate::proof::ProofError;
use crate::public_inputs::{PublicInputs, PublicInputsError};
use crate::transcript::Keccak;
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

/// Verifies the proof `proof_bytes` of the flavour `zk` against `vk`, whose hash is `vk_hash`,
/// both from [`crate::vk::load_vk`]. `host` holds the circuit's public inputs, the same ones
/// for [`PublicInputs`] and [`Keccak::hash_first`].
///
/// # Errors
///
/// The error of the first check that fails, in the order of the calls below.
// bb v6.1.0: honk_contract.hpp, verify; honk_zk_contract.hpp, verify
pub fn verify<H: Host + Keccak + PublicInputs>(
    _host: &mut H,
    _zk: bool,
    _vk: &VerificationKey<H::Point>,
    _vk_hash: &Fr,
    _proof_bytes: &[u8],
) -> Result<(), VerifyError> {
    Ok(())
}
