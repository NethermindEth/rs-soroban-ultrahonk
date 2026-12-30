//! develop's (f5b60dd, 0.2.0-beta.1) `VerifyError` in `verifier.rs`: the errors of the reference
//! verification.

/// develop `VerifyError`, the same variants in the same order.
// differs: without the codes 9201 to 9211, which only the contract interface reads.
#[derive(Clone, Copy)]
pub enum VerifyError {
    ProofLength,
    PublicInputsLength,
    NonCanonicalField,
    LimbOutOfRange,
    InvalidPoint,
    PointAtInfinity,
    InvertOfZero,
    SumcheckFailed,
    GeminiChallengeInSubgroup,
    ConsistencyCheckFailed,
    ShpleminiFailed,
}
