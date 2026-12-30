/// Why a proof was rejected.
///
/// The variants up to [`Self::PointAtInfinity`] report malformed input and
/// the ones after it report a failed check. Each of bb's Solidity errors that
/// can be reached from a proof has a counterpart here, named in its comment.
// Contracts expose these numbers to clients: never renumber or reuse one, here or in `VkLoadError`.
#[contracterror]
#[repr(u32)]
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum VerifyError {
    /// The proof's byte length is not the one its flavour and the key's
    /// `log_circuit_size` give.
    // bb v6.1.0: honk_contract.hpp, Errors.ProofLengthWrongWithLogN
    ProofLength = 9201,
    /// The public inputs are not a whole number of 32-byte words, or their
    /// count differs from the key's.
    // bb v6.1.0: honk_contract.hpp, Errors.PublicInputsLengthWrong
    PublicInputsLength = 9202,
    /// A field element in the proof or the public inputs is at or above the
    /// scalar-field modulus.
    // bb v6.1.0: honk_contract.hpp, Errors.ValueGeFieldOrder
    NonCanonicalField = 9203,
    /// A limb of the pairing-point object is wider than 136 bits (low limb)
    /// or 120 bits (high limb).
    // bb v6.1.0: honk_contract.hpp, Errors.ValueGeLimbMax
    LimbOutOfRange = 9204,
    /// A G1 point in the proof has a coordinate at or above the base-field
    /// modulus, or is not on the curve.
    // bb v6.1.0: honk_contract.hpp, Errors.ValueGeGroupOrder
    InvalidPoint = 9205,
    /// The point at infinity appears where bb rejects it.
    // bb v6.1.0: honk_contract.hpp, Errors.PointAtInfinity
    PointAtInfinity = 9206,
    /// A value that has to be inverted is zero. This is the denominator of
    /// the public-input delta.
    // bb v6.1.0: honk_contract.hpp, Errors.InvertOfZero
    InvertOfZero = 9207,
    /// A sumcheck round or the final relation check failed.
    // bb v6.1.0: honk_contract.hpp, Errors.SumcheckFailed
    SumcheckFailed = 9208,
    /// ZK only: the Gemini challenge lies in the Libra subgroup.
    // bb v6.1.0: honk_zk_contract.hpp, Errors.GeminiChallengeInSubgroup
    GeminiChallengeInSubgroup = 9209,
    /// ZK only: the Libra evaluations are inconsistent.
    // bb v6.1.0: honk_zk_contract.hpp, Errors.ConsistencyCheckFailed
    ConsistencyCheckFailed = 9210,
    /// The batch opening or the final pairing check failed.
    // bb v6.1.0: honk_contract.hpp, Errors.ShpleminiFailed
    ShpleminiFailed = 9211,
}
