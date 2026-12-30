//! Constants, the entity order and the challenge types shared by the checks of this crate.
//!
//! The layouts follow Barretenberg 6.1.0 for both proof flavours of its Keccak verifier:
//! `UltraKeccakFlavor` (non-ZK) and `UltraKeccakZKFlavor`.
//!
//! BB reference (v6.1.0): `dsl/acir_proofs/honk_contract.hpp` and `honk_zk_contract.hpp`
//! for the constants, the `WIRE` enum and the structs;
//! `flavor/generated/ultra_flavor_generated.hpp` for the entity order.

use crate::field::Fr;

/// Upper bound on `log_circuit_size`. Arrays indexed by sumcheck round have
/// this length; a proof fills the first `log_circuit_size` entries.
pub const CONST_PROOF_SIZE_LOG_N: usize = 25;
pub const NUMBER_OF_SUBRELATIONS: usize = 31;
/// Powers of alpha that batch the subrelations: `alpha, ..., alpha^30`.
pub const NUMBER_OF_ALPHAS: usize = NUMBER_OF_SUBRELATIONS - 1;
/// Coefficients in one sumcheck round univariate of a non-ZK proof.
pub const BATCHED_RELATION_PARTIAL_LENGTH: usize = 8;
/// Coefficients in one sumcheck round univariate of a ZK proof.
pub const ZK_BATCHED_RELATION_PARTIAL_LENGTH: usize = 9;
pub const NUMBER_OF_ENTITIES: usize = 41;
/// Entities a ZK proof adds in front of the others: the Gemini masking polynomial.
pub const NUM_MASKING_POLYNOMIALS: usize = 1;
pub const NUMBER_OF_ENTITIES_ZK: usize = NUMBER_OF_ENTITIES + NUM_MASKING_POLYNOMIALS;
/// Commitments to witness polynomials at the start of every proof.
pub const NUMBER_OF_WITNESS_ENTITIES: usize = 8;
/// Commitments to the Libra polynomials in a ZK proof.
pub const LIBRA_COMMITMENTS: usize = 3;
/// Limbs of the pairing-point object: two G1 points, each coordinate split into a low limb of
/// 136 bits and a high limb of 120 bits.
pub const PAIRING_POINTS_SIZE: usize = 8;
/// Bytes of a scalar in a proof: big-endian.
pub const FIELD_ELEMENT_SIZE: usize = 32;
/// Bytes of a G1 point in a proof: `x` then `y`.
pub const GROUP_ELEMENT_SIZE: usize = 64;
/// Evaluations of the Libra polynomials in a ZK proof.
pub const LIBRA_EVALUATIONS: usize = 4;
// bb v6.1.0: honk_zk_contract.hpp, SUBGROUP_SIZE
pub const SUBGROUP_SIZE: usize = 256;
// bb v6.1.0: honk_zk_contract.hpp, LIBRA_UNIVARIATES_LENGTH
pub const LIBRA_UNIVARIATES_LENGTH: usize = 9;
/// Unshifted entities of a non-ZK proof: the precomputed and the witness entities.
pub const NUMBER_UNSHIFTED: usize = 36;
/// Unshifted entities of a ZK proof: the Gemini masking polynomial, then the others.
pub const NUMBER_UNSHIFTED_ZK: usize = NUMBER_UNSHIFTED + NUM_MASKING_POLYNOMIALS;
/// Entities whose shift is opened too: `Wl`, `Wr`, `Wo`, `W4` and `ZPerm`.
pub const NUMBER_TO_BE_SHIFTED: usize = 5;
/// Commitments stored in the verification key: `Wire::Sigma1` up to
/// `Wire::QPoseidon2Internal`.
pub const NUMBER_OF_PRECOMPUTED_ENTITIES: usize = 28;
/// Openings of the Libra polynomials that the ZK opening check batches.
// bb v6.1.0: honk_zk_contract.hpp, NUM_SMALL_IPA_OPENING_CLAIMS
pub const NUM_SMALL_IPA_OPENING_CLAIMS: usize = 5;
// bb v6.1.0: honk_zk_contract.hpp, SMALL_IPA_BOUNDARY_OPENING_IDX
pub const SMALL_IPA_BOUNDARY_OPENING_IDX: usize = 3;

/// Unshifted commitments in the batch opening.
pub const fn number_unshifted(zk: bool) -> usize {
    if zk {
        NUMBER_UNSHIFTED_ZK
    } else {
        NUMBER_UNSHIFTED
    }
}

/// Terms of the batch opening MSM for a circuit with `log_n` sumcheck rounds.
///
/// BB: the length of `scalars` in `verifyShplemini` (`honk_contract.hpp`) and `$MSMSize`
/// (`honk_zk_contract.hpp`).
pub const fn msm_size(zk: bool, log_n: usize) -> usize {
    if zk {
        NUMBER_UNSHIFTED_ZK + log_n + LIBRA_COMMITMENTS + 2
    } else {
        NUMBER_UNSHIFTED + log_n + 2
    }
}

/// Position of every polynomial in bb's entity order.
///
/// Indices 0–27 are the precomputed polynomials, in the order their
/// commitments are stored in the verification key. Indices 28–35 are the
/// witness polynomials, and 36–40 are the shifts of `Wl`, `Wr`, `Wo`, `W4`
/// and `ZPerm`. Sumcheck evaluations use the same positions. In a ZK proof
/// the evaluation of the Gemini masking polynomial is sent before them and is
/// kept apart from them, so these indices hold for both flavours.
///
/// BB: `WIRE` in `honk_contract.hpp`, which mirrors
/// `UltraFlavor_Generated::EntityId`.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Wire {
    Sigma1 = 0,
    Sigma2 = 1,
    Sigma3 = 2,
    Sigma4 = 3,
    Id1 = 4,
    Id2 = 5,
    Id3 = 6,
    Id4 = 7,
    LagrangeFirst = 8,
    LagrangeLast = 9,
    QLookup = 10,
    Table1 = 11,
    Table2 = 12,
    Table3 = 13,
    Table4 = 14,
    Qm = 15,
    Qr = 16,
    Qo = 17,
    Qc = 18,
    Ql = 19,
    Q4 = 20,
    QArith = 21,
    QRange = 22,
    QElliptic = 23,
    QMemory = 24,
    QNnf = 25,
    QPoseidon2External = 26,
    QPoseidon2Internal = 27,
    Wl = 28,
    Wr = 29,
    Wo = 30,
    W4 = 31,
    ZPerm = 32,
    LookupInverses = 33,
    LookupReadCounts = 34,
    LookupReadTags = 35,
    WlShift = 36,
    WrShift = 37,
    WoShift = 38,
    W4Shift = 39,
    ZPermShift = 40,
}

impl Wire {
    /// The entity's position in an evaluation array.
    // bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, wire
    pub const fn index(self) -> usize {
        self as usize
    }
}

/// Challenges and derived values the relations take as parameters.
///
/// BB: `Honk.RelationParameters`
#[derive(Clone, Debug)]
pub struct RelationParameters {
    pub eta: Fr,
    /// Additive offset of the ROM log-derivative relation.
    pub rom_logup_gamma: Fr,
    pub beta: Fr,
    pub gamma: Fr,
    pub public_inputs_delta: Fr,
}

/// All Fiat–Shamir challenges of one proof.
///
/// BB: `Transcript` and `ZKTranscript`
#[derive(Clone, Debug)]
pub struct Transcript {
    pub rel_params: RelationParameters,
    pub alphas: [Fr; NUMBER_OF_ALPHAS],
    pub gate_challenges: [Fr; CONST_PROOF_SIZE_LOG_N],
    /// `Some` for a ZK proof, `None` otherwise.
    pub libra_challenge: Option<Fr>,
    pub sumcheck_u_challenges: [Fr; CONST_PROOF_SIZE_LOG_N],
    pub rho: Fr,
    pub gemini_r: Fr,
    pub shplonk_nu: Fr,
    pub shplonk_z: Fr,
}
