//! Reference Shplemini: develop's (f5b60dd, 0.2.0-beta.1) `verify_shplemini`,
//! `batch_opening_claim`, `compute_squares` and `compute_fold_pos_evaluations` (`shplemini.rs`),
//! `batch_inverse` (`field.rs`) and `g1_msm` (`ec.rs`), rewritten by hand.
//!
//! Field operations, which develop runs on the host as `Bn254Fr` calls, are crypto-bigint
//! arithmetic modulo r on canonical values. The one group call, the MSM, goes to a [`HostLog`]
//! as [`HostLog::msm_u256`]. develop's host inverse is a crypto-bigint inverse here; the claim
//! keeps the core's inverse hint out of the compared calls. Every other change from develop is
//! marked `// differs:`. Throughout, develop's `for` loops over iterators are `while` loops over
//! indices with the same order, and develop's slices of fixed arrays are the arrays with a
//! length, for the translation to Lean.

use crypto_bigint::U256;

/// Commitments stored in the verification key: `Wire::Sigma1` up to
/// `Wire::QPoseidon2Internal`.
pub const NUMBER_OF_PRECOMPUTED_ENTITIES: usize = 28;

/// The BN254 base-field modulus p, least significant word first (SDK 30.0.0 `bn254.rs`,
/// `BN254_MODULUS`).
pub const P: U256 = U256::from_words([
    0x3c20_8c16_d87c_fd47,
    0x9781_6a91_6871_ca8d,
    0xb850_45b6_8181_585d,
    0x3064_4e72_e131_a029,
]);

/// Verification key of a bb 6.1 Keccak circuit. Both flavours use the same
/// key.
///
/// The binary key is three 32-byte big-endian integers followed by 28 G1
/// commitments of 64 bytes each (`x || y`), 1,888 bytes in total.
///
/// BB: `NativeVerificationKey_` in `flavor/flavor.hpp`, whose
/// `to_field_elements` gives the field order.
#[derive(Clone, Debug)]
pub struct VerificationKey {
    pub log_circuit_size: u64,
    /// Number of public inputs including the `PAIRING_POINTS_SIZE` limbs of
    /// the pairing-point object.
    pub num_public_inputs: u64,
    pub pub_inputs_offset: u64,
    /// Commitments to the precomputed polynomials, indexed by [`Wire`].
    pub commitments: [Point; NUMBER_OF_PRECOMPUTED_ENTITIES],
}
