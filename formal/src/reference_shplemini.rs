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

use crate::reference_transcript::Point;
use crypto_bigint::U256;

pub const NUMBER_OF_PRECOMPUTED_ENTITIES: usize = 28;

/// The BN254 base-field modulus p, least significant word first (SDK 30.0.0 `bn254.rs`,
/// `BN254_MODULUS`).
pub const P: U256 = U256::from_words([
    0x3c20_8c16_d87c_fd47,
    0x9781_6a91_6871_ca8d,
    0xb850_45b6_8181_585d,
    0x3064_4e72_e131_a029,
]);

/// develop `VerificationKey` (`types.rs`).
pub struct VerificationKey {
    pub log_circuit_size: u64,
    pub num_public_inputs: u64,
    pub pub_inputs_offset: u64,
    pub commitments: [Point; NUMBER_OF_PRECOMPUTED_ENTITIES],
}

/// Montgomery batch inversion: compute all inverses of `vals[..n]` using a
/// single field inversion + 3*(n-1) multiplications, writing results into `out`.
/// Both `vals` and `out` must have the same length.
/// Returns an error if any element is zero (the product is non-invertible).
pub fn batch_inverse(vals: &[U256], out: &mut [U256]) -> Result<(), &'static str> {
    let n = vals.len();
    assert_eq!(n, out.len(), "batch_inverse: len mismatch");

    if n == 0 {
        return Ok(());
    }

    // 1) Build prefix products in `out`: out[i] = vals[0] * vals[1] * ... * vals[i]
    out[0] = vals[0].clone();
    for i in 1..n {
        out[i] = &out[i - 1] * &vals[i];
    }

    // 2) Invert the total product
    if out[n - 1].is_zero() {
        return Err("denominator is zero");
    }
    let mut inv_acc = out[n - 1].inverse();

    // 3) Sweep back to recover individual inverses
    for i in (1..n).rev() {
        out[i] = &inv_acc * &out[i - 1];
        inv_acc = inv_acc * &vals[i];
    }
    out[0] = inv_acc;
    Ok(())
}
