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

use crate::reference::mul_mod;
use crate::reference_sumcheck::{inverse, is_zero};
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

// differs: steps 1 and 3 of `batch_inverse` are functions of their own.
/// develop `batch_inverse`, step 1: `out[i] = vals[0] * ... * vals[i]` for `i < n`.
fn prefix_products<const N: usize>(vals: &[U256; N], out: &mut [U256; N], n: usize) {
    out[0] = vals[0];
    let mut i = 1;
    while i < n {
        out[i] = mul_mod(&out[i - 1], &vals[i]);
        i += 1;
    }
}

/// develop `batch_inverse`, step 3.
fn sweep<const N: usize>(vals: &[U256; N], out: &mut [U256; N], n: usize, inv: U256) {
    let mut inv_acc = inv;
    let mut i = n;
    while i > 1 {
        i -= 1;
        out[i] = mul_mod(&inv_acc, &out[i - 1]);
        inv_acc = mul_mod(&inv_acc, &vals[i]);
    }
    out[0] = inv_acc;
}

/// develop `batch_inverse` (`field.rs`) on `vals[..n]` and `out[..n]`; `true` on success.
// differs: develop's `assert_eq!` of the two lengths is gone: one length `n` serves both.
// differs: `bool` in place of `Result<(), &'static str>`; the caller maps either error alike.
pub fn batch_inverse<const N: usize>(vals: &[U256; N], out: &mut [U256; N], n: usize) -> bool {
    if n == 0 {
        return true;
    }
    prefix_products(vals, out, n);
    if is_zero(&out[n - 1]) {
        return false;
    }
    // differs: develop inverts on the host (`bn254_fr_inv`); crypto-bigint here.
    let inv_acc = inverse(&out[n - 1]);
    sweep(vals, out, n, inv_acc);
    true
}
