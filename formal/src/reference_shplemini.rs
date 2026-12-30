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

/// Upper bound on `log_circuit_size`. Arrays indexed by sumcheck round have
/// this length; a proof fills the first `log_circuit_size` entries.
pub const CONST_PROOF_SIZE_LOG_N: usize = 25;

pub const NUMBER_UNSHIFTED: usize = 36;

/// Entities a ZK proof adds in front of the others: the Gemini masking
/// polynomial.
pub const NUM_MASKING_POLYNOMIALS: usize = 1;

pub const NUMBER_UNSHIFTED_ZK: usize = NUMBER_UNSHIFTED + NUM_MASKING_POLYNOMIALS;

pub const NUMBER_OF_PRECOMPUTED_ENTITIES: usize = 28;

/// Commitments to the Libra polynomials in a ZK proof.
pub const LIBRA_COMMITMENTS: usize = 3;

const MAX_MSM_SIZE: usize = Flavour::Zk.msm_size(CONST_PROOF_SIZE_LOG_N);

const MAX_INVERSIONS: usize = 3 * CONST_PROOF_SIZE_LOG_N + 3;

// bb v6.1.0: honk_zk_contract.hpp, SUBGROUP_GENERATOR and SUBGROUP_GENERATOR_INVERSE
const SUBGROUP_GENERATOR: Word = [
    0x07, 0xb0, 0xc5, 0x61, 0xa6, 0x14, 0x84, 0x04, 0xf0, 0x86, 0x20, 0x4a, 0x9f, 0x36, 0xff, 0xb0,
    0x61, 0x79, 0x42, 0x54, 0x67, 0x50, 0xf2, 0x30, 0xc8, 0x93, 0x61, 0x91, 0x74, 0xa5, 0x7a, 0x76,
];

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

fn neg(self) -> U256 {
    U256::zero(self.0.env()) - &self
}

/// Unshifted commitments in the batch opening.
pub const fn number_unshifted(self) -> usize {
    match self {
        Flavour::NonZk => NUMBER_UNSHIFTED,
        Flavour::Zk => NUMBER_UNSHIFTED_ZK,
    }
}

/// Number of points in the multi-scalar multiplication of the opening
/// check.
///
/// BB: the length of `scalars` in `verifyShplemini` (`honk_contract.hpp`)
/// and `$MSMSize` (`honk_zk_contract.hpp`).
pub const fn msm_size(self, log_n: usize) -> usize {
    match self {
        Flavour::NonZk => NUMBER_UNSHIFTED + log_n + 2,
        Flavour::Zk => NUMBER_UNSHIFTED_ZK + log_n + LIBRA_COMMITMENTS + 2,
    }
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, computeSquares
// squares[i] = r^(2^i), not r^i
fn compute_squares(r: &U256, log_n: usize) -> [U256; CONST_PROOF_SIZE_LOG_N] {
    let mut squares = U256::zero_array();
    squares[0] = r.clone();
    for i in 1..log_n {
        squares[i] = &squares[i - 1] * &squares[i - 1];
    }
    squares
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, computeFoldPosEvaluations
fn compute_fold_pos_evaluations(
    sumcheck_u_challenges: &[U256; CONST_PROOF_SIZE_LOG_N],
    mut batched_eval_accumulator: U256,
    gemini_evaluations: &[U256; CONST_PROOF_SIZE_LOG_N],
    gemini_eval_challenge_powers: &[U256; CONST_PROOF_SIZE_LOG_N],
    denominator_inverses: &[U256],
    log_n: usize,
) -> [U256; CONST_PROOF_SIZE_LOG_N] {
    let one = U256::one();
    let two = U256::from_u64(2);
    let mut fold_pos_evaluations = U256::zero_array();
    for ((((fold_pos, challenge_power), u), gemini_evaluation), denominator_inverse) in
        fold_pos_evaluations
            .iter_mut()
            .zip(gemini_eval_challenge_powers)
            .zip(sumcheck_u_challenges)
            .zip(gemini_evaluations)
            .zip(denominator_inverses)
            .take(log_n)
            .rev()
    {
        let batched_eval_round_acc = challenge_power * &batched_eval_accumulator * &two
            - &(gemini_evaluation * &(challenge_power * &(&one - u) - u));
        batched_eval_accumulator = batched_eval_round_acc * denominator_inverse;
        *fold_pos = batched_eval_accumulator.clone();
    }
    fold_pos_evaluations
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

/// Multi-scalar multiplication on G1: ∑ sᵢ·Cᵢ
///
/// Thin shim over the host-native `Bn254::g1_msm` which dispatches to a
/// Pippenger-style multi-scalar multiplication in a single host boundary
/// crossing. Zero-scalar terms are filtered out before the host call because
/// the `Bn254G1Msm` budget cost is charged per input term — skipping them
/// trims both compute and metered budget. Falls back to the point at infinity
/// for empty input because the host's `bn254_g1_msm` returns `InvalidInput`
/// on empty vectors.
///
/// bb v6.1.0: honk_contract.hpp, batchMul
pub fn g1_msm(coms: &[Point], scalars: &[U256]) -> Result<Bn254G1Affine, &'static str> {
    if coms.len() != scalars.len() {
        return Err("msm len mismatch");
    }
    let zero = U256::zero();
    let mut vp: Vec<Bn254G1Affine> = Vec::new();
    let mut vs: Vec<Bn254Fr> = Vec::new();
    for (c, s) in coms.iter().zip(scalars.iter()) {
        if *s == zero {
            continue;
        }
        vp.push_back(c.0.clone());
        vs.push_back(s.0.clone());
    }
    if vp.is_empty() {
        return Ok(Point::infinity().0);
    }
    Ok(env.crypto().bn254().g1_msm(vp, vs))
}
