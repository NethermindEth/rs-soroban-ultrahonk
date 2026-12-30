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

use crate::host_log::HostLog;
use crate::reference::{add_mod, mul_mod, sub_mod};
use crate::reference_consistency::evals_consistency;
use crate::reference_error::VerifyError;
use crate::reference_sumcheck::{inverse, is_zero};
use crate::reference_transcript::{decode, Point, Proof, Transcript};
use crypto_bigint::U256;

const CONST_PROOF_SIZE_LOG_N: usize = 25;
const NUMBER_UNSHIFTED: usize = 36;
const NUM_MASKING_POLYNOMIALS: usize = 1;
const NUMBER_UNSHIFTED_ZK: usize = NUMBER_UNSHIFTED + NUM_MASKING_POLYNOMIALS;
const NUMBER_TO_BE_SHIFTED: usize = 5;
pub const NUMBER_OF_PRECOMPUTED_ENTITIES: usize = 28;
const LIBRA_COMMITMENTS: usize = 3;
const NUM_SMALL_IPA_OPENING_CLAIMS: usize = 5;
const SMALL_IPA_BOUNDARY_OPENING_IDX: usize = 3;
/// develop `Wire::Wl.index()`.
const WL: usize = 28;
/// develop `Flavour::Zk.msm_size(CONST_PROOF_SIZE_LOG_N)`.
// differs: the sum written out; `msm_size` is not a `const fn` here.
const MAX_MSM_SIZE: usize = NUMBER_UNSHIFTED_ZK + CONST_PROOF_SIZE_LOG_N + LIBRA_COMMITMENTS + 2;
const MAX_INVERSIONS: usize = 3 * CONST_PROOF_SIZE_LOG_N + 3;
/// develop `SUBGROUP_GENERATOR`, big-endian.
const SUBGROUP_GENERATOR: [u8; 32] = [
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

/// develop `BatchOpeningClaim`.
pub struct BatchOpeningClaim {
    pub commitments: [Point; MAX_MSM_SIZE],
    pub scalars: [U256; MAX_MSM_SIZE],
    pub len: usize,
}

/// develop `-&x` on `Fr`.
fn neg(x: &U256) -> U256 {
    let zero = U256::ZERO;
    sub_mod(&zero, x)
}

/// develop `Flavour::number_unshifted`.
// differs: the flavour is a `bool`, `true` for `Flavour::Zk`.
pub fn number_unshifted(zk: bool) -> usize {
    if zk {
        NUMBER_UNSHIFTED_ZK
    } else {
        NUMBER_UNSHIFTED
    }
}

/// develop `Flavour::msm_size`.
// differs: the flavour is a `bool`, `true` for `Flavour::Zk`.
pub fn msm_size(zk: bool, log_n: usize) -> usize {
    if zk {
        NUMBER_UNSHIFTED_ZK + log_n + LIBRA_COMMITMENTS + 2
    } else {
        NUMBER_UNSHIFTED + log_n + 2
    }
}

/// develop `G1Point::generator`: `x = 1`, `y = 2`.
pub fn generator() -> Point {
    let mut p = [0u8; 64];
    p[31] = 1;
    p[63] = 2;
    p
}

/// develop `compute_squares`.
pub fn compute_squares(r: &U256, log_n: usize) -> [U256; CONST_PROOF_SIZE_LOG_N] {
    let mut squares = [U256::ZERO; CONST_PROOF_SIZE_LOG_N];
    squares[0] = *r;
    let mut i = 1;
    while i < log_n {
        squares[i] = mul_mod(&squares[i - 1], &squares[i - 1]);
        i += 1;
    }
    squares
}

/// develop `compute_fold_pos_evaluations`.
// differs: `denominator_inverses` is the whole inverse array; develop takes the slice from 3.
pub fn compute_fold_pos_evaluations(
    sumcheck_u_challenges: &[U256; CONST_PROOF_SIZE_LOG_N],
    batched_eval_accumulator: &U256,
    gemini_evaluations: &[U256; CONST_PROOF_SIZE_LOG_N],
    gemini_eval_challenge_powers: &[U256; CONST_PROOF_SIZE_LOG_N],
    inverted: &[U256; MAX_INVERSIONS],
    log_n: usize,
) -> [U256; CONST_PROOF_SIZE_LOG_N] {
    let one = U256::ONE;
    let two = U256::from_u64(2);
    let mut acc = *batched_eval_accumulator;
    let mut fold_pos_evaluations = [U256::ZERO; CONST_PROOF_SIZE_LOG_N];
    let mut i = log_n;
    while i > 0 {
        i -= 1;
        let challenge_power = &gemini_eval_challenge_powers[i];
        let u = &sumcheck_u_challenges[i];
        let round = sub_mod(
            &mul_mod(&mul_mod(challenge_power, &acc), &two),
            &mul_mod(
                &gemini_evaluations[i],
                &sub_mod(&mul_mod(challenge_power, &sub_mod(&one, u)), u),
            ),
        );
        acc = mul_mod(&round, &inverted[3 + i]);
        fold_pos_evaluations[i] = acc;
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

/// Whether one of `xs[..n]` is zero: develop `inverted[..batch_size].iter().any(Fr::is_zero)`.
fn any_zero(xs: &[U256; MAX_INVERSIONS], n: usize) -> bool {
    let mut i = 0;
    while i < n {
        if is_zero(&xs[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// develop `batch_opening_claim`, the first loop over `denominators[3..3 + log_n]`.
fn fold_denominators(
    den: &mut [U256; MAX_INVERSIONS],
    squares: &[U256; CONST_PROOF_SIZE_LOG_N],
    u: &[U256; CONST_PROOF_SIZE_LOG_N],
    log_n: usize,
) {
    let one = U256::ONE;
    let mut i = 0;
    while i < log_n {
        den[3 + i] = add_mod(&mul_mod(&squares[i], &sub_mod(&one, &u[i])), &u[i]);
        i += 1;
    }
}

/// develop `batch_opening_claim`, the loop over the chunks of `denominators[3 + log_n..fold_end]`.
fn pair_denominators(
    den: &mut [U256; MAX_INVERSIONS],
    z: &U256,
    squares: &[U256; CONST_PROOF_SIZE_LOG_N],
    log_n: usize,
) {
    let mut i = 0;
    while i + 1 < log_n {
        den[3 + log_n + 2 * i] = sub_mod(z, &squares[i + 1]);
        den[3 + log_n + 2 * i + 1] = add_mod(z, &squares[i + 1]);
        i += 1;
    }
}

/// develop `batch_opening_claim`, from the denominators to the zero check of the inverses.
// differs: split out of `batch_opening_claim`; `None` is develop's `ShpleminiFailed` here.
fn inverted_denominators(
    zk: bool,
    tp: &Transcript,
    squares: &[U256; CONST_PROOF_SIZE_LOG_N],
    log_n: usize,
) -> Option<[U256; MAX_INVERSIONS]> {
    let one = U256::ONE;
    let fold_end = 3 * log_n + 1;
    let mut denominators = [U256::ZERO; MAX_INVERSIONS];
    denominators[0] = sub_mod(&tp.shplonk_z, &squares[0]);
    denominators[1] = add_mod(&tp.shplonk_z, &squares[0]);
    denominators[2] = tp.gemini_r;
    fold_denominators(&mut denominators, squares, &tp.sumcheck_u_challenges, log_n);
    pair_denominators(&mut denominators, &tp.shplonk_z, squares, log_n);
    let batch_size = if zk {
        let generator = decode(&SUBGROUP_GENERATOR);
        denominators[fold_end] = sub_mod(&tp.shplonk_z, &mul_mod(&generator, &tp.gemini_r));
        denominators[fold_end + 1] = sub_mod(&tp.shplonk_z, &one);
        fold_end + 2
    } else {
        fold_end
    };
    let mut inverted = [U256::ZERO; MAX_INVERSIONS];
    if !batch_inverse(&denominators, &mut inverted, batch_size) {
        return None;
    }
    if any_zero(&inverted, batch_size) {
        return None;
    }
    Some(inverted)
}

/// Entry `k` of develop's `zk.map(|zk| &zk.gemini_masking_eval).into_iter()
/// .chain(&proof.sumcheck_evaluations[..NUMBER_UNSHIFTED])`.
// differs: the chained iterator as an index function.
fn unshifted_evaluation(proof: &Proof, k: usize) -> U256 {
    match &proof.zk {
        Some(zk) => {
            if k == 0 {
                zk.gemini_masking_eval
            } else {
                proof.sumcheck_evaluations[k - 1]
            }
        }
        None => proof.sumcheck_evaluations[k],
    }
}

/// develop `batch_opening_claim`, the loop over the unshifted scalars: returns the batched
/// evaluation and the batching challenge after it.
fn unshifted_terms(
    scalars: &mut [U256; MAX_MSM_SIZE],
    proof: &Proof,
    rho: &U256,
    unshifted_scalar_neg: &U256,
    unshifted: usize,
) -> (U256, U256) {
    let mut batching_challenge = U256::ONE;
    let mut batched_evaluation = U256::ZERO;
    let mut k = 0;
    while k < unshifted {
        scalars[1 + k] = mul_mod(unshifted_scalar_neg, &batching_challenge);
        batched_evaluation = add_mod(
            &batched_evaluation,
            &mul_mod(&unshifted_evaluation(proof, k), &batching_challenge),
        );
        batching_challenge = mul_mod(&batching_challenge, rho);
        k += 1;
    }
    (batched_evaluation, batching_challenge)
}

// differs: the loops of `batch_opening_claim` are functions of their own, to keep its translation
// small, so the running values go in and out as a pair.
/// develop `batch_opening_claim`, the loop over the shifted scalars: returns the batched
/// evaluation.
fn shifted_terms(
    scalars: &mut [U256; MAX_MSM_SIZE],
    proof: &Proof,
    rho: &U256,
    shifted_scalar_neg: &U256,
    start: usize,
    batched: (U256, U256),
) -> U256 {
    let (mut batched_evaluation, mut batching_challenge) = batched;
    let mut k = 0;
    while k < NUMBER_TO_BE_SHIFTED {
        scalars[start + k] = add_mod(
            &scalars[start + k],
            &mul_mod(shifted_scalar_neg, &batching_challenge),
        );
        batched_evaluation = add_mod(
            &batched_evaluation,
            &mul_mod(
                &proof.sumcheck_evaluations[NUMBER_UNSHIFTED + k],
                &batching_challenge,
            ),
        );
        batching_challenge = mul_mod(&batching_challenge, rho);
        k += 1;
    }
    batched_evaluation
}

/// develop `batch_opening_claim`, the `clone_from_slice` of the key's commitments.
fn key_commitments(commitments: &mut [Point; MAX_MSM_SIZE], vk: &VerificationKey, start: usize) {
    let mut i = 0;
    while i < NUMBER_OF_PRECOMPUTED_ENTITIES {
        commitments[start + i] = vk.commitments[i];
        i += 1;
    }
}

/// develop `batch_opening_claim`, the commitments of the unshifted entities.
fn entity_commitments(
    commitments: &mut [Point; MAX_MSM_SIZE],
    proof: &Proof,
    vk: &VerificationKey,
    masking: usize,
) {
    if let Some(zk) = &proof.zk {
        commitments[1] = zk.gemini_masking_poly;
    }
    key_commitments(commitments, vk, 1 + masking);
    // differs: develop zips the eight witness commitments with the slots from `w`.
    let w = 1 + masking + WL;
    commitments[w] = proof.w1;
    commitments[w + 1] = proof.w2;
    commitments[w + 2] = proof.w3;
    commitments[w + 3] = proof.w4;
    commitments[w + 4] = proof.z_perm;
    commitments[w + 5] = proof.lookup_inverses;
    commitments[w + 6] = proof.lookup_read_counts;
    commitments[w + 7] = proof.lookup_read_tags;
}

/// develop `batch_opening_claim`, the loop over the fold rounds: returns the constant term and
/// the batching challenge after it.
#[allow(clippy::too_many_arguments)]
fn fold_terms(
    claim: &mut BatchOpeningClaim,
    proof: &Proof,
    tp: &Transcript,
    inverted: &[U256; MAX_INVERSIONS],
    fold_pos_evaluations: &[U256; CONST_PROOF_SIZE_LOG_N],
    constant_term: U256,
    log_n: usize,
    unshifted: usize,
) -> (U256, U256) {
    let nu = &tp.shplonk_nu;
    let mut constant_term_accumulator = constant_term;
    let mut batching_challenge = mul_mod(nu, nu);
    let mut i = 0;
    while i + 1 < log_n {
        let pos_inverted_denominator = &inverted[3 + log_n + 2 * i];
        let neg_inverted_denominator = &inverted[3 + log_n + 2 * i + 1];
        let scaling_factor_pos = mul_mod(&batching_challenge, pos_inverted_denominator);
        let scaling_factor_neg =
            mul_mod(&mul_mod(&batching_challenge, nu), neg_inverted_denominator);
        claim.scalars[unshifted + 1 + i] =
            add_mod(&neg(&scaling_factor_neg), &neg(&scaling_factor_pos));
        let accum_contribution = mul_mod(&scaling_factor_neg, &proof.gemini_a_evaluations[i + 1]);
        let accum_contribution = add_mod(
            &accum_contribution,
            &mul_mod(&scaling_factor_pos, &fold_pos_evaluations[i + 1]),
        );
        constant_term_accumulator = add_mod(&constant_term_accumulator, &accum_contribution);
        batching_challenge = mul_mod(&mul_mod(&batching_challenge, nu), nu);
        claim.commitments[unshifted + 1 + i] = proof.gemini_fold_comms[i];
        i += 1;
    }
    (constant_term_accumulator, batching_challenge)
}

/// develop's closure over one Libra opening claim: returns `-scaling_factor`, and updates the
/// batching challenge and the constant term.
fn libra_claim(
    denominator: &U256,
    evaluation: Option<&U256>,
    nu: &U256,
    state: (U256, U256),
) -> (U256, (U256, U256)) {
    let (batching_challenge, constant_term_accumulator) = state;
    let scaling_factor = mul_mod(denominator, &batching_challenge);
    let batching_challenge = mul_mod(&batching_challenge, nu);
    let constant_term_accumulator = match evaluation {
        Some(evaluation) => add_mod(
            &constant_term_accumulator,
            &mul_mod(&scaling_factor, evaluation),
        ),
        None => constant_term_accumulator,
    };
    (
        neg(&scaling_factor),
        (batching_challenge, constant_term_accumulator),
    )
}

/// develop `batch_opening_claim`, the Libra opening claims of a ZK proof: returns the constant
/// term.
// differs: develop maps a closure over an array of five claims; here five calls in order.
fn libra_terms(
    claim: &mut BatchOpeningClaim,
    zk: &crate::reference_transcript::ZkProof,
    tp: &Transcript,
    inverted: &[U256; MAX_INVERSIONS],
    state: (U256, U256),
    boundary: usize,
    fold_end: usize,
) -> U256 {
    let nu = &tp.shplonk_nu;
    let evals = &zk.libra_poly_evals;
    let (b0, state) = libra_claim(&inverted[0], Some(&evals[0]), nu, state);
    let (b1, state) = libra_claim(&inverted[fold_end], Some(&evals[1]), nu, state);
    let (b2, state) = libra_claim(&inverted[0], Some(&evals[2]), nu, state);
    let (b3, state) = libra_claim(&inverted[fold_end + 1], None, nu, state);
    let (b4, state) = libra_claim(&inverted[0], Some(&evals[3]), nu, state);
    let batching_scalars = [b0, b1, b2, b3, b4];
    claim.scalars[boundary] = batching_scalars[0];
    claim.scalars[boundary + 1] = add_mod(
        &add_mod(&batching_scalars[1], &batching_scalars[2]),
        &batching_scalars[SMALL_IPA_BOUNDARY_OPENING_IDX],
    );
    claim.scalars[boundary + 2] = batching_scalars[NUM_SMALL_IPA_OPENING_CLAIMS - 1];
    claim.commitments[boundary] = zk.libra_commitments[0];
    claim.commitments[boundary + 1] = zk.libra_commitments[1];
    claim.commitments[boundary + 2] = zk.libra_commitments[2];
    state.1
}

/// develop `batch_opening_claim`.
// differs: split into the functions above, at develop's statement boundaries. The claim's arrays
// are filled in place; develop fills locals and builds the claim from them at the end.
pub fn batch_opening_claim(
    proof: &Proof,
    vk: &VerificationKey,
    tp: &Transcript,
) -> Result<BatchOpeningClaim, VerifyError> {
    // differs: develop's `usize::try_from` and `(1..=25).contains` as one comparison.
    if vk.log_circuit_size == 0 || vk.log_circuit_size > CONST_PROOF_SIZE_LOG_N as u64 {
        return Err(VerifyError::ShpleminiFailed);
    }
    let log_n = vk.log_circuit_size as usize;
    let zk = proof.zk.is_some();
    let masking = if zk { NUM_MASKING_POLYNOMIALS } else { 0 };
    let unshifted = number_unshifted(zk);
    let squares = compute_squares(&tp.gemini_r, log_n);
    let mut claim = BatchOpeningClaim {
        commitments: [[0u8; 64]; MAX_MSM_SIZE],
        scalars: [U256::ZERO; MAX_MSM_SIZE],
        len: 0,
    };
    let fold_end = 3 * log_n + 1;
    let inverted = match inverted_denominators(zk, tp, &squares, log_n) {
        Some(inverted) => inverted,
        None => return Err(VerifyError::ShpleminiFailed),
    };

    let pos_inverted_denominator = &inverted[0];
    let neg_inverted_denominator = &inverted[1];
    let unshifted_scalar = add_mod(
        pos_inverted_denominator,
        &mul_mod(&tp.shplonk_nu, neg_inverted_denominator),
    );
    let shifted_scalar = mul_mod(
        &inverted[2],
        &sub_mod(
            pos_inverted_denominator,
            &mul_mod(&tp.shplonk_nu, neg_inverted_denominator),
        ),
    );
    claim.scalars[0] = U256::ONE;
    claim.commitments[0] = proof.shplonk_q;

    let unshifted_scalar_neg = neg(&unshifted_scalar);
    let shifted_scalar_neg = neg(&shifted_scalar);
    let batched = unshifted_terms(
        &mut claim.scalars,
        proof,
        &tp.rho,
        &unshifted_scalar_neg,
        unshifted,
    );
    let batched_evaluation = shifted_terms(
        &mut claim.scalars,
        proof,
        &tp.rho,
        &shifted_scalar_neg,
        1 + masking + WL,
        batched,
    );
    entity_commitments(&mut claim.commitments, proof, vk, masking);

    let fold_pos_evaluations = compute_fold_pos_evaluations(
        &tp.sumcheck_u_challenges,
        &batched_evaluation,
        &proof.gemini_a_evaluations,
        &squares,
        &inverted,
        log_n,
    );
    let constant_term = mul_mod(&fold_pos_evaluations[0], pos_inverted_denominator);
    let constant_term = add_mod(
        &constant_term,
        &mul_mod(
            &mul_mod(&proof.gemini_a_evaluations[0], &tp.shplonk_nu),
            neg_inverted_denominator,
        ),
    );
    let (mut constant_term_accumulator, batching_challenge) = fold_terms(
        &mut claim,
        proof,
        tp,
        &inverted,
        &fold_pos_evaluations,
        constant_term,
        log_n,
        unshifted,
    );

    let mut boundary = unshifted + log_n;
    if let Some(zk) = &proof.zk {
        constant_term_accumulator = libra_terms(
            &mut claim,
            zk,
            tp,
            &inverted,
            (batching_challenge, constant_term_accumulator),
            boundary,
            fold_end,
        );
        boundary += LIBRA_COMMITMENTS;
    }

    claim.commitments[boundary] = generator();
    claim.scalars[boundary] = constant_term_accumulator;

    if let Some(zk) = &proof.zk {
        evals_consistency(
            &zk.libra_poly_evals,
            &tp.gemini_r,
            &tp.sumcheck_u_challenges,
            &zk.libra_evaluation,
            log_n,
        )?;
    }

    claim.commitments[boundary + 1] = proof.kzg_quotient;
    claim.scalars[boundary + 1] = tp.shplonk_z;
    claim.len = msm_size(zk, log_n);
    Ok(claim)
}

/// develop `g1_msm` (`ec.rs`) of `coms[..len]` and `scalars[..len]`: the terms with a non-zero
/// scalar go to the host; with none, the point at infinity.
// differs: develop returns an error when the lengths differ; one length `len` serves both.
pub fn g1_msm(
    host: &mut HostLog,
    coms: &[Point; MAX_MSM_SIZE],
    scalars: &[U256; MAX_MSM_SIZE],
    len: usize,
) -> Point {
    let mut vp: Vec<Point> = Vec::new();
    let mut vs: Vec<U256> = Vec::new();
    let mut i = 0;
    while i < len {
        if !is_zero(&scalars[i]) {
            vp.push(coms[i]);
            vs.push(scalars[i]);
        }
        i += 1;
    }
    if vp.is_empty() {
        return [0u8; 64];
    }
    host.msm_u256(&vp, &vs)
}

/// SDK 30.0.0 `-&Bn254G1Affine`: `(x, p - y)`, or the point itself when `y` is zero.
// differs: the SDK panics when `y > p`; `try_from_xy` rejects such a point when the proof is
// parsed.
pub fn negate(point: &Point) -> Point {
    let mut y_bytes = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        y_bytes[i] = point[32 + i];
        i += 1;
    }
    let y = crate::reference_transcript::be_number(&y_bytes);
    if is_zero(&y) {
        return *point;
    }
    let neg_y = crate::reference_transcript::encode(&P.wrapping_sub(&y));
    let mut out = *point;
    let mut j = 0;
    while j < 32 {
        out[32 + j] = neg_y[j];
        j += 1;
    }
    out
}

/// develop `verify_shplemini`: `(P0, P1)`, the batch opening MSM and the negated KZG quotient.
// differs: the MSM goes to `host`.
pub fn verify_shplemini(
    host: &mut HostLog,
    proof: &Proof,
    vk: &VerificationKey,
    tp: &Transcript,
) -> Result<(Point, Point), VerifyError> {
    let claim = batch_opening_claim(proof, vk, tp)?;
    let p0 = g1_msm(host, &claim.commitments, &claim.scalars, claim.len);
    let p1 = negate(&proof.kzg_quotient);
    Ok((p0, p1))
}
