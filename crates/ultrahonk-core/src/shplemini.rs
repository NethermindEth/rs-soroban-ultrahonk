//! The Shplemini batch opening: the MSM terms of a proof's opening claim, and `P0`, their sum,
//! for the final pairing check.
//!
//! The scalars are [`Plain`]: a `Plain` times an [`Fr`] is a `Plain`, so no term needs a
//! conversion. The caller's [`Host`] gives the inverse hint of the batch inversion, which this
//! module checks, and the MSM. `P1`, the negated KZG quotient, is the caller's: negation is
//! byte arithmetic on the point encoding.
//!
//! bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, verifyShplemini.

use core::array::repeat;

use crate::consistency::{check_evals_consistency, GENERATOR};
use crate::field::{Element, Fr, Plain, MAX_DOT_TERMS};
use crate::host::Host;
use crate::proof::{Proof, ZkProof};
use crate::types::{
    msm_size, number_unshifted, Transcript, Wire, CONST_PROOF_SIZE_LOG_N, LIBRA_COMMITMENTS,
    NUMBER_OF_PRECOMPUTED_ENTITIES, NUMBER_TO_BE_SHIFTED, NUMBER_UNSHIFTED, NUMBER_UNSHIFTED_ZK,
    NUM_MASKING_POLYNOMIALS,
};
use crate::CheckError;

/// Terms of the largest batch opening MSM: a ZK proof of the largest circuit.
pub const MAX_MSM_SIZE: usize = msm_size(true, CONST_PROOF_SIZE_LOG_N);
/// Denominators of the largest batch inversion.
const MAX_INVERSIONS: usize = 3 * CONST_PROOF_SIZE_LOG_N + 3;
/// Evaluations batched by `rho`: the masking evaluation of a ZK proof and every entity's.
const MAX_BATCHED: usize = NUMBER_UNSHIFTED_ZK + NUMBER_TO_BE_SHIFTED;
/// Evaluations per step of [`batch_evaluations`].
const RHO_GROUP: usize = 6;
/// Steps of [`batch_evaluations`].
const RHO_GROUPS: usize = MAX_BATCHED / RHO_GROUP;
const _: () = assert!(
    RHO_GROUPS * RHO_GROUP == MAX_BATCHED && RHO_GROUP <= MAX_DOT_TERMS,
    "RHO_GROUP must divide the rho batch and fit Fr::dot_slices"
);
const _: () = assert!(
    NUMBER_UNSHIFTED == 6 * RHO_GROUP && NUM_MASKING_POLYNOMIALS == 1,
    "rho_unshifted computes another power"
);

/// The terms of the batch opening MSM. The first `len` entries are the terms; the others are
/// unused.
pub struct BatchOpeningClaim<P> {
    pub commitments: [P; MAX_MSM_SIZE],
    pub scalars: [Plain; MAX_MSM_SIZE],
    pub len: usize,
}

/// `out[i] = p.clone()`.
fn put<P: Clone>(out: &mut [P; MAX_MSM_SIZE], i: usize, p: &P) {
    // Slot first, so no point is live across the bounds check; Aeneas needs that.
    let slot = &mut out[i];
    *slot = p.clone();
}

/// `log_circuit_size` as a round count, or [`CheckError::ShpleminiFailed`] outside
/// `1..=CONST_PROOF_SIZE_LOG_N`.
fn rounds(log_circuit_size: u64) -> Result<usize, CheckError> {
    if log_circuit_size == 0 || log_circuit_size > CONST_PROOF_SIZE_LOG_N as u64 {
        Err(CheckError::ShpleminiFailed)
    } else {
        Ok(log_circuit_size as usize)
    }
}

/// `squares[i] = r^(2^i)` for `i < log_n`; the other entries are zero, entry 0 excepted.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, computeSquares
pub fn compute_squares(r: &Fr, log_n: usize) -> [Fr; CONST_PROOF_SIZE_LOG_N] {
    let mut squares = Fr::zero_array();
    squares[0] = r.clone();
    let mut i = 1;
    while i < log_n {
        squares[i] = squares[i - 1].square();
        i += 1;
    }
    squares
}

/// Writes `r^(2^i) * (1 - u_i)` to `fold_products[i]`, and this plus `u_i` to `den[3 + i]`, for
/// `i < log_n`.
fn fold_denominators(
    den: &mut [Fr; MAX_INVERSIONS],
    fold_products: &mut [Fr; CONST_PROOF_SIZE_LOG_N],
    squares: &[Fr; CONST_PROOF_SIZE_LOG_N],
    u: &[Fr; CONST_PROOF_SIZE_LOG_N],
    log_n: usize,
) {
    let one = Fr::ONE;
    let mut i = 0;
    while i < log_n {
        let product = &squares[i] * &one.sub_lazy(&u[i]);
        den[3 + i] = &product + &u[i];
        fold_products[i] = product;
        i += 1;
    }
}

/// Writes `z - r^(2^(i+1))` and `z + r^(2^(i+1))` to `den[3 + log_n + 2i]` and the next entry,
/// for `i < log_n - 1`.
fn pair_denominators(
    den: &mut [Fr; MAX_INVERSIONS],
    z: &Fr,
    squares: &[Fr; CONST_PROOF_SIZE_LOG_N],
    log_n: usize,
) {
    let mut i = 0;
    while i + 1 < log_n {
        den[3 + log_n + 2 * i] = z - &squares[i + 1];
        den[3 + log_n + 2 * i + 1] = z + &squares[i + 1];
        i += 1;
    }
}

/// `out[i] = vals[0] * ... * vals[i]` for `i < n`. `n` must be at least 1.
fn prefix_products(vals: &[Fr; MAX_INVERSIONS], out: &mut [Fr; MAX_INVERSIONS], n: usize) {
    out[0] = vals[0].clone();
    let mut i = 1;
    while i < n {
        out[i] = &out[i - 1] * &vals[i];
        i += 1;
    }
}

/// Turns the prefix products in `out` into the inverses of `vals[..n]`, given `inv`, the
/// inverse of `out[n - 1]`.
fn sweep(vals: &[Fr; MAX_INVERSIONS], out: &mut [Fr; MAX_INVERSIONS], n: usize, inv: Fr) {
    let mut inv_acc = inv;
    let mut i = n;
    while i > 1 {
        i -= 1;
        out[i] = &inv_acc * &out[i - 1];
        inv_acc = inv_acc * &vals[i];
    }
    out[0] = inv_acc;
}

/// Montgomery batch inversion of `vals[..n]` into `out[..n]`, with one host inverse, which it
/// checks. `n` must be at least 1.
///
/// # Errors
///
/// [`CheckError::ShpleminiFailed`] when a value is zero or the host inverse is wrong.
fn batch_inverse<H: Host>(
    host: &mut H,
    vals: &[Fr; MAX_INVERSIONS],
    out: &mut [Fr; MAX_INVERSIONS],
    n: usize,
) -> Result<(), CheckError> {
    prefix_products(vals, out, n);
    let product = out[n - 1].clone();
    if product.is_zero() {
        return Err(CheckError::ShpleminiFailed);
    }
    match product.checked_inverse(host.fr_inverse(&product)) {
        Some(inv) => {
            sweep(vals, out, n, inv);
            Ok(())
        }
        None => Err(CheckError::ShpleminiFailed),
    }
}

/// The inverses of the opening denominators in bb's order: `z - r`, `z + r`, `r`, the fold
/// denominators, the pairs `z ∓ r^(2^(i+1))`, and for a ZK proof `z - g * r` and `z - 1`.
/// Writes `r^(2^i) * (1 - u_i)` to `fold_products[i]` for `i < log_n`.
///
/// # Errors
///
/// [`CheckError::ShpleminiFailed`] when a denominator is zero or the host inverse is wrong.
fn inverted_denominators<H: Host>(
    host: &mut H,
    zk: bool,
    tp: &Transcript,
    squares: &[Fr; CONST_PROOF_SIZE_LOG_N],
    fold_products: &mut [Fr; CONST_PROOF_SIZE_LOG_N],
    log_n: usize,
) -> Result<[Fr; MAX_INVERSIONS], CheckError> {
    let one = Fr::ONE;
    let generator = GENERATOR;
    let fold_end = 3 * log_n + 1;
    let mut den = Fr::zero_array::<MAX_INVERSIONS>();
    den[0] = &tp.shplonk_z - &squares[0];
    den[1] = &tp.shplonk_z + &squares[0];
    den[2] = tp.gemini_r.clone();
    fold_denominators(
        &mut den,
        fold_products,
        squares,
        &tp.sumcheck_u_challenges,
        log_n,
    );
    pair_denominators(&mut den, &tp.shplonk_z, squares, log_n);
    let batch_size = if zk {
        den[fold_end] = &tp.shplonk_z - &(&generator * &tp.gemini_r);
        den[fold_end + 1] = &tp.shplonk_z - &one;
        fold_end + 2
    } else {
        fold_end
    };
    let mut inverted = Fr::zero_array::<MAX_INVERSIONS>();
    batch_inverse(host, &den, &mut inverted, batch_size)?;
    Ok(inverted)
}

/// The evaluations in batching order: the masking evaluation of a ZK proof, then the 41 entity
/// evaluations. The last entry is zero for a proof without a masking evaluation.
fn batched_evaluations<P>(proof: &Proof<P>, masking: usize) -> [Fr; MAX_BATCHED] {
    let mut evaluations = Fr::zero_array::<MAX_BATCHED>();
    if let Some(zk) = &proof.zk {
        evaluations[0] = zk.gemini_masking_eval.clone();
    }
    let mut i = 0;
    while i < proof.sumcheck_evaluations.len() {
        evaluations[masking + i] = proof.sumcheck_evaluations[i].clone();
        i += 1;
    }
    evaluations
}

/// `rho^k` for `k <= RHO_GROUP`.
fn rho_powers(rho: &Fr) -> [Fr; RHO_GROUP + 1] {
    let two = rho.square();
    let three = &two * rho;
    let four = two.square();
    let five = &two * &three;
    let six = three.square();
    [Fr::ONE, rho.clone(), two, three, four, five, six]
}

/// `Σ rho^k * evaluations[k]`, [`RHO_GROUP`] terms per step, from the last step to the first.
/// `powers[k]` must be `rho^k`.
fn batch_evaluations(evaluations: &[Fr; MAX_BATCHED], powers: &[Fr; RHO_GROUP + 1]) -> Fr {
    let mut acc = Fr::ZERO;
    let mut group = RHO_GROUPS;
    while group > 0 {
        group -= 1;
        let start = group * RHO_GROUP;
        let step = Fr::dot_slices(&evaluations[start..start + RHO_GROUP], &powers[..RHO_GROUP]);
        acc = acc * &powers[RHO_GROUP] + &step;
    }
    acc
}

/// `rho^number_unshifted(zk)`: `rho^36`, times `rho` for a ZK proof. `powers[RHO_GROUP]` must
/// be `rho^RHO_GROUP`.
fn rho_unshifted(rho: &Fr, powers: &[Fr; RHO_GROUP + 1], zk: bool) -> Fr {
    let six = &powers[RHO_GROUP];
    let power = (&six.square() * six).square();
    if zk {
        power * rho
    } else {
        power
    }
}

/// Writes `first * rho^i` to `scalars[1 + i]` for `i < unshifted`.
fn unshifted_scalars(
    scalars: &mut [Plain; MAX_MSM_SIZE],
    first: Plain,
    rho: &Fr,
    unshifted: usize,
) {
    let mut scalar = first;
    let mut i = 0;
    while i < unshifted {
        scalars[1 + i] = scalar.clone();
        scalar = scalar * rho;
        i += 1;
    }
}

/// Adds `first * rho^i` to `scalars[start + i]` for each shifted entity `i`.
fn shifted_scalars(scalars: &mut [Plain; MAX_MSM_SIZE], first: Plain, rho: &Fr, start: usize) {
    let mut scalar = first;
    let mut i = 0;
    while i < NUMBER_TO_BE_SHIFTED {
        scalars[start + i] = &scalars[start + i] + &scalar;
        scalar = scalar * rho;
        i += 1;
    }
}

/// Copies the key's commitments to `commitments[start..start + 28]`.
fn key_commitments<P: Clone>(
    commitments: &mut [P; MAX_MSM_SIZE],
    vk_commitments: &[P; NUMBER_OF_PRECOMPUTED_ENTITIES],
    start: usize,
) {
    let mut i = 0;
    while i < NUMBER_OF_PRECOMPUTED_ENTITIES {
        put(commitments, start + i, &vk_commitments[i]);
        i += 1;
    }
}

/// Writes the commitments of the unshifted entities: the masking commitment of a ZK proof,
/// the key's commitments, then the witness commitments in entity order.
fn entity_commitments<P: Clone>(
    commitments: &mut [P; MAX_MSM_SIZE],
    proof: &Proof<P>,
    vk_commitments: &[P; NUMBER_OF_PRECOMPUTED_ENTITIES],
    masking: usize,
) {
    if let Some(zk) = &proof.zk {
        put(commitments, 1, &zk.gemini_masking_poly);
    }
    key_commitments(commitments, vk_commitments, 1 + masking);
    let w = 1 + masking + Wire::Wl.index();
    put(commitments, w, &proof.w1);
    put(commitments, w + 1, &proof.w2);
    put(commitments, w + 2, &proof.w3);
    put(commitments, w + 3, &proof.w4);
    put(commitments, w + 4, &proof.z_perm);
    put(commitments, w + 5, &proof.lookup_inverses);
    put(commitments, w + 6, &proof.lookup_read_counts);
    put(commitments, w + 7, &proof.lookup_read_tags);
}

/// Writes scalars 0 to `unshifted` of the MSM and the commitments of the unshifted entities,
/// and returns the batched evaluation `Σ rho^k * evaluation_k`.
fn entity_terms<P: Clone>(
    claim: &mut BatchOpeningClaim<P>,
    proof: &Proof<P>,
    vk_commitments: &[P; NUMBER_OF_PRECOMPUTED_ENTITIES],
    tp: &Transcript,
    inverted: &[Fr; MAX_INVERSIONS],
) -> Fr {
    let zk = proof.zk.is_some();
    let masking = if zk { NUM_MASKING_POLYNOMIALS } else { 0 };
    let unshifted = number_unshifted(zk);
    let pos_inverted_denominator = &inverted[0];
    let neg_inverted_denominator = &inverted[1];
    let unshifted_scalar = pos_inverted_denominator + &(&tp.shplonk_nu * neg_inverted_denominator);
    let shifted_scalar =
        &inverted[2] * &(pos_inverted_denominator - &(&tp.shplonk_nu * neg_inverted_denominator));

    claim.scalars[0] = Plain::ONE;
    put(&mut claim.commitments, 0, &proof.shplonk_q);

    let evaluations = batched_evaluations(proof, masking);
    let powers = rho_powers(&tp.rho);
    let batched_evaluation = batch_evaluations(&evaluations, &powers);

    let first_unshifted = (-&unshifted_scalar).to_plain();
    let first_shifted = (-&shifted_scalar * &rho_unshifted(&tp.rho, &powers, zk)).to_plain();
    unshifted_scalars(&mut claim.scalars, first_unshifted, &tp.rho, unshifted);
    shifted_scalars(
        &mut claim.scalars,
        first_shifted,
        &tp.rho,
        1 + masking + Wire::Wl.index(),
    );
    entity_commitments(&mut claim.commitments, proof, vk_commitments, masking);
    batched_evaluation
}

/// The fold-position evaluations: from round `log_n - 1` down to 0,
/// `acc = (2 * r^(2^i) * acc + a_i * (u_i - fold_products[i])) * inverted[3 + i]`, where
/// `fold_products[i]` must be `r^(2^i) * (1 - u_i)`.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, computeFoldPosEvaluations
fn compute_fold_pos_evaluations(
    sumcheck_u_challenges: &[Fr; CONST_PROOF_SIZE_LOG_N],
    batched_evaluation: Fr,
    gemini_evaluations: &[Fr; CONST_PROOF_SIZE_LOG_N],
    squares: &[Fr; CONST_PROOF_SIZE_LOG_N],
    fold_products: &[Fr; CONST_PROOF_SIZE_LOG_N],
    inverted: &[Fr; MAX_INVERSIONS],
    log_n: usize,
) -> [Fr; CONST_PROOF_SIZE_LOG_N] {
    let mut acc = batched_evaluation;
    let mut fold_pos_evaluations = Fr::zero_array();
    let mut i = log_n;
    while i > 0 {
        i -= 1;
        let power = &squares[i];
        let round = Fr::mul_add(
            &acc,
            &power.add_lazy(power),
            &gemini_evaluations[i],
            &sumcheck_u_challenges[i].sub_lazy(&fold_products[i]),
        );
        acc = round * &inverted[3 + i];
        fold_pos_evaluations[i] = acc.clone();
    }
    fold_pos_evaluations
}

/// The terms of the fold rounds `1..log_n`: writes each fold commitment and its scalar, and
/// returns the constant term and the batching challenge after the last round.
#[allow(clippy::too_many_arguments)]
fn fold_terms<P: Clone>(
    claim: &mut BatchOpeningClaim<P>,
    proof: &Proof<P>,
    tp: &Transcript,
    inverted: &[Fr; MAX_INVERSIONS],
    fold_pos_evaluations: &[Fr; CONST_PROOF_SIZE_LOG_N],
    constant_term: Plain,
    log_n: usize,
    unshifted: usize,
) -> (Plain, Plain) {
    let nu_squared = tp.shplonk_nu.square();
    let mut acc = constant_term;
    let mut batching_challenge = nu_squared.to_plain();
    let mut i = 0;
    while i + 1 < log_n {
        let scaling_factor_pos = &batching_challenge * &inverted[3 + log_n + 2 * i];
        let scaling_factor_neg =
            &batching_challenge * &tp.shplonk_nu * &inverted[3 + log_n + 2 * i + 1];
        claim.scalars[unshifted + 1 + i] = -&scaling_factor_neg - &scaling_factor_pos;
        let accum_contribution = Plain::mul_add(
            &scaling_factor_neg,
            &proof.gemini_a_evaluations[i + 1],
            &scaling_factor_pos,
            &fold_pos_evaluations[i + 1],
        );
        acc = acc + &accum_contribution;
        batching_challenge = batching_challenge * &nu_squared;
        put(
            &mut claim.commitments,
            unshifted + 1 + i,
            &proof.gemini_fold_comms[i],
        );
        i += 1;
    }
    (acc, batching_challenge)
}

/// The terms of the five Libra opening claims of a ZK proof at `boundary` and the two after
/// it, and the three Libra commitments; returns the constant term with their evaluations.
#[allow(clippy::too_many_arguments)]
fn libra_terms<P: Clone>(
    claim: &mut BatchOpeningClaim<P>,
    zk: &ZkProof<P>,
    tp: &Transcript,
    inverted: &[Fr; MAX_INVERSIONS],
    constant_term: Plain,
    batching_challenge: Plain,
    boundary: usize,
    fold_end: usize,
) -> Plain {
    let nu = &tp.shplonk_nu;
    let evals = &zk.libra_poly_evals;
    let mut challenge = batching_challenge;
    let mut acc = constant_term;
    let s0 = &challenge * &inverted[0];
    challenge = &challenge * nu;
    acc = &acc + &(&s0 * &evals[0]);
    let s1 = &challenge * &inverted[fold_end];
    challenge = &challenge * nu;
    acc = &acc + &(&s1 * &evals[1]);
    let s2 = &challenge * &inverted[0];
    challenge = &challenge * nu;
    acc = &acc + &(&s2 * &evals[2]);
    let s3 = &challenge * &inverted[fold_end + 1];
    challenge = &challenge * nu;
    let s4 = &challenge * &inverted[0];
    acc = &acc + &(&s4 * &evals[3]);

    claim.scalars[boundary] = -&s0;
    claim.scalars[boundary + 1] = &(-&s1) + &(-&s2) + &(-&s3);
    claim.scalars[boundary + 2] = -&s4;
    put(&mut claim.commitments, boundary, &zk.libra_commitments[0]);
    put(
        &mut claim.commitments,
        boundary + 1,
        &zk.libra_commitments[1],
    );
    put(
        &mut claim.commitments,
        boundary + 2,
        &zk.libra_commitments[2],
    );
    acc
}

/// The ZK consistency check of `zk` against the transcript.
// Never inlined: inlined, it lands in the fold loop's Wasm frame, which wasmi charges per round.
#[inline(never)]
fn check_consistency<P>(zk: &ZkProof<P>, tp: &Transcript, log_n: usize) -> Result<(), CheckError> {
    check_evals_consistency(
        &zk.libra_poly_evals,
        &tp.gemini_r,
        &tp.sumcheck_u_challenges,
        &zk.libra_evaluation,
        log_n,
    )
}

/// The terms of the batch opening MSM, in bb's order. `generator` must be the generator
/// `(1, 2)` of G1.
///
/// # Errors
///
/// [`CheckError::ShpleminiFailed`] when `log_circuit_size` is outside
/// `1..=CONST_PROOF_SIZE_LOG_N`, a denominator is zero or the host inverse is wrong; for a ZK
/// proof, the errors of [`check_evals_consistency`].
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, verifyShplemini, up to the batchMul call
pub fn batch_opening_claim<H: Host>(
    host: &mut H,
    proof: &Proof<H::Point>,
    log_circuit_size: u64,
    vk_commitments: &[H::Point; NUMBER_OF_PRECOMPUTED_ENTITIES],
    tp: &Transcript,
    generator: &H::Point,
) -> Result<BatchOpeningClaim<H::Point>, CheckError> {
    let log_n = rounds(log_circuit_size)?;
    let zk = proof.zk.is_some();
    let unshifted = number_unshifted(zk);
    let squares = compute_squares(&tp.gemini_r, log_n);
    let mut fold_products = Fr::zero_array();
    let inverted = inverted_denominators(host, zk, tp, &squares, &mut fold_products, log_n)?;
    let mut claim = BatchOpeningClaim {
        commitments: repeat(generator.clone()),
        scalars: repeat(Plain::ZERO),
        len: msm_size(zk, log_n),
    };
    let batched_evaluation = entity_terms(&mut claim, proof, vk_commitments, tp, &inverted);
    let fold_pos_evaluations = compute_fold_pos_evaluations(
        &tp.sumcheck_u_challenges,
        batched_evaluation,
        &proof.gemini_a_evaluations,
        &squares,
        &fold_products,
        &inverted,
        log_n,
    );
    let constant_term = (&fold_pos_evaluations[0] * &inverted[0]
        + &(&proof.gemini_a_evaluations[0] * &tp.shplonk_nu * &inverted[1]))
        .to_plain();
    let (mut constant_term, batching_challenge) = fold_terms(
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
        constant_term = libra_terms(
            &mut claim,
            zk,
            tp,
            &inverted,
            constant_term,
            batching_challenge,
            boundary,
            3 * log_n + 1,
        );
        boundary += LIBRA_COMMITMENTS;
    }
    put(&mut claim.commitments, boundary, generator);
    claim.scalars[boundary] = constant_term;
    if let Some(zk) = &proof.zk {
        check_consistency(zk, tp, log_n)?;
    }
    put(&mut claim.commitments, boundary + 1, &proof.kzg_quotient);
    claim.scalars[boundary + 1] = tp.shplonk_z.to_plain();
    Ok(claim)
}

/// Copies the terms of `claim` with a non-zero scalar to the front of `points` and
/// `scalars`, in order, and returns their number.
fn nonzero_terms<P: Clone>(
    claim: &BatchOpeningClaim<P>,
    points: &mut [P; MAX_MSM_SIZE],
    scalars: &mut [Plain; MAX_MSM_SIZE],
) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < claim.len {
        if !claim.scalars[i].is_zero() {
            put(points, n, &claim.commitments[i]);
            scalars[n] = claim.scalars[i].clone();
            n += 1;
        }
        i += 1;
    }
    n
}

/// `P0` of the final pairing check: the batch opening MSM, as one [`Host::g1_msm`] call over
/// the terms with a non-zero scalar. The first term's scalar is one, so the call has at least
/// one term.
///
/// `generator` must be the generator `(1, 2)` of G1.
///
/// # Errors
///
/// The errors of [`batch_opening_claim`].
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, verifyShplemini, the batchMul call
pub fn verify_shplemini<H: Host>(
    host: &mut H,
    proof: &Proof<H::Point>,
    log_circuit_size: u64,
    vk_commitments: &[H::Point; NUMBER_OF_PRECOMPUTED_ENTITIES],
    tp: &Transcript,
    generator: &H::Point,
) -> Result<H::Point, CheckError> {
    let claim = batch_opening_claim(host, proof, log_circuit_size, vk_commitments, tp, generator)?;
    let mut points: [H::Point; MAX_MSM_SIZE] = repeat(generator.clone());
    let mut scalars: [Plain; MAX_MSM_SIZE] = repeat(Plain::ZERO);
    let n = nonzero_terms(&claim, &mut points, &mut scalars);
    Ok(host.g1_msm(&points[..n], &scalars[..n]))
}
