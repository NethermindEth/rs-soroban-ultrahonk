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

#![allow(dead_code, reason = "the next step calls these functions")]

use crate::host_log::HostLog;
use crate::reference::{add_mod, mul_mod, sub_mod};
use crate::reference_sumcheck::{inverse, is_zero};
use crate::reference_transcript::{decode, Point, Proof, Transcript};
use crypto_bigint::U256;

const CONST_PROOF_SIZE_LOG_N: usize = 25;

const NUMBER_UNSHIFTED: usize = 36;

const NUM_MASKING_POLYNOMIALS: usize = 1;

const NUMBER_UNSHIFTED_ZK: usize = NUMBER_UNSHIFTED + NUM_MASKING_POLYNOMIALS;

pub const NUMBER_TO_BE_SHIFTED: usize = 5;

pub const NUMBER_OF_PRECOMPUTED_ENTITIES: usize = 28;

const LIBRA_COMMITMENTS: usize = 3;

/// Openings of the Libra polynomials that the ZK opening check batches.
// bb v6.1.0: honk_zk_contract.hpp, NUM_SMALL_IPA_OPENING_CLAIMS
pub const NUM_SMALL_IPA_OPENING_CLAIMS: usize = 5;

// bb v6.1.0: honk_zk_contract.hpp, SMALL_IPA_BOUNDARY_OPENING_IDX
pub const SMALL_IPA_BOUNDARY_OPENING_IDX: usize = 3;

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

pub struct BatchOpeningClaim {
    commitments: [Point; MAX_MSM_SIZE],
    scalars: [U256; MAX_MSM_SIZE],
    len: usize,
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

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, verifyShplemini, up to the batchMul call
pub fn batch_opening_claim(
    proof: &Proof,
    vk: &VerificationKey,
    tp: &Transcript,
) -> Result<BatchOpeningClaim, VerifyError> {
    let log_n = usize::try_from(vk.log_circuit_size).map_err(|_| VerifyError::ShpleminiFailed)?;
    if !(1..=CONST_PROOF_SIZE_LOG_N).contains(&log_n) {
        return Err(VerifyError::ShpleminiFailed);
    }
    let zk = proof.zk.as_ref();
    let (flavour, masking) = match zk {
        None => (Flavour::NonZk, 0),
        Some(_) => (Flavour::Zk, NUM_MASKING_POLYNOMIALS),
    };
    let one = U256::one();

    let squares = compute_squares(&tp.gemini_r, log_n);

    let mut scalars = U256::zero_array::<MAX_MSM_SIZE>();
    let mut commitments: [Point; MAX_MSM_SIZE] = array::repeat(Point::infinity());

    let fold_end = 3 * log_n + 1;
    let mut denominators = U256::zero_array::<MAX_INVERSIONS>();
    denominators[0] = &tp.shplonk_z - &squares[0];
    denominators[1] = &tp.shplonk_z + &squares[0];
    denominators[2] = tp.gemini_r.clone();
    for ((denominator, challenge_power), u) in denominators[3..3 + log_n]
        .iter_mut()
        .zip(&squares)
        .zip(&tp.sumcheck_u_challenges)
    {
        *denominator = challenge_power * &(&one - u) + u;
    }
    for ([pos, neg], square) in denominators[3 + log_n..fold_end]
        .as_chunks_mut::<2>()
        .0
        .iter_mut()
        .zip(&squares[1..])
    {
        *pos = &tp.shplonk_z - square;
        *neg = &tp.shplonk_z + square;
    }
    let batch_size = match zk {
        None => fold_end,
        Some(_) => {
            let generator = U256::from_array(&SUBGROUP_GENERATOR);
            denominators[fold_end] = &tp.shplonk_z - &(&generator * &tp.gemini_r);
            denominators[fold_end + 1] = &tp.shplonk_z - &one;
            fold_end + 2
        }
    };
    let mut inverted = U256::zero_array::<MAX_INVERSIONS>();
    batch_inverse(&denominators[..batch_size], &mut inverted[..batch_size])
        .map_err(|_| VerifyError::ShpleminiFailed)?;
    if inverted[..batch_size].iter().any(U256::is_zero) {
        return Err(VerifyError::ShpleminiFailed);
    }

    let pos_inverted_denominator = &inverted[0];
    let neg_inverted_denominator = &inverted[1];
    let unshifted_scalar = pos_inverted_denominator + &(&tp.shplonk_nu * neg_inverted_denominator);
    let shifted_scalar =
        &inverted[2] * &(pos_inverted_denominator - &(&tp.shplonk_nu * neg_inverted_denominator));

    scalars[0] = one.clone();
    commitments[0] = proof.shplonk_q.clone();

    let mut batching_challenge = one;
    let mut batched_evaluation = U256::zero();
    let unshifted_scalar_neg = -&unshifted_scalar;
    let shifted_scalar_neg = -&shifted_scalar;
    let evaluations = zk
        .map(|zk| &zk.gemini_masking_eval)
        .into_iter()
        .chain(&proof.sumcheck_evaluations[..NUMBER_UNSHIFTED]);
    for (scalar, evaluation) in scalars[1..=flavour.number_unshifted()]
        .iter_mut()
        .zip(evaluations)
    {
        *scalar = &unshifted_scalar_neg * &batching_challenge;
        batched_evaluation = batched_evaluation + &(evaluation * &batching_challenge);
        batching_challenge = batching_challenge * &tp.rho;
    }
    let shifted_commitments_start = 1 + masking + Wire::Wl.index();
    for (scalar, evaluation) in scalars
        [shifted_commitments_start..shifted_commitments_start + NUMBER_TO_BE_SHIFTED]
        .iter_mut()
        .zip(&proof.sumcheck_evaluations[NUMBER_UNSHIFTED..])
    {
        *scalar = &*scalar + &(&shifted_scalar_neg * &batching_challenge);
        batched_evaluation = batched_evaluation + &(evaluation * &batching_challenge);
        batching_challenge = batching_challenge * &tp.rho;
    }

    if let Some(zk) = zk {
        commitments[1] = zk.gemini_masking_poly.clone();
    }
    commitments[1 + masking..=masking + NUMBER_OF_PRECOMPUTED_ENTITIES]
        .clone_from_slice(&vk.commitments);
    for (commitment, point) in commitments[1 + masking + Wire::Wl.index()..]
        .iter_mut()
        .zip([
            &proof.w1,
            &proof.w2,
            &proof.w3,
            &proof.w4,
            &proof.z_perm,
            &proof.lookup_inverses,
            &proof.lookup_read_counts,
            &proof.lookup_read_tags,
        ])
    {
        *commitment = point.clone();
    }

    let fold_pos_evaluations = compute_fold_pos_evaluations(
        env,
        &tp.sumcheck_u_challenges,
        batched_evaluation,
        &proof.gemini_a_evaluations,
        &squares,
        &inverted[3..3 + log_n],
        log_n,
    );

    let mut constant_term_accumulator = &fold_pos_evaluations[0] * pos_inverted_denominator;
    constant_term_accumulator = constant_term_accumulator
        + &(&proof.gemini_a_evaluations[0] * &tp.shplonk_nu * neg_inverted_denominator);

    batching_challenge = &tp.shplonk_nu * &tp.shplonk_nu;

    for (i, ([pos_inverted_denominator, neg_inverted_denominator], fold_comm)) in inverted
        [3 + log_n..fold_end]
        .as_chunks::<2>()
        .0
        .iter()
        .zip(&proof.gemini_fold_comms[..log_n - 1])
        .enumerate()
    {
        let scaling_factor_pos = &batching_challenge * pos_inverted_denominator;
        let scaling_factor_neg = &batching_challenge * &tp.shplonk_nu * neg_inverted_denominator;
        scalars[flavour.number_unshifted() + 1 + i] =
            -&scaling_factor_neg + &(-&scaling_factor_pos);

        let accum_contribution = &scaling_factor_neg * &proof.gemini_a_evaluations[i + 1];
        let accum_contribution =
            accum_contribution + &(&scaling_factor_pos * &fold_pos_evaluations[i + 1]);
        constant_term_accumulator = constant_term_accumulator + &accum_contribution;
        batching_challenge = batching_challenge * &tp.shplonk_nu * &tp.shplonk_nu;

        commitments[flavour.number_unshifted() + 1 + i] = fold_comm.clone();
    }

    let mut boundary = flavour.number_unshifted() + log_n;
    if let Some(zk) = zk {
        let claims: [(&U256, Option<&U256>); NUM_SMALL_IPA_OPENING_CLAIMS] = [
            (&inverted[0], Some(&zk.libra_poly_evals[0])),
            (&inverted[fold_end], Some(&zk.libra_poly_evals[1])),
            (&inverted[0], Some(&zk.libra_poly_evals[2])),
            (&inverted[fold_end + 1], None),
            (&inverted[0], Some(&zk.libra_poly_evals[3])),
        ];
        let batching_scalars = claims.map(|(denominator, evaluation)| {
            let scaling_factor = denominator * &batching_challenge;
            batching_challenge = &batching_challenge * &tp.shplonk_nu;
            if let Some(evaluation) = evaluation {
                constant_term_accumulator =
                    &constant_term_accumulator + &(&scaling_factor * evaluation);
            }
            -&scaling_factor
        });

        scalars[boundary] = batching_scalars[0].clone();
        scalars[boundary + 1] = &batching_scalars[1]
            + &batching_scalars[2]
            + &batching_scalars[SMALL_IPA_BOUNDARY_OPENING_IDX];
        scalars[boundary + 2] = batching_scalars[NUM_SMALL_IPA_OPENING_CLAIMS - 1].clone();

        commitments[boundary..boundary + LIBRA_COMMITMENTS].clone_from_slice(&zk.libra_commitments);
        boundary += LIBRA_COMMITMENTS;
    }

    commitments[boundary] = Point::generator();
    scalars[boundary] = constant_term_accumulator;

    if let Some(zk) = zk {
        check_evals_consistency(
            env,
            &zk.libra_poly_evals,
            &tp.gemini_r,
            &tp.sumcheck_u_challenges,
            &zk.libra_evaluation,
            log_n,
        )?;
    }

    commitments[boundary + 1] = proof.kzg_quotient.clone();
    scalars[boundary + 1] = tp.shplonk_z.clone();

    Ok(BatchOpeningClaim {
        commitments,
        scalars,
        len: flavour.msm_size(log_n),
    })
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

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, verifyShplemini,
// the batchMul call and negateInplace
pub fn verify_shplemini(
    proof: &Proof,
    vk: &VerificationKey,
    tp: &Transcript,
) -> Result<(Point, Point), VerifyError> {
    let claim = batch_opening_claim(proof, vk, tp)?;
    let p0 = Point(
        g1_msm(
            env,
            &claim.commitments[..claim.len],
            &claim.scalars[..claim.len],
        )
        .map_err(|_| VerifyError::ShpleminiFailed)?,
    );
    let p1 = Point(-&proof.kzg_quotient.0);
    Ok((p0, p1))
}
