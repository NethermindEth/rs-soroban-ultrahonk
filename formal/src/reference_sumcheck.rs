//! Reference sumcheck: develop's (f5b60dd, 0.2.0-beta.1) `sumcheck.rs`, with every field
//! operation done by crypto-bigint on canonical values. [`inverse`] and [`is_zero`] are develop's
//! `Fr` methods of `field.rs`, which the other reference modules use too.
//!
//! develop's `for` loops over iterators are `while` loops over indices with the same order, for
//! the translation to Lean. Each other change is marked `// differs:`.

use crate::reference::{add_mod, mul_mod, same, sub_mod};
use crate::reference_error::VerifyError;
use crate::reference_relations::{
    self as relations, accumulate_relation_evaluations, Zr, NUMBER_OF_ENTITIES,
};
use crate::reference_shplemini::batch_inverse;
use crate::reference_transcript::{
    decode, Proof, Transcript, ZkProof, BATCHED_RELATION_PARTIAL_LENGTH, NUMBER_OF_ALPHAS,
    ZK_BATCHED_RELATION_PARTIAL_LENGTH,
};
use crate::reference_vk::VerificationKey;
use crypto_bigint::U256;

/// develop `CONST_PROOF_SIZE_LOG_N`: the rows and challenges a proof holds.
pub const CONST_PROOF_SIZE_LOG_N: usize = 25;

// bb v6.1.0: honk_contract.hpp, computeNextTargetSum
const BARY_BYTES: [[u8; 32]; BATCHED_RELATION_PARTIAL_LENGTH] = [
    [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xef, 0xff,
        0xec, 0x51,
    ],
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x02, 0xd0,
    ],
    [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xef, 0xff,
        0xff, 0x11,
    ],
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x90,
    ],
    [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xef, 0xff,
        0xff, 0x71,
    ],
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0xf0,
    ],
    [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xef, 0xff,
        0xfd, 0x31,
    ],
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x13, 0xb0,
    ],
];

// bb v6.1.0: honk_zk_contract.hpp, computeNextTargetSum
const ZK_BARY_BYTES: [[u8; 32]; ZK_BATCHED_RELATION_PARTIAL_LENGTH] = [
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x9d, 0x80,
    ],
    [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xef, 0xff,
        0xec, 0x51,
    ],
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x05, 0xa0,
    ],
    [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xef, 0xff,
        0xfd, 0x31,
    ],
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x02, 0x40,
    ],
    [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xef, 0xff,
        0xfd, 0x31,
    ],
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x05, 0xa0,
    ],
    [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xef, 0xff,
        0xec, 0x51,
    ],
    [
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x9d, 0x80,
    ],
];

/// `r - 2`, least significant word first.
pub const R_MINUS_2: [u64; 4] = [
    0x43e1_f593_efff_ffff,
    0x2833_e848_79b9_7091,
    0xb850_45b6_8181_585d,
    0x3064_4e72_e131_a029,
];

/// develop `Fr::inverse`: `x^(r - 2) mod r`, by square and multiply from the high bit of
/// `r - 2`. For `x` not zero modulo r this is the inverse of `x` (Fermat).
// differs: develop asks the host (`bn254_fr_inv`).
pub fn inverse(x: &U256) -> U256 {
    let mut acc = U256::from_u32(1);
    let mut i = 256;
    while i > 0 {
        i -= 1;
        acc = mul_mod(&acc, &acc);
        if (R_MINUS_2[i / 64] >> (i % 64)) & 1 == 1 {
            acc = mul_mod(&acc, x);
        }
    }
    acc
}

/// develop `Fr::is_zero`.
pub fn is_zero(x: &U256) -> bool {
    // A local, not `&U256::ZERO`: Aeneas cfd79c8 fails with Not_found on that promoted constant.
    let zero = U256::ZERO;
    same(x, &zero)
}

/// develop `partially_evaluate_pow`: `pow * (1 + u * (gate - 1))`. Each input must be below r.
// differs: `one` is a local; develop passes it in.
pub fn partially_evaluate_pow(gate: &U256, pow: &U256, u: &U256) -> U256 {
    let one = U256::from_u32(1);
    mul_mod(pow, &add_mod(&one, &mul_mod(u, &sub_mod(gate, &one))))
}

/// develop `first_chunk::<BATCHED_RELATION_PARTIAL_LENGTH>()`.
// differs: a function of its own; it cannot fail, since the length is fixed.
pub fn first_eight(row: &[U256; 9]) -> [U256; 8] {
    [
        row[0], row[1], row[2], row[3], row[4], row[5], row[6], row[7],
    ]
}

/// develop `check_sum`.
// differs: renamed, because check.sh reserves `check_*` for claims.
pub fn sum_matches(row: &[U256; 9], target: &U256) -> bool {
    same(&add_mod(&row[0], &row[1]), target)
}

// differs: this function and the next two fill an array in a loop, for develop's `map` and
// `from_fn` inside `verify_sumcheck`.
/// develop `BARY_BYTES.each_ref().map(Fr::from_array)`.
fn denominators() -> [U256; 8] {
    let bytes = BARY_BYTES;
    let mut out = [U256::ZERO; 8];
    let mut i = 0;
    while i < 8 {
        out[i] = decode(&bytes[i]);
        i += 1;
    }
    out
}

/// develop `ZK_BARY_BYTES.each_ref().map(Fr::from_array)`.
fn zk_denominators() -> [U256; 9] {
    let bytes = ZK_BARY_BYTES;
    let mut out = [U256::ZERO; 9];
    let mut i = 0;
    while i < 9 {
        out[i] = decode(&bytes[i]);
        i += 1;
    }
    out
}

/// develop `array::from_fn(|i| Fr::from_u64(i))`: the domain points.
fn domain_points() -> [U256; 9] {
    let mut points = [U256::ZERO; 9];
    let mut i = 0;
    while i < 9 {
        points[i] = U256::from_u32(i as u32);
        i += 1;
    }
    points
}

/// develop `compute_next_target_sum`.
// differs: `one` and `zero` are locals; develop passes them in.
pub fn compute_next_target_sum<const N: usize>(
    round_univariate: &[U256; N],
    round_challenge: &U256,
    denominators: &[U256; N],
    points: &[U256; N],
) -> Result<U256, VerifyError> {
    // B(u) = prod (u - i) over the domain points
    let mut scaled_denominators = [U256::ZERO; N];
    let mut b_poly = U256::from_u32(1);
    let mut i = 0;
    while i < N {
        let diff = sub_mod(round_challenge, &points[i]);
        b_poly = mul_mod(&b_poly, &diff);
        scaled_denominators[i] = mul_mod(&denominators[i], &diff);
        i += 1;
    }

    let mut denominator_inverses = [U256::ZERO; N];
    if !batch_inverse(&scaled_denominators, &mut denominator_inverses, N) {
        return Err(VerifyError::SumcheckFailed);
    }

    let mut acc = U256::ZERO;
    let mut i = 0;
    while i < N {
        acc = add_mod(
            &acc,
            &mul_mod(&round_univariate[i], &denominator_inverses[i]),
        );
        i += 1;
    }

    Ok(mul_mod(&b_poly, &acc))
}

/// develop `verify_sumcheck`, from the constants to the end of the loop over the rounds: the last
/// round target and pow evaluation. `zk` is develop's local of that name.
// differs: a function of its own; Aeneas does not translate the loop's early returns inside
// `verify_sumcheck`.
#[allow(clippy::question_mark, reason = "Aeneas translates no `?` in a loop")]
pub fn verify_rounds(
    proof: &Proof,
    tp: &Transcript,
    zk: Option<(&ZkProof, &U256)>,
    log_n: usize,
) -> Result<(U256, U256), VerifyError> {
    let one = U256::from_u32(1);
    let points = domain_points();
    let points8 = first_eight(&points);
    let denominators = denominators();
    // differs: computed for a non-ZK proof too, which does not read them.
    let zk_denominators = zk_denominators();
    let mut round_target = match zk {
        Some((zk, libra_challenge)) => mul_mod(libra_challenge, &zk.libra_sum),
        None => U256::ZERO,
    };
    let mut pow_partial_evaluation = one;

    let mut round = 0;
    while round < log_n {
        let row = &proof.sumcheck_univariates[round];
        let u = &tp.sumcheck_u_challenges[round];
        let gate = &tp.gate_challenges[round];
        if !sum_matches(row, &round_target) {
            return Err(VerifyError::SumcheckFailed);
        }
        let next_target = if zk.is_some() {
            compute_next_target_sum::<9>(row, u, &zk_denominators, &points)
        } else {
            compute_next_target_sum::<8>(&first_eight(row), u, &denominators, &points8)
        };
        // differs: a `match` for `?`, which Aeneas does not translate in a loop.
        round_target = match next_target {
            Ok(target) => target,
            Err(e) => return Err(e),
        };
        pow_partial_evaluation = partially_evaluate_pow(gate, &pow_partial_evaluation, u);
        round += 1;
    }
    Ok((round_target, pow_partial_evaluation))
}

/// Each value as the [`Zr`] that `reference_relations` computes with.
// differs: develop has one type for field elements. The relations use `+`, `-` and `*`, which
// `U256` does not have modulo r, so they take the wrapper `Zr`.
pub fn zrs<const N: usize>(values: &[U256; N]) -> [Zr; N] {
    let mut out = Zr::zero_array::<N>();
    let mut i = 0;
    while i < N {
        out[i] = Zr(values[i]);
        i += 1;
    }
    out
}

/// develop `verify_sumcheck`.
pub fn verify_sumcheck(
    proof: &Proof,
    tp: &Transcript,
    vk: &VerificationKey,
) -> Result<(), VerifyError> {
    // differs: develop's `usize::try_from` and `(1..=25).contains` as one comparison.
    if vk.log_circuit_size == 0 || vk.log_circuit_size > CONST_PROOF_SIZE_LOG_N as u64 {
        return Err(VerifyError::SumcheckFailed);
    }
    let log_n = vk.log_circuit_size as usize;
    let zk = match (&proof.zk, &tp.libra_challenge) {
        (None, None) => None,
        (Some(zk), Some(libra_challenge)) => Some((zk, libra_challenge)),
        _ => return Err(VerifyError::SumcheckFailed),
    };
    let one = U256::from_u32(1);
    let (round_target, pow_partial_evaluation) = verify_rounds(proof, tp, zk, log_n)?;

    // differs: `rel_params` rebuilt with `Zr` (see [`zrs`]).
    let rel_params = relations::RelationParameters {
        eta: Zr(tp.rel_params.eta),
        rom_logup_gamma: Zr(tp.rel_params.rom_logup_gamma),
        beta: Zr(tp.rel_params.beta),
        gamma: Zr(tp.rel_params.gamma),
        public_inputs_delta: Zr(tp.rel_params.public_inputs_delta),
    };
    let mut grand_honk_relation_sum = accumulate_relation_evaluations(
        &zrs::<NUMBER_OF_ENTITIES>(&proof.sumcheck_evaluations),
        &rel_params,
        &zrs::<NUMBER_OF_ALPHAS>(&tp.alphas),
        Zr(pow_partial_evaluation),
    )
    .0;
    if let Some((zk, libra_challenge)) = zk {
        let mut evaluation = one;
        let mut i = 2;
        while i < log_n {
            evaluation = mul_mod(&evaluation, &sub_mod(&one, &tp.sumcheck_u_challenges[i]));
            i += 1;
        }
        grand_honk_relation_sum = add_mod(
            &mul_mod(&grand_honk_relation_sum, &sub_mod(&one, &evaluation)),
            &mul_mod(&zk.libra_evaluation, libra_challenge),
        );
    }

    if same(&grand_honk_relation_sum, &round_target) {
        Ok(())
    } else {
        Err(VerifyError::SumcheckFailed)
    }
}
