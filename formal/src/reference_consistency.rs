// bb v6.1.0: honk_zk_contract.hpp, SUBGROUP_SIZE
pub const SUBGROUP_SIZE: usize = 256;

// bb v6.1.0: honk_zk_contract.hpp, LIBRA_UNIVARIATES_LENGTH
pub const LIBRA_UNIVARIATES_LENGTH: usize = 9;

const SUBGROUP_GENERATOR_INVERSE: Word = [
    0x20, 0x4b, 0xd3, 0x27, 0x74, 0x22, 0xfa, 0xd3, 0x64, 0x75, 0x1a, 0xd9, 0x38, 0xe2, 0xb5, 0xe6,
    0xa5, 0x4c, 0xf8, 0xc6, 0x87, 0x12, 0x84, 0x8a, 0x69, 0x2c, 0x55, 0x3d, 0x03, 0x29, 0xf5, 0xd6,
];

// bb v6.1.0: honk_zk_contract.hpp, checkEvalsConsistency
fn check_evals_consistency(
    libra_poly_evals: &[U256; LIBRA_EVALUATIONS],
    gemini_r: &U256,
    u_challenges: &[U256; CONST_PROOF_SIZE_LOG_N],
    libra_eval: &U256,
    log_n: usize,
) -> Result<(), VerifyError> {
    let one = U256::one();
    let vanishing_poly_eval = gemini_r.pow(SUBGROUP_SIZE as u64) - &one;
    if vanishing_poly_eval.is_zero() {
        return Err(VerifyError::GeminiChallengeInSubgroup);
    }

    let mut challenge_poly_lagrange = U256::zero_array::<SUBGROUP_SIZE>();
    challenge_poly_lagrange[0] = one.clone();
    for (chunk, u) in challenge_poly_lagrange[1..]
        .as_chunks_mut::<LIBRA_UNIVARIATES_LENGTH>()
        .0
        .iter_mut()
        .zip(u_challenges)
        .take(log_n)
    {
        chunk[0] = one.clone();
        for idx in 1..LIBRA_UNIVARIATES_LENGTH {
            chunk[idx] = &chunk[idx - 1] * u;
        }
    }

    let generator_inverse = U256::from_array(&SUBGROUP_GENERATOR_INVERSE);
    let mut root_power = one.clone();
    let mut denominators = U256::zero_array::<SUBGROUP_SIZE>();
    for denominator in &mut denominators {
        *denominator = &root_power * gemini_r - &one;
        root_power = root_power * &generator_inverse;
    }
    let mut inverted = U256::zero_array::<SUBGROUP_SIZE>();
    batch_inverse(&denominators, &mut inverted).map_err(|_| VerifyError::ConsistencyCheckFailed)?;
    let mut challenge_poly_eval = U256::zero();
    for (lagrange, inverse) in challenge_poly_lagrange.iter().zip(&inverted) {
        challenge_poly_eval = challenge_poly_eval + &(lagrange * inverse);
    }

    let numerator = &vanishing_poly_eval * &U256::from_u64(SUBGROUP_SIZE as u64).inverse();
    let challenge_poly_eval = challenge_poly_eval * &numerator;
    let lagrange_first = &inverted[0] * &numerator;
    let lagrange_last = &inverted[SUBGROUP_SIZE - 1] * &numerator;

    let mut diff = &lagrange_first * &libra_poly_evals[2];
    diff = diff
        + &((gemini_r - &generator_inverse)
            * &(&libra_poly_evals[1]
                - &libra_poly_evals[2]
                - &(&libra_poly_evals[0] * &challenge_poly_eval)));
    diff = diff + &(&lagrange_last * &(&libra_poly_evals[2] - libra_eval))
        - &(&vanishing_poly_eval * &libra_poly_evals[3]);
    if !diff.is_zero() {
        return Err(VerifyError::ConsistencyCheckFailed);
    }
    Ok(())
}
