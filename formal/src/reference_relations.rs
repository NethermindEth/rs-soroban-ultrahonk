pub const NUMBER_OF_SUBRELATIONS: usize = 31;

pub const NUMBER_OF_ENTITIES: usize = 41;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Zr(pub Bn254Fr);

impl Zr {
    pub fn one() -> Self {
        Self(Bn254Fr::from_u256(U256::from_u32(1)))
    }

    pub fn from_u64(x: u64) -> Self {
        Self(Bn254Fr::from_u256(U256::from_u128(x as u128)))
    }

    /// Precomputed NEG_HALF = (r - 1)/2, where `r` is the BN254 *scalar*-field
    /// modulus (not the base-field modulus `p`). Equivalently -1/2 mod r.
    pub fn neg_half() -> Self {
        Self(Bn254Fr::from_bytes(bytesn!(
            &env,
            0x183227397098d014dc2822db40c0ac2e9419f4243cdcb848a1f0fac9f8000000
        )))
    }

    pub fn minus_one() -> Self {
        Self(Bn254Fr::from_bytes(bytesn!(
            &env,
            0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000
        )))
    }

    pub fn minus_two() -> Self {
        Self(Bn254Fr::from_bytes(bytesn!(
            &env,
            0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593efffffff
        )))
    }

    pub fn minus_three() -> Self {
        Self(Bn254Fr::from_bytes(bytesn!(
            &env,
            0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593effffffe
        )))
    }
}

/// Challenges and derived values the relations take as parameters.
///
/// BB: `Honk.RelationParameters`
#[derive(Clone, Debug)]
pub struct RelationParameters {
    pub eta: Zr,
    /// Additive offset of the ROM log-derivative relation.
    pub rom_logup_gamma: Zr,
    pub beta: Zr,
    pub gamma: Zr,
    pub public_inputs_delta: Zr,
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateArithmeticRelation
fn accumulate_arithmetic_relation(p: &Evaluations, evals: &mut Subrelations, domain_sep: &Zr) {
    let one = Zr::one();
    let two = Zr::from_u64(2);
    let three = Zr::from_u64(3);
    let neg_half = Zr::neg_half();

    let q_arith = &p[Q_ARITH];
    let qm = &p[QM];
    let wr = &p[WR];
    let wl = &p[WL];
    let ql = &p[QL];
    let qr = &p[QR];
    let qo = &p[QO];
    let q4 = &p[Q4];
    let w4 = &p[W4];
    let qc = &p[QC];
    let w4_shift = &p[W4_SHIFT];
    let wl_shift = &p[WL_SHIFT];
    let wo = &p[WO];
    {
        let mut accum = (q_arith - &three) * (qm * wr * wl) * &neg_half;
        accum = accum + ql * wl + qr * wr + qo * wo + q4 * w4 + qc;
        accum = (accum + (q_arith - &one) * w4_shift) * q_arith * domain_sep;
        evals[6] = accum;
    }
    {
        let mut accum = wl + w4 - wl_shift + qm;
        accum = accum * (q_arith - &two) * (q_arith - &one) * q_arith * domain_sep;
        evals[7] = accum;
    }
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulatePermutationRelation
fn accumulate_permutation_relation(
    p: &Evaluations,
    rp: &RelationParameters,
    evals: &mut Subrelations,
    domain_sep: &Zr,
) {
    let wl = &p[WL];
    let wr = &p[WR];
    let wo = &p[WO];
    let w4 = &p[W4];
    let z_perm = &p[Z_PERM];
    let lagrange_first = &p[LAGRANGE_FIRST];
    let z_perm_shift = &p[Z_PERM_SHIFT];
    let lagrange_last = &p[LAGRANGE_LAST];

    let grand_product_numerator = {
        let mut num = wl + &p[ID1] * &rp.beta + &rp.gamma;
        num = num
            * (wr + &p[ID2] * &rp.beta + &rp.gamma)
            * (wo + &p[ID3] * &rp.beta + &rp.gamma)
            * (w4 + &p[ID4] * &rp.beta + &rp.gamma);
        num
    };

    let grand_product_denominator = {
        let mut den = wl + &p[SIGMA1] * &rp.beta + &rp.gamma;
        den = den
            * (wr + &p[SIGMA2] * &rp.beta + &rp.gamma)
            * (wo + &p[SIGMA3] * &rp.beta + &rp.gamma)
            * (w4 + &p[SIGMA4] * &rp.beta + &rp.gamma);
        den
    };

    {
        evals[0] = ((z_perm + lagrange_first) * grand_product_numerator
            - (z_perm_shift + lagrange_last * &rp.public_inputs_delta) * grand_product_denominator)
            * domain_sep;
    }

    {
        evals[1] = lagrange_last * z_perm_shift * domain_sep;
    }

    {
        evals[2] = lagrange_first * z_perm * domain_sep;
    }
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateLogDerivativeLookupRelation
fn accumulate_log_derivative_lookup_relation(
    p: &Evaluations,
    rp: &RelationParameters,
    evals: &mut Subrelations,
    domain_sep: &Zr,
) {
    let beta_sqr = &rp.beta * &rp.beta;
    let table_term = &p[TABLE1]
        + &rp.gamma
        + &p[TABLE2] * &rp.beta
        + &p[TABLE3] * &beta_sqr
        + &p[TABLE4] * &beta_sqr * &rp.beta;

    let derived_entry_1 = &p[WL] + &rp.gamma + &p[QR] * &p[WL_SHIFT];
    let derived_entry_2 = &p[WR] + &p[QM] * &p[WR_SHIFT];
    let derived_entry_3 = &p[WO] + &p[QC] * &p[WO_SHIFT];
    let lookup_term = derived_entry_1
        + derived_entry_2 * &rp.beta
        + derived_entry_3 * &beta_sqr
        + &p[QO] * &beta_sqr * &rp.beta;

    let lookup_inverse = &p[LOOKUP_INVERSES] * &table_term;
    let table_inverse = &p[LOOKUP_INVERSES] * &lookup_term;

    let inverse_exists_xor =
        &p[LOOKUP_READ_TAGS] + &p[Q_LOOKUP] - &p[LOOKUP_READ_TAGS] * &p[Q_LOOKUP];

    let accumulator_none =
        (lookup_term * table_term * &p[LOOKUP_INVERSES] - inverse_exists_xor) * domain_sep;
    let accumulator_one = &p[Q_LOOKUP] * lookup_inverse - &p[LOOKUP_READ_COUNTS] * table_inverse;

    let read_tag = &p[LOOKUP_READ_TAGS];
    let read_tag_boolean_relation = read_tag * read_tag - read_tag;

    evals[3] = accumulator_none;
    evals[4] = accumulator_one;
    evals[5] = read_tag_boolean_relation * domain_sep;
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateDeltaRangeRelation
fn accumulate_delta_range_relation(p: &Evaluations, evals: &mut Subrelations, domain_sep: &Zr) {
    let minus_one = Zr::minus_one();
    let minus_two = Zr::minus_two();
    let minus_three = Zr::minus_three();

    let wr = &p[WR];
    let wl = &p[WL];
    let wo = &p[WO];
    let w4 = &p[W4];
    let wl_shift = &p[WL_SHIFT];
    let delta_1 = wr - wl;
    let delta_2 = wo - wr;
    let delta_3 = w4 - wo;
    let delta_4 = wl_shift - w4;
    let deltas = [delta_1, delta_2, delta_3, delta_4];
    let negs = [minus_one, minus_two, minus_three];
    let q_range_dom = &p[Q_RANGE] * domain_sep;

    for i in 0..4 {
        let mut acc = deltas[i].clone();
        for n in &negs {
            acc = acc * (&deltas[i] + n);
        }
        evals[8 + i] = acc * &q_range_dom;
    }
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateEllipticRelation
fn accumulate_elliptic_relation(p: &Evaluations, evals: &mut Subrelations, domain_sep: &Zr) {
    let one = Zr::one();
    let nine = Zr::from_u64(9);

    let x1 = &p[WR];
    let y1 = &p[WO];
    let x2 = &p[WL_SHIFT];
    let y2 = &p[W4_SHIFT];
    let x3 = &p[WR_SHIFT];
    let y3 = &p[WO_SHIFT];

    let q_sign = &p[QL];
    let q_double = &p[QM];
    let q_gate = &p[Q_ELLIPTIC];

    let delta_x = x2 - x1;
    let y1_sq = y1 * y1;

    let x_add_id = {
        let y2_sq = y2 * y2;
        let y1y2 = y1 * y2 * q_sign;
        (x3 + x2 + x1) * &delta_x * &delta_x - &y2_sq - &y1_sq + &y1y2 + &y1y2
    };
    let y_add_id = {
        let y_diff = y2 * q_sign - y1;
        (y1 + y3) * &delta_x + (x3 - x1) * &y_diff
    };

    const B_NEG: u64 = 17;
    let b_neg = Zr::from_u64(B_NEG);

    let x_double_id = {
        let x_pow_4 = (&y1_sq + &b_neg) * x1;
        let mut y1_sqr_mul_4 = &y1_sq + &y1_sq;
        y1_sqr_mul_4 = &y1_sqr_mul_4 + &y1_sqr_mul_4;
        let x_pow_4_mul_9 = x_pow_4 * &nine;
        (x3 + x1 + x1) * y1_sqr_mul_4 - x_pow_4_mul_9
    };
    let y_double_id = {
        let x1_sqr_mul_3 = (x1 + x1 + x1) * x1;
        x1_sqr_mul_3 * (x1 - x3) - (y1 + y1) * (y1 + y3)
    };

    let q_gate_dom = q_gate * domain_sep;
    let add_factor = (one - q_double) * &q_gate_dom;
    let double_factor = q_double * q_gate_dom;

    evals[12] = x_add_id * &add_factor + x_double_id * &double_factor;
    evals[13] = y_add_id * add_factor + y_double_id * double_factor;
}
