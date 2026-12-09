//! bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, RelationsLib (31 subrelations)

use crate::field::Fr;
use crate::types::{
    RelationParameters, Wire, NUMBER_OF_ALPHAS, NUMBER_OF_ENTITIES, NUMBER_OF_SUBRELATIONS,
};
use core::ops::Index;
use soroban_sdk::{crypto::bn254::Bn254Fr, Env, U256};

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, wire
impl Index<Wire> for [Fr] {
    type Output = Fr;

    #[inline(always)]
    fn index(&self, wire: Wire) -> &Self::Output {
        &self[wire.index()]
    }
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateArithmeticRelation
fn accumulate_arithmetic_relation(
    env: &Env,
    p: &[Fr; NUMBER_OF_ENTITIES],
    evals: &mut [Fr; NUMBER_OF_SUBRELATIONS],
    domain_sep: &Fr,
) {
    let one = Fr::one(env);
    let two = Fr::from_u64(env, 2);
    let three = Fr::from_u64(env, 3);
    let neg_half = Fr::neg_half(env);

    let q_arith = &p[Wire::QArith];
    let qm = &p[Wire::Qm];
    let wr = &p[Wire::Wr];
    let wl = &p[Wire::Wl];
    let ql = &p[Wire::Ql];
    let qr = &p[Wire::Qr];
    let qo = &p[Wire::Qo];
    let q4 = &p[Wire::Q4];
    let w4 = &p[Wire::W4];
    let qc = &p[Wire::Qc];
    let w4_shift = &p[Wire::W4Shift];
    let wl_shift = &p[Wire::WlShift];
    let wo = &p[Wire::Wo];
    // Relation 0
    {
        let mut accum = (q_arith - &three) * (qm * wr * wl) * &neg_half;
        accum = accum + ql * wl + qr * wr + qo * wo + q4 * w4 + qc;
        accum = (accum + (q_arith - &one) * w4_shift) * q_arith * domain_sep;
        evals[6] = accum;
    }
    // Relation 1
    {
        let mut accum = wl + w4 - wl_shift + qm;
        accum = accum * (q_arith - &two) * (q_arith - &one) * q_arith * domain_sep;
        evals[7] = accum;
    }
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulatePermutationRelation
fn accumulate_permutation_relation(
    p: &[Fr; NUMBER_OF_ENTITIES],
    rp: &RelationParameters,
    evals: &mut [Fr; NUMBER_OF_SUBRELATIONS],
    domain_sep: &Fr,
) {
    let wl = &p[Wire::Wl];
    let wr = &p[Wire::Wr];
    let wo = &p[Wire::Wo];
    let w4 = &p[Wire::W4];
    let z_perm = &p[Wire::ZPerm];
    let lagrange_first = &p[Wire::LagrangeFirst];
    let z_perm_shift = &p[Wire::ZPermShift];
    let lagrange_last = &p[Wire::LagrangeLast];

    let grand_product_numerator = {
        let mut num = wl + &p[Wire::Id1] * &rp.beta + &rp.gamma;
        num = num
            * (wr + &p[Wire::Id2] * &rp.beta + &rp.gamma)
            * (wo + &p[Wire::Id3] * &rp.beta + &rp.gamma)
            * (w4 + &p[Wire::Id4] * &rp.beta + &rp.gamma);
        num
    };

    let grand_product_denominator = {
        let mut den = wl + &p[Wire::Sigma1] * &rp.beta + &rp.gamma;
        den = den
            * (wr + &p[Wire::Sigma2] * &rp.beta + &rp.gamma)
            * (wo + &p[Wire::Sigma3] * &rp.beta + &rp.gamma)
            * (w4 + &p[Wire::Sigma4] * &rp.beta + &rp.gamma);
        den
    };

    // Contribution 2
    {
        evals[0] = ((z_perm + lagrange_first) * grand_product_numerator
            - (z_perm_shift + lagrange_last * &rp.public_inputs_delta) * grand_product_denominator)
            * domain_sep;
    }

    // Contribution 3
    {
        evals[1] = lagrange_last * z_perm_shift * domain_sep;
    }

    // Contribution 4
    {
        evals[2] = lagrange_first * z_perm * domain_sep;
    }
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateLogDerivativeLookupRelation
fn accumulate_log_derivative_lookup_relation(
    p: &[Fr; NUMBER_OF_ENTITIES],
    rp: &RelationParameters,
    evals: &mut [Fr; NUMBER_OF_SUBRELATIONS],
    domain_sep: &Fr,
) {
    let beta_sqr = &rp.beta * &rp.beta;
    let table_term = &p[Wire::Table1]
        + &rp.gamma
        + &p[Wire::Table2] * &rp.beta
        + &p[Wire::Table3] * &beta_sqr
        + &p[Wire::Table4] * &beta_sqr * &rp.beta;

    let derived_entry_1 = &p[Wire::Wl] + &rp.gamma + &p[Wire::Qr] * &p[Wire::WlShift];
    let derived_entry_2 = &p[Wire::Wr] + &p[Wire::Qm] * &p[Wire::WrShift];
    let derived_entry_3 = &p[Wire::Wo] + &p[Wire::Qc] * &p[Wire::WoShift];
    let lookup_term = derived_entry_1
        + derived_entry_2 * &rp.beta
        + derived_entry_3 * &beta_sqr
        + &p[Wire::Qo] * &beta_sqr * &rp.beta;

    let lookup_inverse = &p[Wire::LookupInverses] * &table_term;
    let table_inverse = &p[Wire::LookupInverses] * &lookup_term;

    let inverse_exists_xor =
        &p[Wire::LookupReadTags] + &p[Wire::QLookup] - &p[Wire::LookupReadTags] * &p[Wire::QLookup];

    let accumulator_none =
        (lookup_term * table_term * &p[Wire::LookupInverses] - inverse_exists_xor) * domain_sep;
    let accumulator_one =
        &p[Wire::QLookup] * lookup_inverse - &p[Wire::LookupReadCounts] * table_inverse;

    let read_tag = &p[Wire::LookupReadTags];
    let read_tag_boolean_relation = read_tag * read_tag - read_tag;

    evals[3] = accumulator_none;
    evals[4] = accumulator_one;
    evals[5] = read_tag_boolean_relation * domain_sep;
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateDeltaRangeRelation
fn accumulate_delta_range_relation(
    env: &Env,
    p: &[Fr; NUMBER_OF_ENTITIES],
    evals: &mut [Fr; NUMBER_OF_SUBRELATIONS],
    domain_sep: &Fr,
) {
    let minus_one = Fr::minus_one(env);
    let minus_two = Fr::minus_two(env);
    let minus_three = Fr::minus_three(env);

    let wr = &p[Wire::Wr];
    let wl = &p[Wire::Wl];
    let wo = &p[Wire::Wo];
    let w4 = &p[Wire::W4];
    let wl_shift = &p[Wire::WlShift];
    let delta_1 = wr - wl;
    let delta_2 = wo - wr;
    let delta_3 = w4 - wo;
    let delta_4 = wl_shift - w4;
    let deltas = [delta_1, delta_2, delta_3, delta_4];
    let negs = [minus_one, minus_two, minus_three];
    let q_range_dom = &p[Wire::QRange] * domain_sep;

    // Contributions 6..9
    for i in 0..4 {
        let mut acc = deltas[i].clone();
        for n in &negs {
            acc = acc * (&deltas[i] + n);
        }
        evals[8 + i] = acc * &q_range_dom;
    }
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateEllipticRelation
fn accumulate_elliptic_relation(
    env: &Env,
    p: &[Fr; NUMBER_OF_ENTITIES],
    evals: &mut [Fr; NUMBER_OF_SUBRELATIONS],
    domain_sep: &Fr,
) {
    let one = Fr::one(env);
    let nine = Fr::from_u64(env, 9);

    let x1 = &p[Wire::Wr];
    let y1 = &p[Wire::Wo];
    let x2 = &p[Wire::WlShift];
    let y2 = &p[Wire::W4Shift];
    let x3 = &p[Wire::WrShift];
    let y3 = &p[Wire::WoShift];

    let q_sign = &p[Wire::Ql];
    let q_double = &p[Wire::Qm];
    let q_gate = &p[Wire::QElliptic];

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
    let b_neg = Fr::from_u64(env, B_NEG);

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

    // Contribution 10: elliptic x
    evals[12] = x_add_id * &add_factor + x_double_id * &double_factor;
    // Contribution 11: elliptic y
    evals[13] = y_add_id * add_factor + y_double_id * double_factor;
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateMemoryRelation
fn accumulate_memory_relation(
    env: &Env,
    p: &[Fr; NUMBER_OF_ENTITIES],
    rp: &RelationParameters,
    evals: &mut [Fr; NUMBER_OF_SUBRELATIONS],
    domain_sep: &Fr,
) {
    let one = Fr::one(env);
    let minus_one = Fr::minus_one(env);

    let wl = &p[Wire::Wl];
    let wr = &p[Wire::Wr];
    let wo = &p[Wire::Wo];
    let w4 = &p[Wire::W4];
    let wl_shift = &p[Wire::WlShift];
    let wr_shift = &p[Wire::WrShift];
    let wo_shift = &p[Wire::WoShift];
    let w4_shift = &p[Wire::W4Shift];
    let ql = &p[Wire::Ql];
    let qr = &p[Wire::Qr];
    let qo = &p[Wire::Qo];
    let q4 = &p[Wire::Q4];
    let qm = &p[Wire::Qm];
    let qc = &p[Wire::Qc];
    let q_memory = &p[Wire::QMemory];

    let eta_two = &rp.eta * &rp.eta;
    let eta_three = &eta_two * &rp.eta;

    let partial_record_check = wo * &eta_three + wr * &eta_two + wl * &rp.eta + qc;
    let memory_record_check = &partial_record_check - w4;

    let index_delta = wl_shift - wl;
    let record_delta = w4_shift - w4;
    let index_is_monotonically_increasing = &index_delta * (&index_delta - &one);
    let one_minus_index_delta = &index_delta * &minus_one + &one;
    let adjacent_values_match_if_adjacent_indices_match = &one_minus_index_delta * record_delta;

    let ql_qr = ql * qr;
    let q_memory_dom = q_memory * domain_sep;
    evals[15] = adjacent_values_match_if_adjacent_indices_match * &ql_qr * &q_memory_dom;
    evals[16] = &index_is_monotonically_increasing * &ql_qr * &q_memory_dom;

    let rom_consistency_check_identity = &memory_record_check * &ql_qr;

    let access_type = w4 - &partial_record_check;
    let access_check = &access_type * (&access_type - &one);

    let next_gate_access_type =
        w4_shift - (wo_shift * &eta_three + wr_shift * &eta_two + wl_shift * &rp.eta);
    let value_delta = wo_shift - wo;
    let adjacent_values_match_if_adjacent_indices_match_and_next_access_is_a_read_operation =
        &one_minus_index_delta * value_delta * (&next_gate_access_type * &minus_one + &one);

    let next_gate_access_type_is_boolean =
        &next_gate_access_type * &next_gate_access_type - &next_gate_access_type;

    evals[17] = adjacent_values_match_if_adjacent_indices_match_and_next_access_is_a_read_operation
        * qo
        * &q_memory_dom;
    evals[18] = index_is_monotonically_increasing * qo * &q_memory_dom;
    evals[19] = next_gate_access_type_is_boolean * qo * &q_memory_dom;

    let ram_consistency_check_identity = access_check * qo;
    let timestamp_delta = wr_shift - wr;
    let ram_timestamp_check_identity = one_minus_index_delta * timestamp_delta - wo;

    let memory_identity = (rom_consistency_check_identity
        + ram_timestamp_check_identity * (q4 * ql)
        + memory_record_check * (qm * ql)
        + ram_consistency_check_identity)
        * q_memory_dom;
    evals[14] = memory_identity;
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateRomLogupRelation
fn accumulate_rom_logup_relation(
    env: &Env,
    p: &[Fr; NUMBER_OF_ENTITIES],
    rp: &RelationParameters,
    evals: &mut [Fr; NUMBER_OF_SUBRELATIONS],
    domain_sep: &Fr,
) {
    let one = Fr::one(env);

    let wl = &p[Wire::Wl];
    let wr = &p[Wire::Wr];
    let wo = &p[Wire::Wo];
    let w4 = &p[Wire::W4];
    let ql = &p[Wire::Ql];
    let qr = &p[Wire::Qr];
    let q4 = &p[Wire::Q4];
    let qc = &p[Wire::Qc];
    let q_memory = &p[Wire::QMemory];

    let eta_two = &rp.eta * &rp.eta;

    let one_minus_ql = &one - ql;
    let q_logup_table = qr * &one_minus_ql;
    let q_logup_read = q4 * &one_minus_ql;
    let denom = &rp.rom_logup_gamma + wl + wr * &rp.eta + qc * &eta_two;

    evals[20] = (&q_logup_table + &q_logup_read) * (w4 * &denom - &one) * (q_memory * domain_sep);
    // Linearly dependent: summed over the trace, so not scaled by pow.
    evals[21] = (q_logup_read - q_logup_table * wo) * w4 * q_memory;
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateNnfRelation
fn accumulate_nnf_relation(
    env: &Env,
    p: &[Fr; NUMBER_OF_ENTITIES],
    evals: &mut [Fr; NUMBER_OF_SUBRELATIONS],
    domain_sep: &Fr,
) {
    let limb_size = Fr(Bn254Fr::from_u256(U256::from_u128(env, 1 << 68)));
    let sublimb_shift = Fr::from_u64(env, 1 << 14);

    let wl = &p[Wire::Wl];
    let wr = &p[Wire::Wr];
    let wo = &p[Wire::Wo];
    let w4 = &p[Wire::W4];
    let wl_shift = &p[Wire::WlShift];
    let wr_shift = &p[Wire::WrShift];
    let wo_shift = &p[Wire::WoShift];
    let w4_shift = &p[Wire::W4Shift];
    let qr = &p[Wire::Qr];
    let qo = &p[Wire::Qo];
    let q4 = &p[Wire::Q4];
    let qm = &p[Wire::Qm];
    let q_nnf = &p[Wire::QNnf];

    let mut limb_subproduct = wl * wr_shift + wl_shift * wr;

    let mut non_native_field_gate_2 = wl * w4 + wr * wo - wo_shift;
    non_native_field_gate_2 = non_native_field_gate_2 * &limb_size - w4_shift + &limb_subproduct;
    non_native_field_gate_2 = non_native_field_gate_2 * q4;

    limb_subproduct = limb_subproduct * &limb_size + wl_shift * wr_shift;

    let non_native_field_gate_1 = (&limb_subproduct - (wo + w4)) * qo;

    let non_native_field_gate_3 = (&limb_subproduct + w4 - (wo_shift + w4_shift)) * qm;

    let non_native_field_identity =
        (non_native_field_gate_1 + non_native_field_gate_2 + non_native_field_gate_3) * qr;

    let mut limb_accumulator_1 = wr_shift * &sublimb_shift + wl_shift;
    limb_accumulator_1 = limb_accumulator_1 * &sublimb_shift + wo;
    limb_accumulator_1 = limb_accumulator_1 * &sublimb_shift + wr;
    limb_accumulator_1 = limb_accumulator_1 * &sublimb_shift + wl;
    limb_accumulator_1 = (limb_accumulator_1 - w4) * q4;

    let mut limb_accumulator_2 = wo_shift * &sublimb_shift + wr_shift;
    limb_accumulator_2 = limb_accumulator_2 * &sublimb_shift + wl_shift;
    limb_accumulator_2 = limb_accumulator_2 * &sublimb_shift + w4;
    limb_accumulator_2 = limb_accumulator_2 * &sublimb_shift + wo;
    limb_accumulator_2 = (limb_accumulator_2 - w4_shift) * qm;

    let limb_accumulator_identity = (limb_accumulator_1 + limb_accumulator_2) * qo;

    let nnf_identity =
        (non_native_field_identity + limb_accumulator_identity) * (q_nnf * domain_sep);
    evals[22] = nnf_identity;
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulatePoseidonExternalRelation
fn accumulate_poseidon_external_relation(
    p: &[Fr; NUMBER_OF_ENTITIES],
    evals: &mut [Fr; NUMBER_OF_SUBRELATIONS],
    domain_sep: &Fr,
) {
    let wl = &p[Wire::Wl];
    let ql = &p[Wire::Ql];
    let wr = &p[Wire::Wr];
    let qr = &p[Wire::Qr];
    let wo = &p[Wire::Wo];
    let qo = &p[Wire::Qo];
    let w4 = &p[Wire::W4];
    let q4 = &p[Wire::Q4];
    let wl_shift = &p[Wire::WlShift];
    let wr_shift = &p[Wire::WrShift];
    let wo_shift = &p[Wire::WoShift];
    let w4_shift = &p[Wire::W4Shift];
    let q_poseidon = &p[Wire::QPoseidon2External];

    let s1 = wl + ql;
    let s2 = wr + qr;
    let s3 = wo + qo;
    let s4 = w4 + q4;

    let u1_ext = s1.pow(5);
    let u2_ext = s2.pow(5);
    let u3_ext = s3.pow(5);
    let u4_ext = s4.pow(5);

    let t0 = &u1_ext + &u2_ext;
    let t1 = &u3_ext + &u4_ext;
    let t2 = &u2_ext + &u2_ext + &t1;
    let t3 = &u4_ext + &u4_ext + &t0;

    let v4 = &t1 + &t1;
    let v4 = &v4 + &v4 + &t3;
    let v2 = &t0 + &t0;
    let v2 = &v2 + &v2 + &t2;
    let v1 = &t3 + &v2;
    let v3 = &t2 + &v4;

    let q_poseidon_dom = q_poseidon * domain_sep;
    evals[23] = (v1 - wl_shift) * &q_poseidon_dom;
    evals[24] = (v2 - wr_shift) * &q_poseidon_dom;
    evals[25] = (v3 - wo_shift) * &q_poseidon_dom;
    evals[26] = (v4 - w4_shift) * q_poseidon_dom;
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulatePoseidonInternalRelation
fn accumulate_poseidon_internal_relation(
    p: &[Fr; NUMBER_OF_ENTITIES],
    evals: &mut [Fr; NUMBER_OF_SUBRELATIONS],
    domain_sep: &Fr,
    diag: &[Fr; 4],
) {
    let wl = &p[Wire::Wl];
    let ql = &p[Wire::Ql];
    let u1_int = (wl + ql).pow(5);
    let u2_int = &p[Wire::Wr];
    let u3_int = &p[Wire::Wo];
    let u4_int = &p[Wire::W4];
    let wl_shift = &p[Wire::WlShift];
    let wr_shift = &p[Wire::WrShift];
    let wo_shift = &p[Wire::WoShift];
    let w4_shift = &p[Wire::W4Shift];
    let q_poseidon = &p[Wire::QPoseidon2Internal];
    let q_poseidon_dom = q_poseidon * domain_sep;
    let u_sum = &u1_int + u2_int + u3_int + u4_int;

    let w1 = &u1_int * &diag[0] + &u_sum;
    let w2 = u2_int * &diag[1] + &u_sum;
    let w3 = u3_int * &diag[2] + &u_sum;
    let w4 = u4_int * &diag[3] + &u_sum;

    evals[27] = (w1 - wl_shift) * &q_poseidon_dom;
    evals[28] = (w2 - wr_shift) * &q_poseidon_dom;
    evals[29] = (w3 - wo_shift) * &q_poseidon_dom;
    evals[30] = (w4 - w4_shift) * q_poseidon_dom;
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, scaleAndBatchSubrelations
fn scale_and_batch_subrelations(
    evaluations: &[Fr; NUMBER_OF_SUBRELATIONS],
    subrelation_challenges: &[Fr; NUMBER_OF_ALPHAS],
) -> Fr {
    evaluations
        .iter()
        .skip(1)
        .zip(subrelation_challenges)
        .fold(evaluations[0].clone(), |acc, (e, a)| acc + e * a)
}

/// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateRelationEvaluations
pub fn accumulate_relation_evaluations(
    env: &Env,
    purported_evaluations: &[Fr; NUMBER_OF_ENTITIES],
    rp: &RelationParameters,
    alphas: &[Fr; NUMBER_OF_ALPHAS],
    pow_partial_eval: Fr,
) -> Fr {
    let mut evaluations = Fr::zero_array::<NUMBER_OF_SUBRELATIONS>(env);
    let domain_sep = &pow_partial_eval;
    let poseidon_internal_diag = Fr::internal_matrix_diagonal(env);

    accumulate_arithmetic_relation(env, purported_evaluations, &mut evaluations, domain_sep);
    accumulate_permutation_relation(purported_evaluations, rp, &mut evaluations, domain_sep);
    accumulate_log_derivative_lookup_relation(
        purported_evaluations,
        rp,
        &mut evaluations,
        domain_sep,
    );
    accumulate_delta_range_relation(env, purported_evaluations, &mut evaluations, domain_sep);
    accumulate_elliptic_relation(env, purported_evaluations, &mut evaluations, domain_sep);
    accumulate_memory_relation(env, purported_evaluations, rp, &mut evaluations, domain_sep);
    accumulate_rom_logup_relation(env, purported_evaluations, rp, &mut evaluations, domain_sep);
    accumulate_nnf_relation(env, purported_evaluations, &mut evaluations, domain_sep);
    accumulate_poseidon_external_relation(purported_evaluations, &mut evaluations, domain_sep);
    accumulate_poseidon_internal_relation(
        purported_evaluations,
        &mut evaluations,
        domain_sep,
        &poseidon_internal_diag,
    );

    scale_and_batch_subrelations(&evaluations, alphas)
}
