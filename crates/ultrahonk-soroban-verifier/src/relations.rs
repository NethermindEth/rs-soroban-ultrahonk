use crate::field::Fr;
use crate::types::{
    RelationParameters, Wire, NUMBER_OF_ALPHAS, NUMBER_OF_ENTITIES, NUMBER_OF_SUBRELATIONS,
};
use core::ops::{Index, IndexMut};
use soroban_sdk::{crypto::bn254::Bn254Fr, Env, U256};

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, wire
impl Index<Wire> for [Fr; NUMBER_OF_ENTITIES] {
    type Output = Fr;

    #[inline(always)]
    fn index(&self, wire: Wire) -> &Self::Output {
        &self[wire.index()]
    }
}

impl IndexMut<Wire> for [Fr; NUMBER_OF_ENTITIES] {
    fn index_mut(&mut self, wire: Wire) -> &mut Self::Output {
        &mut self[wire.index()]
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

    evals[12] = x_add_id * &add_factor + x_double_id * &double_factor;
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
        .filter(|(e, _)| !e.is_zero())
        .fold(evaluations[0].clone(), |acc, (e, a)| acc + e * a)
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateRelationEvaluations
pub(crate) fn accumulate_relation_evaluations(
    env: &Env,
    p: &[Fr; NUMBER_OF_ENTITIES],
    rp: &RelationParameters,
    alphas: &[Fr; NUMBER_OF_ALPHAS],
    pow_partial_eval: Fr,
) -> Fr {
    let mut evaluations = Fr::zero_array::<NUMBER_OF_SUBRELATIONS>(env);
    let domain_sep = &pow_partial_eval;

    accumulate_arithmetic_relation(env, p, &mut evaluations, domain_sep);
    accumulate_permutation_relation(p, rp, &mut evaluations, domain_sep);
    // Lookup slots 3 to 5 can contribute even when QLookup is zero.
    accumulate_log_derivative_lookup_relation(p, rp, &mut evaluations, domain_sep);

    // Each selector multiplies every slot in its group. Leave inactive slots at zero
    // so the remaining slots keep their original alpha challenges.
    if !p[Wire::QRange].is_zero() {
        accumulate_delta_range_relation(env, p, &mut evaluations, domain_sep);
    }
    if !p[Wire::QElliptic].is_zero() {
        accumulate_elliptic_relation(env, p, &mut evaluations, domain_sep);
    }
    if !p[Wire::QMemory].is_zero() {
        accumulate_memory_relation(env, p, rp, &mut evaluations, domain_sep);
        accumulate_rom_logup_relation(env, p, rp, &mut evaluations, domain_sep);
    }
    if !p[Wire::QNnf].is_zero() {
        accumulate_nnf_relation(env, p, &mut evaluations, domain_sep);
    }
    if !p[Wire::QPoseidon2External].is_zero() {
        accumulate_poseidon_external_relation(p, &mut evaluations, domain_sep);
    }
    if !p[Wire::QPoseidon2Internal].is_zero() {
        let diag = Fr::internal_matrix_diagonal(env);
        accumulate_poseidon_internal_relation(p, &mut evaluations, domain_sep, &diag);
    }

    scale_and_batch_subrelations(&evaluations, alphas)
}

#[cfg(test)]
mod tests {
    use super::accumulate_relation_evaluations;
    use crate::{
        field::Fr,
        types::{
            RelationParameters, Wire, FIELD_ELEMENT_SIZE, NUMBER_OF_ALPHAS, NUMBER_OF_ENTITIES,
            NUMBER_OF_SUBRELATIONS, NUMBER_OF_WITNESS_ENTITIES, NUM_MASKING_POLYNOMIALS,
            PAIRING_POINTS_SIZE,
        },
        Flavour,
    };
    use soroban_sdk::Env;
    use ultrahonk_test_utils::{circuits, BbValues, Fixture, Flavour as FixtureFlavour};

    /// Reads the 41 relation inputs from the proof bytes, where bb `loadProof` puts them, and the
    /// relation parameters and pow from the reference values.
    fn inputs(
        env: &Env,
        fixture: &Fixture,
        flavour: Flavour,
    ) -> ([Fr; NUMBER_OF_ENTITIES], RelationParameters, Fr) {
        let log_n = fixture.bb_values.log_n();
        // ZK adds the Gemini masking and Libra[0] commitments, libraSum, and the masking evaluation.
        let words_before = match flavour {
            Flavour::NonZk => PAIRING_POINTS_SIZE + 2 * NUMBER_OF_WITNESS_ENTITIES,
            Flavour::Zk => {
                PAIRING_POINTS_SIZE
                    + 2 * (NUMBER_OF_WITNESS_ENTITIES + 2)
                    + 1
                    + NUM_MASKING_POLYNOMIALS
            }
        } + flavour.batched_relation_partial_length() * log_n;
        let p = core::array::from_fn(|i| {
            let start = (words_before + i) * FIELD_ELEMENT_SIZE;
            let word = fixture.proof[start..start + FIELD_ELEMENT_SIZE]
                .try_into()
                .unwrap();
            Fr::from_array(env, &word)
        });

        let fr = |path: &str| Fr::from_array(env, &fixture.bb_values.word(path));
        let rp = RelationParameters {
            eta: fr("challenges.eta"),
            rom_logup_gamma: fr("challenges.romLogupGamma"),
            beta: fr("challenges.beta"),
            gamma: fr("challenges.gamma"),
            public_inputs_delta: fr("publicInputsDelta"),
        };
        (p, rp, fr("sumcheck.powPartialEvaluation"))
    }

    fn alphas(env: &Env, bb_values: &BbValues) -> [Fr; NUMBER_OF_ALPHAS] {
        let words = bb_values.words("challenges.alphas");
        assert_eq!(words.len(), NUMBER_OF_ALPHAS);
        core::array::from_fn(|i| Fr::from_array(env, &words[i]))
    }

    /// All-zero relation parameters, pow = 5 and `alphas[i] = 2 + i`.
    fn hand_inputs(env: &Env) -> (RelationParameters, Fr, [Fr; NUMBER_OF_ALPHAS]) {
        let zero = Fr::zero(env);
        let rp = RelationParameters {
            eta: zero.clone(),
            rom_logup_gamma: zero.clone(),
            beta: zero.clone(),
            gamma: zero.clone(),
            public_inputs_delta: zero,
        };
        let alphas = core::array::from_fn(|i| Fr::from_u64(env, 2 + i as u64));
        (rp, Fr::from_u64(env, 5), alphas)
    }

    /// Recovers every slot through the batched sum: slot 0 with all alphas zero, slot k with
    /// `alphas[k - 1] = 1` and the others zero, minus slot 0.
    fn slots(
        env: &Env,
        p: &[Fr; NUMBER_OF_ENTITIES],
        rp: &RelationParameters,
        pow: &Fr,
    ) -> [Fr; NUMBER_OF_SUBRELATIONS] {
        let zeros = Fr::zero_array::<NUMBER_OF_ALPHAS>(env);
        let batch = |alphas: &[Fr; NUMBER_OF_ALPHAS]| {
            accumulate_relation_evaluations(env, p, rp, alphas, pow.clone())
        };
        let slot_0 = batch(&zeros);
        core::array::from_fn(|k| {
            if k == 0 {
                return slot_0.clone();
            }
            let mut alphas = zeros.clone();
            alphas[k - 1] = Fr::one(env);
            batch(&alphas) - &slot_0
        })
    }

    #[test]
    fn subrelations_match_bb() {
        for flavour in FixtureFlavour::all() {
            let mut non_zero = [false; NUMBER_OF_SUBRELATIONS];
            for circuit in circuits() {
                let env = Env::default();
                let fixture = Fixture::load(&circuit, flavour);
                let (p, rp, pow) = inputs(&env, &fixture, flavour.into());
                let actual = slots(&env, &p, &rp, &pow);
                let expected = fixture.bb_values.words("sumcheck.subrelations");
                assert_eq!(expected.len(), NUMBER_OF_SUBRELATIONS);
                for k in 0..NUMBER_OF_SUBRELATIONS {
                    assert_eq!(
                        actual[k].to_bytes(),
                        expected[k],
                        "{circuit} {flavour:?} slot {k}"
                    );
                    non_zero[k] |= !actual[k].is_zero();
                }
            }
            for (k, seen) in non_zero.into_iter().enumerate() {
                assert!(seen, "{flavour:?} slot {k} is zero on every circuit");
            }
        }
    }

    #[test]
    fn inactive_selectors_skip_work_and_preserve_alpha_positions() {
        use soroban_sdk::xdr::ContractCostType::Bn254FrMul;

        for flavour in FixtureFlavour::all() {
            let env = Env::default();
            let fixture = Fixture::load("coverage", flavour);
            let (p, rp, pow) = inputs(&env, &fixture, flavour.into());
            let alphas = alphas(&env, &fixture.bb_values);
            let expected = fixture.bb_values.words("sumcheck.subrelations");
            let multiplications = || env.cost_estimate().budget().tracker(Bn254FrMul).iterations;
            let evaluate = |p: &[Fr; NUMBER_OF_ENTITIES]| {
                let before = multiplications();
                let sum = accumulate_relation_evaluations(&env, p, &rp, &alphas, pow.clone());
                (sum, multiplications() - before)
            };
            let (full_sum, full_muls) = evaluate(&p);

            for (selector, slots) in [
                (Wire::QRange, 8..12),
                (Wire::QElliptic, 12..14),
                (Wire::QMemory, 14..22),
                (Wire::QNnf, 22..23),
                (Wire::QPoseidon2External, 23..27),
                (Wire::QPoseidon2Internal, 27..31),
            ] {
                assert!(!p[selector].is_zero());
                let mut changed = p.clone();
                changed[selector] = Fr::zero(&env);
                let (sum, muls) = evaluate(&changed);
                // The group itself must save work beyond the final alpha products.
                assert!(
                    muls + (slots.len() as u64) < full_muls,
                    "{flavour:?} {selector:?}"
                );
                let expected_sum = slots.fold(full_sum.clone(), |acc, i| {
                    acc - Fr::from_array(&env, &expected[i]) * &alphas[i - 1]
                });
                assert_eq!(sum, expected_sum, "{flavour:?} {selector:?}");
            }
        }
    }

    #[test]
    fn batched_sum_matches_bb() {
        for circuit in circuits() {
            for flavour in FixtureFlavour::all() {
                let env = Env::default();
                let fixture = Fixture::load(&circuit, flavour);
                let (p, rp, pow) = inputs(&env, &fixture, flavour.into());
                let alphas = alphas(&env, &fixture.bb_values);
                assert_eq!(
                    accumulate_relation_evaluations(&env, &p, &rp, &alphas, pow).to_bytes(),
                    fixture.bb_values.word("sumcheck.grandHonkRelationSum"),
                    "{circuit} {flavour:?}"
                );
            }
        }
    }

    /// The relation-level counterpart of bb's `testRevertSumcheckFailedFinalCheck`, which adds 1 to
    /// the last sumcheck evaluation, `Z_PERM_SHIFT`.
    #[test]
    fn z_perm_shift_plus_one_changes_slots_0_and_1() {
        for flavour in FixtureFlavour::all() {
            let env = Env::default();
            let fixture = Fixture::load_default(flavour);
            let (mut p, rp, pow) = inputs(&env, &fixture, flavour.into());
            p[Wire::ZPermShift] = &p[Wire::ZPermShift] + &Fr::one(&env);
            let actual = slots(&env, &p, &rp, &pow);
            let expected = fixture.bb_values.words("sumcheck.subrelations");
            for k in 0..NUMBER_OF_SUBRELATIONS {
                let changed = actual[k].to_bytes() != expected[k];
                assert_eq!(changed, k < 2, "{flavour:?} slot {k}");
            }
            let alphas = alphas(&env, &fixture.bb_values);
            assert_ne!(
                accumulate_relation_evaluations(&env, &p, &rp, &alphas, pow).to_bytes(),
                fixture.bb_values.word("sumcheck.grandHonkRelationSum"),
                "{flavour:?}"
            );
        }
    }

    #[test]
    fn nonzero_initial_z_perm_is_rejected_by_slot_2() {
        let env = Env::default();
        let (rp, pow, alphas) = hand_inputs(&env);
        // gamma = 0 makes both grand products zero, so slot 0 stays zero.
        for (z_perm, slot_2, sum) in [(7, 105, 315), (0, 0, 0)] {
            let mut p = Fr::zero_array::<NUMBER_OF_ENTITIES>(&env);
            p[Wire::LagrangeFirst] = Fr::from_u64(&env, 3);
            p[Wire::ZPerm] = Fr::from_u64(&env, z_perm);
            let mut expected = Fr::zero_array::<NUMBER_OF_SUBRELATIONS>(&env);
            expected[2] = Fr::from_u64(&env, slot_2);
            assert_eq!(slots(&env, &p, &rp, &pow), expected, "z_perm {z_perm}");
            assert_eq!(
                accumulate_relation_evaluations(&env, &p, &rp, &alphas, pow.clone()),
                Fr::from_u64(&env, sum),
                "z_perm {z_perm}"
            );
        }
    }

    #[test]
    fn non_boolean_read_tag_is_rejected_by_slot_5() {
        let env = Env::default();
        let (rp, pow, alphas) = hand_inputs(&env);
        let rp = RelationParameters {
            gamma: Fr::one(&env),
            ..rp
        };
        // With q_lookup = 0, lookup_term = table_term = 1 and inverse = tag keep slots 3 and 4 at zero.
        for (tag, slot_5, sum) in [(3, 30, 180), (1, 0, 0), (0, 0, 0)] {
            let mut p = Fr::zero_array::<NUMBER_OF_ENTITIES>(&env);
            p[Wire::LookupReadTags] = Fr::from_u64(&env, tag);
            p[Wire::LookupInverses] = Fr::from_u64(&env, tag);
            let mut expected = Fr::zero_array::<NUMBER_OF_SUBRELATIONS>(&env);
            expected[5] = Fr::from_u64(&env, slot_5);
            assert_eq!(slots(&env, &p, &rp, &pow), expected, "tag {tag}");
            assert_eq!(
                accumulate_relation_evaluations(&env, &p, &rp, &alphas, pow.clone()),
                Fr::from_u64(&env, sum),
                "tag {tag}"
            );
        }
    }

    #[test]
    fn non_boolean_ram_access_is_rejected_by_slot_14() {
        let env = Env::default();
        let (rp, pow, alphas) = hand_inputs(&env);
        // eta = 0 and the other wires zero give access_type = w4: slot 14 = w4·(w4 − 1)·3·(7·5).
        for (w4, slot_14, sum) in [(2, 210, 3150), (1, 0, 0), (0, 0, 0)] {
            let mut p = Fr::zero_array::<NUMBER_OF_ENTITIES>(&env);
            p[Wire::Qo] = Fr::from_u64(&env, 3);
            p[Wire::QMemory] = Fr::from_u64(&env, 7);
            p[Wire::W4] = Fr::from_u64(&env, w4);
            let mut expected = Fr::zero_array::<NUMBER_OF_SUBRELATIONS>(&env);
            expected[14] = Fr::from_u64(&env, slot_14);
            assert_eq!(slots(&env, &p, &rp, &pow), expected, "w4 {w4}");
            assert_eq!(
                accumulate_relation_evaluations(&env, &p, &rp, &alphas, pow.clone()),
                Fr::from_u64(&env, sum),
                "w4 {w4}"
            );
        }
    }

    #[test]
    fn pow_scales_rom_logup_slot_20_but_not_slot_21() {
        let env = Env::default();
        let (rp, pow, alphas) = hand_inputs(&env);
        let rp = RelationParameters {
            rom_logup_gamma: Fr::one(&env),
            ..rp
        };
        // q_logup_read = q4, denom = 1: slot 20 = q4·(w4 − 1)·(7·5), slot 21 = q4·w4·7.
        for (q4, w4, slot_20, slot_21, sum) in
            [(1, 1, 0, 7, 154), (1, 2, 35, 14, 1043), (0, 2, 0, 0, 0)]
        {
            let mut p = Fr::zero_array::<NUMBER_OF_ENTITIES>(&env);
            p[Wire::Q4] = Fr::from_u64(&env, q4);
            p[Wire::QMemory] = Fr::from_u64(&env, 7);
            p[Wire::W4] = Fr::from_u64(&env, w4);
            let mut expected = Fr::zero_array::<NUMBER_OF_SUBRELATIONS>(&env);
            expected[20] = Fr::from_u64(&env, slot_20);
            expected[21] = Fr::from_u64(&env, slot_21);
            assert_eq!(slots(&env, &p, &rp, &pow), expected, "q4 {q4} w4 {w4}");
            assert_eq!(
                accumulate_relation_evaluations(&env, &p, &rp, &alphas, pow.clone()),
                Fr::from_u64(&env, sum),
                "q4 {q4} w4 {w4}"
            );
        }
    }
}
