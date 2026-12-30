//! The 31 subrelations of the final sumcheck check.
//!
//! bb scales every subrelation by its gate selector and by the pow separator, then takes
//! the sum weighted by powers of alpha. Here a function per relation returns the weighted
//! sum of its subrelations without the factors they share, and
//! [`accumulate_relation_evaluations`] applies each shared factor once.

use crate::field::{Element, Fr, Sum};
use crate::types::{RelationParameters, Wire, NUMBER_OF_ALPHAS, NUMBER_OF_ENTITIES};

type Evaluations = [Fr; NUMBER_OF_ENTITIES];

/// The powers of alpha. Subrelation 0 has weight 1 and no entry.
type Alphas = [Fr; NUMBER_OF_ALPHAS];

/// The weight of `subrelation`, which must be at least 1.
#[inline(always)]
fn alpha(alphas: &Alphas, subrelation: usize) -> &Fr {
    &alphas[subrelation - 1]
}

/// The evaluation of `wire`.
#[inline(always)]
fn at(p: &Evaluations, wire: Wire) -> &Fr {
    &p[wire.index()]
}

/// A copy of the evaluation of `wire`, for an operand of [`Fr::dot`].
#[inline(always)]
fn get(p: &Evaluations, wire: Wire) -> Fr {
    p[wire.index()].clone()
}

const TWO: Fr = Fr::from_u64_const(2);
const THREE: Fr = Fr::from_u64_const(3);
/// `-b` of the Grumpkin curve `y^2 = x^3 + b`.
const B_NEG: Fr = Fr::from_u64_const(17);
/// `-1/2`.
const NEG_HALF: Fr =
    Fr::from_be_hex(b"183227397098d014dc2822db40c0ac2e9419f4243cdcb848a1f0fac9f8000000");
/// `2^68`.
const LIMB_SIZE: Fr =
    Fr::from_be_hex(b"0000000000000000000000000000000000000000000000100000000000000000");
/// `2^14`, `2^28`, `2^42` and `2^56`.
const SUBLIMB_SHIFTS: [Fr; 4] = [
    Fr::from_u64_const(1 << 14),
    Fr::from_u64_const(1 << 28),
    Fr::from_u64_const(1 << 42),
    Fr::from_u64_const(1 << 56),
];

/// Diagonal of the Poseidon2 internal-round matrix. The original Poseidon uses other round
/// matrices.
// bb v6.1.0: relations/poseidon2_internal_relation.hpp
const POSEIDON2_INTERNAL_DIAGONAL: [Fr; 4] = [
    Fr::from_be_hex(b"10dc6e9c006ea38b04b1e03b4bd9490c0d03f98929ca1d7fb56821fd19d3b6e7"),
    Fr::from_be_hex(b"0c28145b6a44df3e0149b3d0a30b3bb599df9756d4dd9b84a86b38cfb45a740b"),
    Fr::from_be_hex(b"00544b8338791518b2c7645a50392798b21f75bb60e3596170067d00141cac15"),
    Fr::from_be_hex(b"222c01175718386f2e2e82eb122789e352e105a3b8fa852613bc534433ee428b"),
];

/// Subrelations 6 and 7, without the factor `q_arith`.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateArithmeticRelation
fn arithmetic_relation(p: &Evaluations, alphas: &Alphas) -> Fr {
    let q_arith = at(p, Wire::QArith);
    let qm = at(p, Wire::Qm);
    let wl = at(p, Wire::Wl);
    let wr = at(p, Wire::Wr);
    let w4 = at(p, Wire::W4);
    let q_arith_minus_1 = q_arith - Fr::ONE;

    let product = qm * wr * wl;
    let product_factor = q_arith.sub_lazy(&THREE) * NEG_HALF;
    let gate = Fr::dot(
        [
            product,
            get(p, Wire::Ql),
            get(p, Wire::Qr),
            get(p, Wire::Qo),
            get(p, Wire::Q4),
            q_arith_minus_1.clone(),
        ],
        [
            product_factor,
            wl.clone(),
            wr.clone(),
            get(p, Wire::Wo),
            w4.clone(),
            get(p, Wire::W4Shift),
        ],
    ) + at(p, Wire::Qc);

    let carry_gate =
        (wl + w4 - at(p, Wire::WlShift)).add_lazy(qm) * (q_arith_minus_1 * q_arith.sub_lazy(&TWO));
    Fr::mul_add(alpha(alphas, 6), &gate, alpha(alphas, 7), &carry_gate)
}

/// `column * beta + wire`, a factor of a permutation grand product.
#[inline(always)]
fn permutation_factor(column: &Fr, beta: &Fr, wire: &Fr) -> Sum {
    (column * beta).add_lazy(wire)
}

/// The grand product over the four wires, each shifted by `gamma`, with `columns` scaled by
/// `beta`.
#[inline(always)]
fn grand_product(p: &Evaluations, beta: &Fr, wires: &[Fr; 4], columns: &[Wire; 4]) -> Fr {
    (permutation_factor(at(p, columns[0]), beta, &wires[0])
        * permutation_factor(at(p, columns[1]), beta, &wires[1]))
        * (permutation_factor(at(p, columns[2]), beta, &wires[2])
            * permutation_factor(at(p, columns[3]), beta, &wires[3]))
}

/// Subrelations 0 to 2.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulatePermutationRelation
fn permutation_relation(p: &Evaluations, rp: &RelationParameters, alphas: &Alphas) -> Fr {
    let wires = [
        at(p, Wire::Wl) + &rp.gamma,
        at(p, Wire::Wr) + &rp.gamma,
        at(p, Wire::Wo) + &rp.gamma,
        at(p, Wire::W4) + &rp.gamma,
    ];
    let numerator = grand_product(
        p,
        &rp.beta,
        &wires,
        &[Wire::Id1, Wire::Id2, Wire::Id3, Wire::Id4],
    );
    let denominator = grand_product(
        p,
        &rp.beta,
        &wires,
        &[Wire::Sigma1, Wire::Sigma2, Wire::Sigma3, Wire::Sigma4],
    );

    let z_perm = at(p, Wire::ZPerm);
    let z_perm_shift = at(p, Wire::ZPermShift);
    let lagrange_first = at(p, Wire::LagrangeFirst);
    let lagrange_last = at(p, Wire::LagrangeLast);
    let grand_product_identity = Fr::mul_sub(
        &(z_perm + lagrange_first),
        &numerator,
        &denominator,
        &(z_perm_shift + lagrange_last * &rp.public_inputs_delta),
    );
    grand_product_identity
        + Fr::mul_add(
            alpha(alphas, 1),
            &(lagrange_last * z_perm_shift),
            alpha(alphas, 2),
            &(lagrange_first * z_perm),
        )
}

/// Subrelations 3 and 5, then subrelation 4, which is not scaled by the pow separator.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateLogDerivativeLookupRelation
fn lookup_relation(p: &Evaluations, rp: &RelationParameters, alphas: &Alphas) -> (Fr, Fr) {
    let beta = &rp.beta;
    let beta_sqr = beta.square();
    let beta_cube = &beta_sqr * beta;
    let table_term = Fr::dot(
        [
            get(p, Wire::Table2),
            get(p, Wire::Table3),
            get(p, Wire::Table4),
        ],
        [beta.clone(), beta_sqr.clone(), beta_cube.clone()],
    ) + at(p, Wire::Table1)
        + &rp.gamma;

    let derived_entry_2 = at(p, Wire::Wr) + at(p, Wire::Qm) * at(p, Wire::WrShift);
    let derived_entry_3 = at(p, Wire::Wo) + at(p, Wire::Qc) * at(p, Wire::WoShift);
    let lookup_term = Fr::dot(
        [
            get(p, Wire::Qr),
            derived_entry_2,
            derived_entry_3,
            get(p, Wire::Qo),
        ],
        [get(p, Wire::WlShift), beta.clone(), beta_sqr, beta_cube],
    ) + at(p, Wire::Wl)
        + &rp.gamma;

    let inverses = at(p, Wire::LookupInverses);
    let read_tag = at(p, Wire::LookupReadTags);
    let q_lookup = at(p, Wire::QLookup);
    // Minus inverse_exists_xor = read_tag + q_lookup - read_tag * q_lookup.
    let inverse_identity = Fr::mul_add(&(&lookup_term * &table_term), inverses, read_tag, q_lookup)
        - (read_tag + q_lookup);
    let read_tag_boolean = read_tag * read_tag.sub_lazy(&Fr::ONE);

    let read_counts = at(p, Wire::LookupReadCounts);
    let sum_identity = inverses * Fr::mul_sub(q_lookup, &table_term, &lookup_term, read_counts);
    (
        Fr::mul_add(
            alpha(alphas, 3),
            &inverse_identity,
            alpha(alphas, 5),
            &read_tag_boolean,
        ),
        sum_identity,
    )
}

/// `d (d - 1) (d - 2) (d - 3)` for `d = next - current`.
#[inline(always)]
fn range_check(current: &Fr, next: &Fr) -> Fr {
    let delta = next - current;
    // d(d - 1)(d - 2)(d - 3) = s(s + 2) for s = d(d - 3).
    let s = &delta * delta.sub_lazy(&THREE);
    &s * s.add_lazy(&TWO)
}

/// Subrelations 8 to 11, without the factor `q_range`.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateDeltaRangeRelation
fn delta_range_relation(p: &Evaluations, alphas: &Alphas) -> Fr {
    let wl = at(p, Wire::Wl);
    let wr = at(p, Wire::Wr);
    let wo = at(p, Wire::Wo);
    let w4 = at(p, Wire::W4);
    Fr::dot(
        [
            range_check(wl, wr),
            range_check(wr, wo),
            range_check(wo, w4),
            range_check(w4, at(p, Wire::WlShift)),
        ],
        [
            alpha(alphas, 8).clone(),
            alpha(alphas, 9).clone(),
            alpha(alphas, 10).clone(),
            alpha(alphas, 11).clone(),
        ],
    )
}

/// Subrelations 12 and 13, without the factor `q_elliptic`.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateEllipticRelation
fn elliptic_relation(p: &Evaluations, alphas: &Alphas) -> Fr {
    let x1 = at(p, Wire::Wr);
    let y1 = at(p, Wire::Wo);
    let x2 = at(p, Wire::WlShift);
    let y2 = at(p, Wire::W4Shift);
    let x3 = at(p, Wire::WrShift);
    let y3 = at(p, Wire::WoShift);
    let q_sign = at(p, Wire::Ql);
    let q_double = at(p, Wire::Qm);

    let delta_x = x2 - x1;
    let y1_sq = y1.square();
    let x1_plus_x3 = x1 + x3;
    let y1_plus_y3 = y1 + y3;

    // (x1 + x2 + x3) dx^2 - y1^2 - y2^2 + 2 y1 y2 q_sign
    let y1_signed = y1 * q_sign;
    let x_add_id = Fr::mul_add(
        &(&x1_plus_x3 + x2),
        &delta_x.square(),
        y2,
        &(&y1_signed + &y1_signed - y2),
    ) - &y1_sq;
    // (y1 + y3) dx + (x3 - x1)(y2 q_sign - y1)
    let y_add_id = Fr::mul_add(&y1_plus_y3, &delta_x, &(x3 - x1), &(y2 * q_sign - y1));

    // (x3 + 2 x1) 4 y1^2 - 9 x1 (y1^2 + B_NEG)
    let y1_sq_2 = &y1_sq + &y1_sq;
    let x_double_id = Fr::mul_add_scaled::<1, -9, _, _>(
        &(x1_plus_x3 + x1),
        &(&y1_sq_2 + &y1_sq_2),
        x1,
        &(y1_sq + B_NEG),
    );
    // 3 x1^2 (x1 - x3) - 2 y1 (y1 + y3)
    let x1_sq = x1.square();
    let y_double_id =
        Fr::mul_add_scaled::<1, -2, _, _>(&(&x1_sq + &x1_sq + &x1_sq), &(x1 - x3), y1, &y1_plus_y3);

    let add_id = Fr::mul_add(alpha(alphas, 12), &x_add_id, alpha(alphas, 13), &y_add_id);
    let double_id = Fr::mul_add(
        alpha(alphas, 12),
        &x_double_id,
        alpha(alphas, 13),
        &y_double_id,
    );
    Fr::mul_add(&(Fr::ONE - q_double), &add_id, q_double, &double_id)
}

/// Subrelations 14 to 19, without the factor `q_memory`. `eta` holds `eta`, `eta^2` and
/// `eta^3`.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateMemoryRelation
fn memory_relation(p: &Evaluations, eta: &[Fr; 3], alphas: &Alphas) -> Fr {
    let wl = at(p, Wire::Wl);
    let wr = at(p, Wire::Wr);
    let wo = at(p, Wire::Wo);
    let w4 = at(p, Wire::W4);
    let wl_shift = at(p, Wire::WlShift);
    let wr_shift = at(p, Wire::WrShift);
    let wo_shift = at(p, Wire::WoShift);
    let w4_shift = at(p, Wire::W4Shift);
    let ql = at(p, Wire::Ql);
    let qr = at(p, Wire::Qr);
    let qo = at(p, Wire::Qo);

    let record_check =
        Fr::dot([wl.clone(), wr.clone(), wo.clone()], eta.clone()) + at(p, Wire::Qc) - w4;
    let index_delta = wl_shift - wl;
    let one_minus_index_delta = Fr::ONE - &index_delta;
    let index_is_monotonic = &index_delta * index_delta.sub_lazy(&Fr::ONE);
    let adjacent_values_match = &one_minus_index_delta * w4_shift.sub_lazy(w4);

    // access_type = -record_check, so access_type (access_type - 1) is this product.
    let access_check = &record_check * record_check.add_lazy(&Fr::ONE);
    let next_access_type = w4_shift
        - Fr::dot(
            [wl_shift.clone(), wr_shift.clone(), wo_shift.clone()],
            eta.clone(),
        );
    let next_access_is_boolean = &next_access_type * next_access_type.sub_lazy(&Fr::ONE);
    let next_access_reads =
        (&one_minus_index_delta * wo_shift.sub_lazy(wo)) * Fr::ONE.sub_lazy(&next_access_type);
    let timestamp_check = &one_minus_index_delta * wr_shift.sub_lazy(wr) - wo;

    // The factor ql: subrelations 15 and 16, and the ROM and timestamp parts of 14.
    let rom_consistency = Fr::mul_add(
        alpha(alphas, 15),
        &adjacent_values_match,
        alpha(alphas, 16),
        &index_is_monotonic,
    );
    let records = Fr::mul_add(
        &record_check,
        &(qr + at(p, Wire::Qm)),
        &timestamp_check,
        at(p, Wire::Q4),
    );
    let ql_part = Fr::mul_add(qr, &rom_consistency, alpha(alphas, 14), &records);
    // The factor qo: subrelations 17 to 19, and the access check of 14.
    let qo_part = Fr::dot(
        [
            alpha(alphas, 14).clone(),
            alpha(alphas, 17).clone(),
            alpha(alphas, 18).clone(),
            alpha(alphas, 19).clone(),
        ],
        [
            access_check,
            next_access_reads,
            index_is_monotonic,
            next_access_is_boolean,
        ],
    );
    Fr::mul_add(ql, &ql_part, qo, &qo_part)
}

/// Subrelations 20 and 21, without their weights and without the factor `q_memory`. The
/// second is not scaled by the pow separator. `eta` holds `eta`, `eta^2` and `eta^3`.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateRomLogupRelation
fn rom_logup_relation(p: &Evaluations, rp: &RelationParameters, eta: &[Fr; 3]) -> (Fr, Fr) {
    let w4 = at(p, Wire::W4);
    let qr = at(p, Wire::Qr);
    let q4 = at(p, Wire::Q4);

    let denominator = Fr::mul_add(at(p, Wire::Wr), &eta[0], at(p, Wire::Qc), &eta[1])
        + at(p, Wire::Wl)
        + &rp.rom_logup_gamma;
    let one_minus_ql = Fr::ONE - at(p, Wire::Ql);
    let inverse_identity =
        (&one_minus_ql * qr.add_lazy(q4)) * (w4 * denominator).sub_lazy(&Fr::ONE);
    let sum_identity = (one_minus_ql * w4) * q4.sub_lazy(&(qr * at(p, Wire::Wo)));
    (inverse_identity, sum_identity)
}

/// Subrelation 22, without its weight and without the factor `q_nnf`.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateNnfRelation
fn nnf_relation(p: &Evaluations) -> Fr {
    let wl = at(p, Wire::Wl);
    let wr = at(p, Wire::Wr);
    let wo = at(p, Wire::Wo);
    let w4 = at(p, Wire::W4);
    let wl_shift = at(p, Wire::WlShift);
    let wr_shift = at(p, Wire::WrShift);
    let wo_shift = at(p, Wire::WoShift);
    let w4_shift = at(p, Wire::W4Shift);
    let qo = at(p, Wire::Qo);
    let q4 = at(p, Wire::Q4);
    let qm = at(p, Wire::Qm);

    let cross_product = Fr::mul_add(wl, wr_shift, wl_shift, wr);
    let gate_2 =
        Fr::mul_add(wl, w4, wr, wo).sub_lazy(wo_shift) * LIMB_SIZE - w4_shift + &cross_product;
    let limb_subproduct = Fr::mul_add(&cross_product, &LIMB_SIZE, wl_shift, wr_shift);
    let gate_1 = &limb_subproduct - (wo + w4);
    let gate_3 = limb_subproduct + w4 - (wo_shift + w4_shift);
    let field_identity = Fr::dot(
        [gate_1, gate_2, gate_3],
        [qo.clone(), q4.clone(), qm.clone()],
    );

    let limb_accumulator_1 = Fr::dot(
        [wr.clone(), wo.clone(), wl_shift.clone(), wr_shift.clone()],
        SUBLIMB_SHIFTS,
    ) + wl
        - w4;
    let limb_accumulator_2 = Fr::dot(
        [
            w4.clone(),
            wl_shift.clone(),
            wr_shift.clone(),
            wo_shift.clone(),
        ],
        SUBLIMB_SHIFTS,
    ) + wo
        - w4_shift;
    let limb_identity = Fr::mul_add(&limb_accumulator_1, q4, &limb_accumulator_2, qm);

    Fr::mul_add(at(p, Wire::Qr), &field_identity, qo, &limb_identity)
}

/// `(p[wire] + p[constant])^5`, the S-box of a Poseidon2 round.
#[inline(always)]
fn sbox(p: &Evaluations, wire: Wire, constant: Wire) -> Fr {
    (at(p, wire) + at(p, constant)).pow(5)
}

/// Subrelations 23 to 26, without the factor `q_poseidon2_external`. The shifted wires hold
/// the state after the round.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulatePoseidonExternalRelation
fn poseidon_external_relation(p: &Evaluations, alphas: &Alphas) -> Fr {
    let u1 = sbox(p, Wire::Wl, Wire::Ql);
    let u2 = sbox(p, Wire::Wr, Wire::Qr);
    let u3 = sbox(p, Wire::Wo, Wire::Qo);
    let u4 = sbox(p, Wire::W4, Wire::Q4);

    let t0 = &u1 + &u2;
    let t1 = &u3 + &u4;
    let t2 = &u2 + &u2 + &t1;
    let t3 = &u4 + &u4 + &t0;
    let t1_2 = &t1 + &t1;
    let v4 = &t1_2 + &t1_2 + &t3;
    let t0_2 = &t0 + &t0;
    let v2 = &t0_2 + &t0_2 + &t2;
    let v1 = t3 + &v2;
    let v3 = t2 + &v4;

    Fr::dot(
        [
            v1 - at(p, Wire::WlShift),
            v2 - at(p, Wire::WrShift),
            v3 - at(p, Wire::WoShift),
            v4 - at(p, Wire::W4Shift),
        ],
        [
            alpha(alphas, 23).clone(),
            alpha(alphas, 24).clone(),
            alpha(alphas, 25).clone(),
            alpha(alphas, 26).clone(),
        ],
    )
}

/// Subrelations 27 to 30, without the factor `q_poseidon2_internal`. The shifted wires hold
/// the state after the round.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulatePoseidonInternalRelation
fn poseidon_internal_relation(p: &Evaluations, alphas: &Alphas) -> Fr {
    let u1 = sbox(p, Wire::Wl, Wire::Ql);
    let u2 = at(p, Wire::Wr);
    let u3 = at(p, Wire::Wo);
    let u4 = at(p, Wire::W4);
    let sum = &u1 + u2 + u3 + u4;
    let d = &POSEIDON2_INTERNAL_DIAGONAL;
    Fr::dot(
        [
            &u1 * &d[0] + &sum - at(p, Wire::WlShift),
            u2 * &d[1] + &sum - at(p, Wire::WrShift),
            u3 * &d[2] + &sum - at(p, Wire::WoShift),
            u4 * &d[3] + &sum - at(p, Wire::W4Shift),
        ],
        [
            alpha(alphas, 27).clone(),
            alpha(alphas, 28).clone(),
            alpha(alphas, 29).clone(),
            alpha(alphas, 30).clone(),
        ],
    )
}

/// The sum of the 31 subrelations, weighted by 1 and the powers of alpha in `alphas`.
/// Every subrelation but 4 and 21 is scaled by `pow_partial_eval`.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateRelationEvaluations, scaleAndBatchSubrelations
pub fn accumulate_relation_evaluations(
    p: &Evaluations,
    rp: &RelationParameters,
    alphas: &Alphas,
    pow_partial_eval: &Fr,
) -> Fr {
    let eta_two = rp.eta.square();
    let eta_three = &eta_two * &rp.eta;
    let eta = [rp.eta.clone(), eta_two, eta_three];

    let (lookup, lookup_sum) = lookup_relation(p, rp, alphas);
    let (rom_logup, rom_logup_sum) = rom_logup_relation(p, rp, &eta);
    let memory = memory_relation(p, &eta, alphas) + alpha(alphas, 20) * rom_logup;
    let gated = Fr::dot(
        [
            get(p, Wire::QArith),
            get(p, Wire::QRange),
            get(p, Wire::QElliptic),
            get(p, Wire::QMemory),
            at(p, Wire::QNnf) * alpha(alphas, 22),
            get(p, Wire::QPoseidon2External),
            get(p, Wire::QPoseidon2Internal),
        ],
        [
            arithmetic_relation(p, alphas),
            delta_range_relation(p, alphas),
            elliptic_relation(p, alphas),
            memory,
            nnf_relation(p),
            poseidon_external_relation(p, alphas),
            poseidon_internal_relation(p, alphas),
        ],
    );
    let scaled = gated + permutation_relation(p, rp, alphas) + lookup;
    // Subrelations 4 and 21 are linearly dependent: the prover sums them over the trace.
    Fr::dot(
        [
            scaled,
            alpha(alphas, 4).clone(),
            alpha(alphas, 21) * at(p, Wire::QMemory),
        ],
        [pow_partial_eval.clone(), lookup_sum, rom_logup_sum],
    )
}
