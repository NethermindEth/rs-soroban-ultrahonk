//! Reference relations: develop's (f5b60dd, 0.2.0-beta.1) `relations.rs`, with every field
//! operation done by crypto-bigint on canonical values.
//!
//! The transcription keeps develop's functions, statement order and slot numbers. `while` loops
//! stand for develop's `for` loops and its `fold` over an iterator, there is no `Env`, and
//! develop's `Fr` is [`Zr`], a value below r with crypto-bigint operators. The name differs
//! because Aeneas names operator impls by type name, and `Fr` clashes with the core's. Each
//! other change is marked `// differs:`.

use crate::reference::{add_mod, mul_mod, sub_mod};
use core::ops::{Add, Mul, Sub};
use crypto_bigint::U256;

pub const NUMBER_OF_SUBRELATIONS: usize = 31;
pub const NUMBER_OF_ALPHAS: usize = 30;
pub const NUMBER_OF_ENTITIES: usize = 41;

/// A field element: a value below r. Every constructor keeps it below r.
///
/// No `Debug` or `PartialEq`: their crypto-bigint impls call `core::fmt` and `subtle`, which
/// Aeneas cannot translate. Compare the `U256` values instead.
#[derive(Clone)]
pub struct Zr(pub U256);

impl Zr {
    pub fn zero() -> Self {
        Self(U256::from_words([0, 0, 0, 0]))
    }

    pub fn zero_array<const N: usize>() -> [Self; N] {
        core::array::repeat(Self::zero())
    }

    pub fn one() -> Self {
        Self(U256::from_words([1, 0, 0, 0]))
    }

    pub fn from_u64(x: u64) -> Self {
        Self(U256::from_words([x, 0, 0, 0]))
    }

    // differs: this constant and the next four are 64-bit words, least significant first, for
    // develop's big-endian bytes.
    /// `(r - 1) / 2`, that is `-1/2`. develop `Fr::neg_half`.
    pub fn neg_half() -> Self {
        Self(U256::from_words([
            0xa1f0_fac9_f800_0000,
            0x9419_f424_3cdc_b848,
            0xdc28_22db_40c0_ac2e,
            0x1832_2739_7098_d014,
        ]))
    }

    /// `r - 1`. develop `Fr::minus_one`.
    pub fn minus_one() -> Self {
        Self(U256::from_words([
            0x43e1_f593_f000_0000,
            0x2833_e848_79b9_7091,
            0xb850_45b6_8181_585d,
            0x3064_4e72_e131_a029,
        ]))
    }

    /// `r - 2`. develop `Fr::minus_two`.
    pub fn minus_two() -> Self {
        Self(U256::from_words([
            0x43e1_f593_efff_ffff,
            0x2833_e848_79b9_7091,
            0xb850_45b6_8181_585d,
            0x3064_4e72_e131_a029,
        ]))
    }

    /// `r - 3`. develop `Fr::minus_three`.
    pub fn minus_three() -> Self {
        Self(U256::from_words([
            0x43e1_f593_efff_fffe,
            0x2833_e848_79b9_7091,
            0xb850_45b6_8181_585d,
            0x3064_4e72_e131_a029,
        ]))
    }

    /// develop `Fr::internal_matrix_diagonal`.
    pub fn internal_matrix_diagonal() -> [Self; 4] {
        [
            Self(U256::from_words([
                0xb568_21fd_19d3_b6e7,
                0x0d03_f989_29ca_1d7f,
                0x04b1_e03b_4bd9_490c,
                0x10dc_6e9c_006e_a38b,
            ])),
            Self(U256::from_words([
                0xa86b_38cf_b45a_740b,
                0x99df_9756_d4dd_9b84,
                0x0149_b3d0_a30b_3bb5,
                0x0c28_145b_6a44_df3e,
            ])),
            Self(U256::from_words([
                0x7006_7d00_141c_ac15,
                0xb21f_75bb_60e3_5961,
                0xb2c7_645a_5039_2798,
                0x0054_4b83_3879_1518,
            ])),
            Self(U256::from_words([
                0x13bc_5344_33ee_428b,
                0x52e1_05a3_b8fa_8526,
                0x2e2e_82eb_1227_89e3,
                0x222c_0117_5718_386f,
            ])),
        ]
    }

    /// develop `Fr::pow`.
    // differs: `exp` multiplications; develop asks the host.
    pub fn pow(&self, exp: u64) -> Self {
        let mut acc = Self::one();
        let mut i = 0;
        while i < exp {
            acc = Self(mul_mod(&acc.0, &self.0));
            i += 1;
        }
        acc
    }
}

/// Implements `$trait` for every owned and borrowed pair of [`Zr`], through `$f`.
macro_rules! binop {
    ($trait:ident, $method:ident, $f:ident) => {
        binop!(@impl $trait, $method, $f, Zr, Zr);
        binop!(@impl $trait, $method, $f, Zr, &Zr);
        binop!(@impl $trait, $method, $f, &Zr, Zr);
        binop!(@impl $trait, $method, $f, &Zr, &Zr);
    };
    (@impl $trait:ident, $method:ident, $f:ident, $lhs:ty, $rhs:ty) => {
        impl $trait<$rhs> for $lhs {
            type Output = Zr;

            fn $method(self, rhs: $rhs) -> Zr {
                Zr($f(&self.0, &rhs.0))
            }
        }
    };
}

binop!(Add, add, add_mod);
binop!(Sub, sub, sub_mod);
binop!(Mul, mul, mul_mod);

/// The values of every entity, in bb's entity order (develop `Wire` in `types.rs`).
pub type Evaluations = [Zr; NUMBER_OF_ENTITIES];

/// develop `Wire`, the positions in [`Evaluations`].
// differs: constants for the variants of an enum.
pub mod wire {
    pub const SIGMA1: usize = 0;
    pub const SIGMA2: usize = 1;
    pub const SIGMA3: usize = 2;
    pub const SIGMA4: usize = 3;
    pub const ID1: usize = 4;
    pub const ID2: usize = 5;
    pub const ID3: usize = 6;
    pub const ID4: usize = 7;
    pub const LAGRANGE_FIRST: usize = 8;
    pub const LAGRANGE_LAST: usize = 9;
    pub const Q_LOOKUP: usize = 10;
    pub const TABLE1: usize = 11;
    pub const TABLE2: usize = 12;
    pub const TABLE3: usize = 13;
    pub const TABLE4: usize = 14;
    pub const QM: usize = 15;
    pub const QR: usize = 16;
    pub const QO: usize = 17;
    pub const QC: usize = 18;
    pub const QL: usize = 19;
    pub const Q4: usize = 20;
    pub const Q_ARITH: usize = 21;
    pub const Q_RANGE: usize = 22;
    pub const Q_ELLIPTIC: usize = 23;
    pub const Q_MEMORY: usize = 24;
    pub const Q_NNF: usize = 25;
    pub const Q_POSEIDON2_EXTERNAL: usize = 26;
    pub const Q_POSEIDON2_INTERNAL: usize = 27;
    pub const WL: usize = 28;
    pub const WR: usize = 29;
    pub const WO: usize = 30;
    pub const W4: usize = 31;
    pub const Z_PERM: usize = 32;
    pub const LOOKUP_INVERSES: usize = 33;
    pub const LOOKUP_READ_COUNTS: usize = 34;
    pub const LOOKUP_READ_TAGS: usize = 35;
    pub const WL_SHIFT: usize = 36;
    pub const WR_SHIFT: usize = 37;
    pub const WO_SHIFT: usize = 38;
    pub const W4_SHIFT: usize = 39;
    pub const Z_PERM_SHIFT: usize = 40;
}

use wire::*;

pub struct RelationParameters {
    pub eta: Zr,
    pub rom_logup_gamma: Zr,
    pub beta: Zr,
    pub gamma: Zr,
    pub public_inputs_delta: Zr,
}

pub type Subrelations = [Zr; NUMBER_OF_SUBRELATIONS];

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateArithmeticRelation
pub fn accumulate_arithmetic_relation(p: &Evaluations, evals: &mut Subrelations, domain_sep: &Zr) {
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
pub fn accumulate_permutation_relation(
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
pub fn accumulate_log_derivative_lookup_relation(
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
pub fn accumulate_delta_range_relation(p: &Evaluations, evals: &mut Subrelations, domain_sep: &Zr) {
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

    let mut i = 0;
    while i < 4 {
        let mut acc = deltas[i].clone();
        let mut n = 0;
        while n < 3 {
            acc = acc * (&deltas[i] + &negs[n]);
            n += 1;
        }
        evals[8 + i] = acc * &q_range_dom;
        i += 1;
    }
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateEllipticRelation
pub fn accumulate_elliptic_relation(p: &Evaluations, evals: &mut Subrelations, domain_sep: &Zr) {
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

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateMemoryRelation
pub fn accumulate_memory_relation(
    p: &Evaluations,
    rp: &RelationParameters,
    evals: &mut Subrelations,
    domain_sep: &Zr,
) {
    let one = Zr::one();
    let minus_one = Zr::minus_one();

    let wl = &p[WL];
    let wr = &p[WR];
    let wo = &p[WO];
    let w4 = &p[W4];
    let wl_shift = &p[WL_SHIFT];
    let wr_shift = &p[WR_SHIFT];
    let wo_shift = &p[WO_SHIFT];
    let w4_shift = &p[W4_SHIFT];
    let ql = &p[QL];
    let qr = &p[QR];
    let qo = &p[QO];
    let q4 = &p[Q4];
    let qm = &p[QM];
    let qc = &p[QC];
    let q_memory = &p[Q_MEMORY];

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
pub fn accumulate_rom_logup_relation(
    p: &Evaluations,
    rp: &RelationParameters,
    evals: &mut Subrelations,
    domain_sep: &Zr,
) {
    let one = Zr::one();

    let wl = &p[WL];
    let wr = &p[WR];
    let wo = &p[WO];
    let w4 = &p[W4];
    let ql = &p[QL];
    let qr = &p[QR];
    let q4 = &p[Q4];
    let qc = &p[QC];
    let q_memory = &p[Q_MEMORY];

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
pub fn accumulate_nnf_relation(p: &Evaluations, evals: &mut Subrelations, domain_sep: &Zr) {
    // differs: `1 << 68` as 64-bit words, least significant first, for develop's `from_u128`.
    let limb_size = Zr(U256::from_words([0, 0x10, 0, 0]));
    let sublimb_shift = Zr::from_u64(1 << 14);

    let wl = &p[WL];
    let wr = &p[WR];
    let wo = &p[WO];
    let w4 = &p[W4];
    let wl_shift = &p[WL_SHIFT];
    let wr_shift = &p[WR_SHIFT];
    let wo_shift = &p[WO_SHIFT];
    let w4_shift = &p[W4_SHIFT];
    let qr = &p[QR];
    let qo = &p[QO];
    let q4 = &p[Q4];
    let qm = &p[QM];
    let q_nnf = &p[Q_NNF];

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
pub fn accumulate_poseidon_external_relation(
    p: &Evaluations,
    evals: &mut Subrelations,
    domain_sep: &Zr,
) {
    let wl = &p[WL];
    let ql = &p[QL];
    let wr = &p[WR];
    let qr = &p[QR];
    let wo = &p[WO];
    let qo = &p[QO];
    let w4 = &p[W4];
    let q4 = &p[Q4];
    let wl_shift = &p[WL_SHIFT];
    let wr_shift = &p[WR_SHIFT];
    let wo_shift = &p[WO_SHIFT];
    let w4_shift = &p[W4_SHIFT];
    let q_poseidon = &p[Q_POSEIDON2_EXTERNAL];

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
pub fn accumulate_poseidon_internal_relation(
    p: &Evaluations,
    evals: &mut Subrelations,
    domain_sep: &Zr,
    diag: &[Zr; 4],
) {
    let wl = &p[WL];
    let ql = &p[QL];
    let u1_int = (wl + ql).pow(5);
    let u2_int = &p[WR];
    let u3_int = &p[WO];
    let u4_int = &p[W4];
    let wl_shift = &p[WL_SHIFT];
    let wr_shift = &p[WR_SHIFT];
    let wo_shift = &p[WO_SHIFT];
    let w4_shift = &p[W4_SHIFT];
    let q_poseidon = &p[Q_POSEIDON2_INTERNAL];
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

/// develop's `fold` from `evaluations[0]`, over `evaluations[1..]` zipped with the 30
/// challenges.
// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, scaleAndBatchSubrelations
pub fn scale_and_batch_subrelations(
    evaluations: &Subrelations,
    subrelation_challenges: &[Zr; NUMBER_OF_ALPHAS],
) -> Zr {
    let mut acc = evaluations[0].clone();
    let mut i = 0;
    while i < NUMBER_OF_ALPHAS {
        acc = acc + &evaluations[i + 1] * &subrelation_challenges[i];
        i += 1;
    }
    acc
}

// bb v6.1.0: honk_contract.hpp and honk_zk_contract.hpp, accumulateRelationEvaluations
pub fn accumulate_relation_evaluations(
    purported_evaluations: &Evaluations,
    rp: &RelationParameters,
    alphas: &[Zr; NUMBER_OF_ALPHAS],
    pow_partial_eval: Zr,
) -> Zr {
    let mut evaluations = Zr::zero_array::<NUMBER_OF_SUBRELATIONS>();
    let domain_sep = &pow_partial_eval;
    let poseidon_internal_diag = Zr::internal_matrix_diagonal();

    accumulate_arithmetic_relation(purported_evaluations, &mut evaluations, domain_sep);
    accumulate_permutation_relation(purported_evaluations, rp, &mut evaluations, domain_sep);
    accumulate_log_derivative_lookup_relation(
        purported_evaluations,
        rp,
        &mut evaluations,
        domain_sep,
    );
    accumulate_delta_range_relation(purported_evaluations, &mut evaluations, domain_sep);
    accumulate_elliptic_relation(purported_evaluations, &mut evaluations, domain_sep);
    accumulate_memory_relation(purported_evaluations, rp, &mut evaluations, domain_sep);
    accumulate_rom_logup_relation(purported_evaluations, rp, &mut evaluations, domain_sep);
    accumulate_nnf_relation(purported_evaluations, &mut evaluations, domain_sep);
    accumulate_poseidon_external_relation(purported_evaluations, &mut evaluations, domain_sep);
    accumulate_poseidon_internal_relation(
        purported_evaluations,
        &mut evaluations,
        domain_sep,
        &poseidon_internal_diag,
    );

    scale_and_batch_subrelations(&evaluations, alphas)
}
