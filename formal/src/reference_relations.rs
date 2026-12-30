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
pub const NUMBER_OF_ENTITIES: usize = 41;

/// A field element: a value below r. Every constructor keeps it below r.
///
/// No `Debug` or `PartialEq`: their crypto-bigint impls call `core::fmt` and `subtle`, which
/// Aeneas cannot translate. Compare the `U256` values instead.
#[derive(Clone)]
pub struct Zr(pub U256);

impl Zr {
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
