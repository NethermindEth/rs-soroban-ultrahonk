//! BN254 scalar-field arithmetic in Montgomery form (`R = 2^261`) on nine
//! little-endian 29-bit limbs held in `u32`.
//!
//! Three operand classes appear in the contracts below. `r` is the modulus.
//!
//! - **Reduced**: every limb below `2^29`, value below `2r`. A field element has at most
//!   two reduced forms; [`canonical`] picks the one below `r`.
//! - **Sum** ([`add_lazy`]): every limb below `2^30`, value below `4r`.
//! - **Difference** ([`sub_lazy`]): every limb below `3 * 2^29`, value below `6r`.
//!
//! Unless its doc says otherwise, a function takes and returns reduced values. The last
//! two classes are for direct use as a factor of a product.
//!
//! The products run column by column. Column `k` adds every `a_i * b_(k-i)` and every
//! `q_i * r_(k-i)` to the carry of column `k - 1` in one `u64`. Wrapping operations avoid
//! the overflow checks of the release profile; each bound is stated at the site.
//!
//! This file uses no other item of the crate.

/// Little-endian 29-bit limbs.
pub(crate) type Limbs = [u32; 9];

/// Uncarried columns of a double-width sum of products; column `k` has weight `2^(29k)`.
pub(crate) type Wide = [u64; 18];

const N: usize = 9;
const W: u32 = 29;
const MASK32: u32 = (1 << W) - 1;
const MASK: u64 = MASK32 as u64;

pub(crate) const ZERO: Limbs = [0; N];

/// The scalar modulus `r`.
pub(crate) const MODULUS: Limbs = [
    0x1000_0001,
    0x1f0f_ac9f,
    0x0e5c_2450,
    0x07d0_90f3,
    0x1585_d283,
    0x02db_40c0,
    0x00a6_e141,
    0x0e5c_2634,
    0x0030_644e,
];

/// `-r^-1 mod 2^29`.
const INV: u64 = 0x0fff_ffff;

/// `2^261 mod r`: the Montgomery form of 1.
pub(crate) const R: Limbs = [
    0x0fff_ff57,
    0x1ea7_0ab4,
    0x052c_068b,
    0x1750_4f49,
    0x0aa8_075b,
    0x1d42_40ce,
    0x11d5_4c07,
    0x052a_c7a8,
    0x000d_c836,
];

/// `2^522 mod r`: multiplies a canonical value into Montgomery form.
pub(crate) const R2: Limbs = [
    0x05b6_9bd4,
    0x0617_0a5a,
    0x020c_ddce,
    0x1db6_310b,
    0x0e54_d0ff,
    0x1cf8_55e3,
    0x1c15_e103,
    0x07d0_9161,
    0x000a_054a,
];

pub(crate) const TWO_R: Limbs = [
    0x0000_0002,
    0x1e1f_593f,
    0x1cb8_48a1,
    0x0fa1_21e6,
    0x0b0b_a506,
    0x05b6_8181,
    0x014d_c282,
    0x1cb8_4c68,
    0x0060_c89c,
];

/// `4r` with `2^29` moved down into each of the limbs 0 to 7, so that `4r - b` needs no
/// borrow for a reduced `b`: limbs 0 to 7 are in `[2^29 - 1, 2^30)` and limb 8 is at least
/// the top limb of `2r`.
const FOUR_R_SPREAD: Limbs = [
    0x2000_0004,
    0x3c3e_b27d,
    0x3970_9142,
    0x3f42_43cc,
    0x3617_4a0b,
    0x2b6d_0301,
    0x229b_8503,
    0x3970_98cf,
    0x00c1_9138,
];

const M0: u64 = MODULUS[0] as u64;
const M1: u64 = MODULUS[1] as u64;
const M2: u64 = MODULUS[2] as u64;
const M3: u64 = MODULUS[3] as u64;
const M4: u64 = MODULUS[4] as u64;
const M5: u64 = MODULUS[5] as u64;
const M6: u64 = MODULUS[6] as u64;
const M7: u64 = MODULUS[7] as u64;
const M8: u64 = MODULUS[8] as u64;

/// Limbs of `w[0] + w[1] * 2^64 + w[2] * 2^128 + w[3] * 2^192`. No reduction.
#[inline(always)]
pub(crate) const fn from_words(w: &[u64; 4]) -> Limbs {
    let [w0, w1, w2, w3] = *w;
    [
        (w0 & MASK) as u32,
        ((w0 >> 29) & MASK) as u32,
        (((w0 >> 58) | (w1 << 6)) & MASK) as u32,
        ((w1 >> 23) & MASK) as u32,
        (((w1 >> 52) | (w2 << 12)) & MASK) as u32,
        ((w2 >> 17) & MASK) as u32,
        (((w2 >> 46) | (w3 << 18)) & MASK) as u32,
        ((w3 >> 11) & MASK) as u32,
        (w3 >> 40) as u32,
    ]
}

/// Little-endian 64-bit words. The limbs must be below `2^29` and the value below `2^256`.
#[inline(always)]
pub(crate) const fn to_words(a: &Limbs) -> [u64; 4] {
    let [a0, a1, a2, a3, a4, a5, a6, a7, a8] = widen(a);
    [
        a0 | (a1 << 29) | (a2 << 58),
        (a2 >> 6) | (a3 << 23) | (a4 << 52),
        (a4 >> 12) | (a5 << 17) | (a6 << 46),
        (a6 >> 18) | (a7 << 11) | (a8 << 40),
    ]
}

#[inline(always)]
const fn widen(a: &Limbs) -> [u64; N] {
    [
        a[0] as u64,
        a[1] as u64,
        a[2] as u64,
        a[3] as u64,
        a[4] as u64,
        a[5] as u64,
        a[6] as u64,
        a[7] as u64,
        a[8] as u64,
    ]
}

/// `acc + x * y mod 2^64`.
#[inline(always)]
const fn mac(acc: u64, x: u64, y: u64) -> u64 {
    acc.wrapping_add(x.wrapping_mul(y))
}

/// `acc + x * y + ... mod 2^64` over the listed `x y` pairs, added from left to right.
macro_rules! dot {
    ($acc:expr; $x:ident $y:ident) => {
        mac($acc, $x, $y)
    };
    ($acc:expr; $x:ident $y:ident, $($rest:ident)+ $(, $($tail:ident)+)*) => {
        dot!(mac($acc, $x, $y); $($rest)+ $(, $($tail)+)*)
    };
}

/// The multiple `q < 2^29` of `r` that clears the low 29 bits of column `t`, and the carry
/// `(t + q * r_0) / 2^29`. The sum must stay below `2^64`.
#[inline(always)]
const fn reduce_column(t: u64) -> (u64, u64) {
    let q = t.wrapping_mul(INV) & MASK;
    (q, mac(t, q, M0) >> W)
}

/// `(t mod 2^29, t / 2^29)`: an output limb and its carry.
#[inline(always)]
const fn split(t: u64) -> (u32, u64) {
    ((t & MASK) as u32, t >> W)
}

/// `a + b mod 2^261`, for limbs below `2^29`.
#[inline(always)]
pub(crate) const fn adc(a: &Limbs, b: &Limbs) -> Limbs {
    let mut s = [0u32; N];
    let mut carry = 0u32;
    let mut i = 0;
    while i < N {
        // At most 2 * (2^29 - 1) + 1.
        let t = a[i].wrapping_add(b[i]).wrapping_add(carry);
        s[i] = t & MASK32;
        carry = t >> W;
        i += 1;
    }
    s
}

/// `a - b mod 2^261` and the borrow out (0 or 1), for limbs below `2^29`.
#[inline(always)]
pub(crate) const fn sbb(a: &Limbs, b: &Limbs) -> (Limbs, u32) {
    let mut d = [0u32; N];
    let mut borrow = 0u32;
    let mut i = 0;
    while i < N {
        let t = a[i].wrapping_sub(b[i]).wrapping_sub(borrow);
        d[i] = t & MASK32;
        borrow = t >> 31;
        i += 1;
    }
    (d, borrow)
}

/// `a - m` when `a >= m`, otherwise `a`.
#[inline(always)]
pub(crate) const fn sub_if_ge(a: &Limbs, m: &Limbs) -> Limbs {
    let (d, borrow) = sbb(a, m);
    if borrow == 0 {
        d
    } else {
        *a
    }
}

/// True when `a < r`, for limbs below `2^29`.
#[inline(always)]
pub(crate) const fn is_canonical(a: &Limbs) -> bool {
    sbb(a, &MODULUS).1 == 1
}

/// The form below `r` of a reduced value.
#[inline(always)]
pub(crate) const fn canonical(a: &Limbs) -> Limbs {
    sub_if_ge(a, &MODULUS)
}

/// The value modulo `r`, below `r`. Takes limbs below `2^29` and any value below `2^256`.
#[inline(always)]
pub(crate) const fn reduce(a: &Limbs) -> Limbs {
    // k <= floor(a / r) <= 5, and a - k * r < 2r: with a8 = floor(a / 2^232),
    // a < (a8 + 1) * 2^232 and k > a8 / (MODULUS[8] + 1) - 1.
    let k = (a[8] / (MODULUS[8] + 1)) as i64;
    let mut d = [0u32; N];
    let mut carry = 0i64;
    let mut i = 0;
    while i < N {
        // Between -5 * 2^29 - 6 and 2^29: the arithmetic shift is a floor division.
        let t = (a[i] as i64)
            .wrapping_sub(k.wrapping_mul(MODULUS[i] as i64))
            .wrapping_add(carry);
        d[i] = t as u32 & MASK32;
        carry = t >> W;
        i += 1;
    }
    canonical(&d)
}

/// Field equality.
#[inline(always)]
pub(crate) const fn eq(a: &Limbs, b: &Limbs) -> bool {
    let (a, b) = (canonical(a), canonical(b));
    let mut acc = 0u32;
    let mut i = 0;
    while i < N {
        acc |= a[i] ^ b[i];
        i += 1;
    }
    acc == 0
}

/// True for both reduced forms of zero, `0` and `r`.
#[inline(always)]
pub(crate) const fn is_zero(a: &Limbs) -> bool {
    let (mut zero, mut r) = (0u32, 0u32);
    let mut i = 0;
    while i < N {
        zero |= a[i];
        r |= a[i] ^ MODULUS[i];
        i += 1;
    }
    (zero == 0) | (r == 0)
}

/// `a + b`.
#[inline(never)]
pub(crate) const fn add(a: &Limbs, b: &Limbs) -> Limbs {
    // The sum is below 4r < 2^261.
    sub_if_ge(&adc(a, b), &TWO_R)
}

/// `a - b`.
#[inline(never)]
pub(crate) const fn sub(a: &Limbs, b: &Limbs) -> Limbs {
    let (d, borrow) = sbb(a, b);
    let mask = 0u32.wrapping_sub(borrow);
    let mut m = [0u32; N];
    let mut i = 0;
    while i < N {
        m[i] = TWO_R[i] & mask;
        i += 1;
    }
    // d + 2r wraps past 2^261 exactly when the borrow was set; a - b + 2r is below 2r.
    adc(&d, &m)
}

/// `a + b` without a carry: a sum.
#[inline(always)]
pub(crate) const fn add_lazy(a: &Limbs, b: &Limbs) -> Limbs {
    let mut s = [0u32; N];
    let mut i = 0;
    while i < N {
        s[i] = a[i].wrapping_add(b[i]);
        i += 1;
    }
    s
}

/// `a - b + 4r` without a borrow: a difference.
#[inline(always)]
pub(crate) const fn sub_lazy(a: &Limbs, b: &Limbs) -> Limbs {
    let mut d = [0u32; N];
    let mut i = 0;
    while i < N {
        // FOUR_R_SPREAD[i] >= b[i], and a[i] + 2^30 < 3 * 2^29.
        d[i] = a[i].wrapping_add(FOUR_R_SPREAD[i].wrapping_sub(b[i]));
        i += 1;
    }
    d
}

/// `a * b * 2^-261 mod r`.
///
/// `a` and `b` are reduced, sums or differences, but not two differences.
#[inline(always)]
pub(crate) const fn mont_mul_inline(a: &Limbs, b: &Limbs) -> Limbs {
    // Limbs: a sum times a difference puts at most 9 * 2^30 * 3 * 2^29 = 54 * 2^58 in a
    // column. The nine products q_i * r_j add less than 9 * 2^58 and the carry is below
    // 2^35, so the column stays below 2^64.
    // Value: a * b <= 4r * 6r, and (24 r^2 + 2^261 * r) / 2^261 < 2r since 24r < 2^261.
    let [a0, a1, a2, a3, a4, a5, a6, a7, a8] = widen(a);
    let [b0, b1, b2, b3, b4, b5, b6, b7, b8] = widen(b);
    let t = a0.wrapping_mul(b0);
    let (q0, c) = reduce_column(t);
    let t = dot!(c; a0 b1, a1 b0, q0 M1);
    let (q1, c) = reduce_column(t);
    let t = dot!(c; a0 b2, a1 b1, a2 b0, q0 M2, q1 M1);
    let (q2, c) = reduce_column(t);
    let t = dot!(c; a0 b3, a1 b2, a2 b1, a3 b0, q0 M3, q1 M2, q2 M1);
    let (q3, c) = reduce_column(t);
    let t = dot!(c; a0 b4, a1 b3, a2 b2, a3 b1, a4 b0, q0 M4, q1 M3, q2 M2, q3 M1);
    let (q4, c) = reduce_column(t);
    let t = dot!(c;
        a0 b5, a1 b4, a2 b3, a3 b2, a4 b1, a5 b0, q0 M5, q1 M4, q2 M3, q3 M2, q4 M1);
    let (q5, c) = reduce_column(t);
    let t = dot!(c;
        a0 b6, a1 b5, a2 b4, a3 b3, a4 b2, a5 b1, a6 b0, q0 M6, q1 M5, q2 M4, q3 M3, q4 M2,
        q5 M1);
    let (q6, c) = reduce_column(t);
    let t = dot!(c;
        a0 b7, a1 b6, a2 b5, a3 b4, a4 b3, a5 b2, a6 b1, a7 b0, q0 M7, q1 M6, q2 M5, q3 M4,
        q4 M3, q5 M2, q6 M1);
    let (q7, c) = reduce_column(t);
    let t = dot!(c;
        a0 b8, a1 b7, a2 b6, a3 b5, a4 b4, a5 b3, a6 b2, a7 b1, a8 b0, q0 M8, q1 M7, q2 M6,
        q3 M5, q4 M4, q5 M3, q6 M2, q7 M1);
    let (q8, c) = reduce_column(t);
    let t = dot!(c;
        a1 b8, a2 b7, a3 b6, a4 b5, a5 b4, a6 b3, a7 b2, a8 b1, q1 M8, q2 M7, q3 M6, q4 M5,
        q5 M4, q6 M3, q7 M2, q8 M1);
    let (o0, c) = split(t);
    let t = dot!(c;
        a2 b8, a3 b7, a4 b6, a5 b5, a6 b4, a7 b3, a8 b2, q2 M8, q3 M7, q4 M6, q5 M5, q6 M4,
        q7 M3, q8 M2);
    let (o1, c) = split(t);
    let t = dot!(c;
        a3 b8, a4 b7, a5 b6, a6 b5, a7 b4, a8 b3, q3 M8, q4 M7, q5 M6, q6 M5, q7 M4, q8 M3);
    let (o2, c) = split(t);
    let t = dot!(c; a4 b8, a5 b7, a6 b6, a7 b5, a8 b4, q4 M8, q5 M7, q6 M6, q7 M5, q8 M4);
    let (o3, c) = split(t);
    let t = dot!(c; a5 b8, a6 b7, a7 b6, a8 b5, q5 M8, q6 M7, q7 M6, q8 M5);
    let (o4, c) = split(t);
    let t = dot!(c; a6 b8, a7 b7, a8 b6, q6 M8, q7 M7, q8 M6);
    let (o5, c) = split(t);
    let t = dot!(c; a7 b8, a8 b7, q7 M8, q8 M7);
    let (o6, c) = split(t);
    let t = dot!(c; a8 b8, q8 M8);
    let (o7, c) = split(t);
    [o0, o1, o2, o3, o4, o5, o6, o7, c as u32]
}

/// [`mont_mul_inline`] out of line.
#[inline(never)]
pub(crate) const fn mont_mul(a: &Limbs, b: &Limbs) -> Limbs {
    mont_mul_inline(a, b)
}

/// `a * a * 2^-261 mod r`. `a` is reduced or a sum.
#[inline(never)]
pub(crate) const fn mont_sqr(a: &Limbs) -> Limbs {
    // As `mont_mul_inline`, with each pair of equal products added once, doubled.
    let [a0, a1, a2, a3, a4, a5, a6, a7, a8] = widen(a);
    let d0 = a0 << 1;
    let d1 = a1 << 1;
    let d2 = a2 << 1;
    let d3 = a3 << 1;
    let d4 = a4 << 1;
    let d5 = a5 << 1;
    let d6 = a6 << 1;
    let d7 = a7 << 1;
    let t = a0.wrapping_mul(a0);
    let (q0, c) = reduce_column(t);
    let t = dot!(c; d0 a1, q0 M1);
    let (q1, c) = reduce_column(t);
    let t = dot!(c; d0 a2, a1 a1, q0 M2, q1 M1);
    let (q2, c) = reduce_column(t);
    let t = dot!(c; d0 a3, d1 a2, q0 M3, q1 M2, q2 M1);
    let (q3, c) = reduce_column(t);
    let t = dot!(c; d0 a4, d1 a3, a2 a2, q0 M4, q1 M3, q2 M2, q3 M1);
    let (q4, c) = reduce_column(t);
    let t = dot!(c; d0 a5, d1 a4, d2 a3, q0 M5, q1 M4, q2 M3, q3 M2, q4 M1);
    let (q5, c) = reduce_column(t);
    let t = dot!(c; d0 a6, d1 a5, d2 a4, a3 a3, q0 M6, q1 M5, q2 M4, q3 M3, q4 M2, q5 M1);
    let (q6, c) = reduce_column(t);
    let t = dot!(c;
        d0 a7, d1 a6, d2 a5, d3 a4, q0 M7, q1 M6, q2 M5, q3 M4, q4 M3, q5 M2, q6 M1);
    let (q7, c) = reduce_column(t);
    let t = dot!(c;
        d0 a8, d1 a7, d2 a6, d3 a5, a4 a4, q0 M8, q1 M7, q2 M6, q3 M5, q4 M4, q5 M3, q6 M2,
        q7 M1);
    let (q8, c) = reduce_column(t);
    let t = dot!(c;
        d1 a8, d2 a7, d3 a6, d4 a5, q1 M8, q2 M7, q3 M6, q4 M5, q5 M4, q6 M3, q7 M2, q8 M1);
    let (o0, c) = split(t);
    let t = dot!(c;
        d2 a8, d3 a7, d4 a6, a5 a5, q2 M8, q3 M7, q4 M6, q5 M5, q6 M4, q7 M3, q8 M2);
    let (o1, c) = split(t);
    let t = dot!(c; d3 a8, d4 a7, d5 a6, q3 M8, q4 M7, q5 M6, q6 M5, q7 M4, q8 M3);
    let (o2, c) = split(t);
    let t = dot!(c; d4 a8, d5 a7, a6 a6, q4 M8, q5 M7, q6 M6, q7 M5, q8 M4);
    let (o3, c) = split(t);
    let t = dot!(c; d5 a8, d6 a7, q5 M8, q6 M7, q7 M6, q8 M5);
    let (o4, c) = split(t);
    let t = dot!(c; d6 a8, a7 a7, q6 M8, q7 M7, q8 M6);
    let (o5, c) = split(t);
    let t = dot!(c; d7 a8, q7 M8, q8 M7);
    let (o6, c) = split(t);
    let t = dot!(c; a8 a8, q8 M8);
    let (o7, c) = split(t);
    [o0, o1, o2, o3, o4, o5, o6, o7, c as u32]
}

/// `(a * b + c * d) * 2^-261 mod r`.
///
/// `a` and `c` are reduced or [`scale`] results. `b` and `d` are reduced, sums or
/// differences. The integers must satisfy `a * b + c * d <= 168 r^2`.
#[inline(never)]
pub(crate) const fn mont_mul_add(a: &Limbs, b: &Limbs, c: &Limbs, d: &Limbs) -> Limbs {
    // Limbs: two products of a limb below 2^29 and one below 3 * 2^29 put at most
    // 54 * 2^58 in a column; with the reduction products and the carry, below 2^64.
    // Value: (168 r^2 + 2^261 * r) / 2^261 < 2r since 168r < 2^261.
    let [a0, a1, a2, a3, a4, a5, a6, a7, a8] = widen(a);
    let [b0, b1, b2, b3, b4, b5, b6, b7, b8] = widen(b);
    let [e0, e1, e2, e3, e4, e5, e6, e7, e8] = widen(c);
    let [d0, d1, d2, d3, d4, d5, d6, d7, d8] = widen(d);
    let t = dot!(a0.wrapping_mul(b0); e0 d0);
    let (q0, c) = reduce_column(t);
    let t = dot!(c; a0 b1, a1 b0, e0 d1, e1 d0, q0 M1);
    let (q1, c) = reduce_column(t);
    let t = dot!(c; a0 b2, a1 b1, a2 b0, e0 d2, e1 d1, e2 d0, q0 M2, q1 M1);
    let (q2, c) = reduce_column(t);
    let t = dot!(c;
        a0 b3, a1 b2, a2 b1, a3 b0, e0 d3, e1 d2, e2 d1, e3 d0, q0 M3, q1 M2, q2 M1);
    let (q3, c) = reduce_column(t);
    let t = dot!(c;
        a0 b4, a1 b3, a2 b2, a3 b1, a4 b0, e0 d4, e1 d3, e2 d2, e3 d1, e4 d0, q0 M4, q1 M3,
        q2 M2, q3 M1);
    let (q4, c) = reduce_column(t);
    let t = dot!(c;
        a0 b5, a1 b4, a2 b3, a3 b2, a4 b1, a5 b0, e0 d5, e1 d4, e2 d3, e3 d2, e4 d1, e5 d0,
        q0 M5, q1 M4, q2 M3, q3 M2, q4 M1);
    let (q5, c) = reduce_column(t);
    let t = dot!(c;
        a0 b6, a1 b5, a2 b4, a3 b3, a4 b2, a5 b1, a6 b0, e0 d6, e1 d5, e2 d4, e3 d3, e4 d2,
        e5 d1, e6 d0, q0 M6, q1 M5, q2 M4, q3 M3, q4 M2, q5 M1);
    let (q6, c) = reduce_column(t);
    let t = dot!(c;
        a0 b7, a1 b6, a2 b5, a3 b4, a4 b3, a5 b2, a6 b1, a7 b0, e0 d7, e1 d6, e2 d5, e3 d4,
        e4 d3, e5 d2, e6 d1, e7 d0, q0 M7, q1 M6, q2 M5, q3 M4, q4 M3, q5 M2, q6 M1);
    let (q7, c) = reduce_column(t);
    let t = dot!(c;
        a0 b8, a1 b7, a2 b6, a3 b5, a4 b4, a5 b3, a6 b2, a7 b1, a8 b0, e0 d8, e1 d7, e2 d6,
        e3 d5, e4 d4, e5 d3, e6 d2, e7 d1, e8 d0, q0 M8, q1 M7, q2 M6, q3 M5, q4 M4, q5 M3,
        q6 M2, q7 M1);
    let (q8, c) = reduce_column(t);
    let t = dot!(c;
        a1 b8, a2 b7, a3 b6, a4 b5, a5 b4, a6 b3, a7 b2, a8 b1, e1 d8, e2 d7, e3 d6, e4 d5,
        e5 d4, e6 d3, e7 d2, e8 d1, q1 M8, q2 M7, q3 M6, q4 M5, q5 M4, q6 M3, q7 M2, q8 M1);
    let (o0, c) = split(t);
    let t = dot!(c;
        a2 b8, a3 b7, a4 b6, a5 b5, a6 b4, a7 b3, a8 b2, e2 d8, e3 d7, e4 d6, e5 d5, e6 d4,
        e7 d3, e8 d2, q2 M8, q3 M7, q4 M6, q5 M5, q6 M4, q7 M3, q8 M2);
    let (o1, c) = split(t);
    let t = dot!(c;
        a3 b8, a4 b7, a5 b6, a6 b5, a7 b4, a8 b3, e3 d8, e4 d7, e5 d6, e6 d5, e7 d4, e8 d3,
        q3 M8, q4 M7, q5 M6, q6 M5, q7 M4, q8 M3);
    let (o2, c) = split(t);
    let t = dot!(c;
        a4 b8, a5 b7, a6 b6, a7 b5, a8 b4, e4 d8, e5 d7, e6 d6, e7 d5, e8 d4, q4 M8, q5 M7,
        q6 M6, q7 M5, q8 M4);
    let (o3, c) = split(t);
    let t = dot!(c;
        a5 b8, a6 b7, a7 b6, a8 b5, e5 d8, e6 d7, e7 d6, e8 d5, q5 M8, q6 M7, q7 M6, q8 M5);
    let (o4, c) = split(t);
    let t = dot!(c; a6 b8, a7 b7, a8 b6, e6 d8, e7 d7, e8 d6, q6 M8, q7 M7, q8 M6);
    let (o5, c) = split(t);
    let t = dot!(c; a7 b8, a8 b7, e7 d8, e8 d7, q7 M8, q8 M7);
    let (o6, c) = split(t);
    let t = dot!(c; a8 b8, e8 d8, q8 M8);
    let (o7, c) = split(t);
    [o0, o1, o2, o3, o4, o5, o6, o7, c as u32]
}

/// `s + a * b`, column by column. Every column of the result must stay below `2^64`: a
/// product of reduced operands adds at most `9 * (2^29 - 1)^2` to a column.
#[inline(always)]
pub(crate) const fn accumulate(s: &Wide, a: &Limbs, b: &Limbs) -> Wide {
    let [a0, a1, a2, a3, a4, a5, a6, a7, a8] = widen(a);
    let [b0, b1, b2, b3, b4, b5, b6, b7, b8] = widen(b);
    [
        dot!(s[0]; a0 b0),
        dot!(s[1]; a0 b1, a1 b0),
        dot!(s[2]; a0 b2, a1 b1, a2 b0),
        dot!(s[3]; a0 b3, a1 b2, a2 b1, a3 b0),
        dot!(s[4]; a0 b4, a1 b3, a2 b2, a3 b1, a4 b0),
        dot!(s[5]; a0 b5, a1 b4, a2 b3, a3 b2, a4 b1, a5 b0),
        dot!(s[6]; a0 b6, a1 b5, a2 b4, a3 b3, a4 b2, a5 b1, a6 b0),
        dot!(s[7]; a0 b7, a1 b6, a2 b5, a3 b4, a4 b3, a5 b2, a6 b1, a7 b0),
        dot!(s[8]; a0 b8, a1 b7, a2 b6, a3 b5, a4 b4, a5 b3, a6 b2, a7 b1, a8 b0),
        dot!(s[9]; a1 b8, a2 b7, a3 b6, a4 b5, a5 b4, a6 b3, a7 b2, a8 b1),
        dot!(s[10]; a2 b8, a3 b7, a4 b6, a5 b5, a6 b4, a7 b3, a8 b2),
        dot!(s[11]; a3 b8, a4 b7, a5 b6, a6 b5, a7 b4, a8 b3),
        dot!(s[12]; a4 b8, a5 b7, a6 b6, a7 b5, a8 b4),
        dot!(s[13]; a5 b8, a6 b7, a7 b6, a8 b5),
        dot!(s[14]; a6 b8, a7 b7, a8 b6),
        dot!(s[15]; a7 b8, a8 b7),
        dot!(s[16]; a8 b8),
        s[17],
    ]
}

/// Carries every column into the next, so that columns 0 to 16 are below `2^29`. Every
/// column must be below `2^64 - 2^35`, and the value below `2^557`.
#[inline(always)]
pub(crate) const fn carry(s: &Wide) -> Wide {
    let mut out = [0u64; 2 * N];
    let mut c = 0u64;
    let mut k = 0;
    while k < 2 * N - 1 {
        let t = s[k].wrapping_add(c);
        out[k] = t & MASK;
        c = t >> W;
        k += 1;
    }
    out[2 * N - 1] = s[2 * N - 1].wrapping_add(c);
    out
}

/// Terms of reduced operands that [`accumulate`] may add between two [`carry`] calls, and
/// before [`montgomery_reduce`].
pub(crate) const TERMS_PER_CARRY: usize = 6;

/// Most terms of reduced operands in one [`montgomery_reduce`].
pub(crate) const MAX_TERMS: usize = 42;

/// `s * 2^-261 mod r`.
///
/// `s` holds at most [`TERMS_PER_CARRY`] products of reduced operands on top of columns
/// below `2^29`, and at most [`MAX_TERMS`] such products in all.
#[inline(always)]
pub(crate) const fn montgomery_reduce(s: &Wide) -> Limbs {
    // Limbs: at most 54 * 2^58 + 9 * 2^58 + 2^36 < 2^64 in a column.
    // Value: s < 42 * 4 r^2 = 168 r^2, and 168r < 2^261.
    let t = s[0];
    let (q0, c) = reduce_column(t);
    let t = dot!(s[1].wrapping_add(c); q0 M1);
    let (q1, c) = reduce_column(t);
    let t = dot!(s[2].wrapping_add(c); q0 M2, q1 M1);
    let (q2, c) = reduce_column(t);
    let t = dot!(s[3].wrapping_add(c); q0 M3, q1 M2, q2 M1);
    let (q3, c) = reduce_column(t);
    let t = dot!(s[4].wrapping_add(c); q0 M4, q1 M3, q2 M2, q3 M1);
    let (q4, c) = reduce_column(t);
    let t = dot!(s[5].wrapping_add(c); q0 M5, q1 M4, q2 M3, q3 M2, q4 M1);
    let (q5, c) = reduce_column(t);
    let t = dot!(s[6].wrapping_add(c); q0 M6, q1 M5, q2 M4, q3 M3, q4 M2, q5 M1);
    let (q6, c) = reduce_column(t);
    let t = dot!(s[7].wrapping_add(c); q0 M7, q1 M6, q2 M5, q3 M4, q4 M3, q5 M2, q6 M1);
    let (q7, c) = reduce_column(t);
    let t = dot!(s[8].wrapping_add(c);
        q0 M8, q1 M7, q2 M6, q3 M5, q4 M4, q5 M3, q6 M2, q7 M1);
    let (q8, c) = reduce_column(t);
    let t = dot!(s[9].wrapping_add(c);
        q1 M8, q2 M7, q3 M6, q4 M5, q5 M4, q6 M3, q7 M2, q8 M1);
    let (o0, c) = split(t);
    let t = dot!(s[10].wrapping_add(c); q2 M8, q3 M7, q4 M6, q5 M5, q6 M4, q7 M3, q8 M2);
    let (o1, c) = split(t);
    let t = dot!(s[11].wrapping_add(c); q3 M8, q4 M7, q5 M6, q6 M5, q7 M4, q8 M3);
    let (o2, c) = split(t);
    let t = dot!(s[12].wrapping_add(c); q4 M8, q5 M7, q6 M6, q7 M5, q8 M4);
    let (o3, c) = split(t);
    let t = dot!(s[13].wrapping_add(c); q5 M8, q6 M7, q7 M6, q8 M5);
    let (o4, c) = split(t);
    let t = dot!(s[14].wrapping_add(c); q6 M8, q7 M7, q8 M6);
    let (o5, c) = split(t);
    let t = dot!(s[15].wrapping_add(c); q7 M8, q8 M7);
    let (o6, c) = split(t);
    let t = dot!(s[16].wrapping_add(c); q8 M8);
    let (o7, c) = split(t);
    [o0, o1, o2, o3, o4, o5, o6, o7, s[17].wrapping_add(c) as u32]
}

/// `(a[0] * b[0] + a[1] * b[1] + ...) * 2^-261 mod r`, with one reduction for the sum.
///
/// `a` and `b` must have the same length, at most [`MAX_TERMS`]; otherwise this panics.
#[inline(never)]
pub(crate) const fn sum_of_products(a: &[Limbs], b: &[Limbs]) -> Limbs {
    assert!(a.len() == b.len() && a.len() <= MAX_TERMS);
    let mut s = [0u64; 2 * N];
    let mut pending = 0;
    let mut i = 0;
    while i < a.len() {
        if pending == TERMS_PER_CARRY {
            s = carry(&s);
            pending = 0;
        }
        s = accumulate(&s, &a[i], &b[i]);
        pending += 1;
        i += 1;
    }
    montgomery_reduce(&s)
}

/// `a^exp` in Montgomery form.
///
/// The lowest set bit takes the running square itself, so the fifth power costs two
/// squarings and one multiplication.
#[inline(always)]
pub(crate) const fn mont_pow(a: &Limbs, exp: u64) -> Limbs {
    if exp == 0 {
        return R;
    }
    let mut base = *a;
    let mut e = exp;
    while e & 1 == 0 {
        base = mont_sqr(&base);
        e >>= 1;
    }
    let mut acc = base;
    e >>= 1;
    while e != 0 {
        base = mont_sqr(&base);
        if e & 1 == 1 {
            acc = mont_mul(&acc, &base);
        }
        e >>= 1;
    }
    acc
}

/// Largest factor [`scale`] accepts.
pub(crate) const SCALE_MAX: u32 = 35;

/// `k * a`, or `k * (2r - a)` when `neg`: limbs below `2^29` and a value of at most `70r`.
///
/// `a` is reduced and `k` is at most [`SCALE_MAX`]. The result is valid as operand `a` or
/// `c` of [`mont_mul_add`].
#[inline(always)]
pub(crate) const fn scale(a: &Limbs, k: u32, neg: bool) -> Limbs {
    // 2r - a is in (0, 2r]: no borrow, since a < 2r.
    let x = if neg { sbb(&TWO_R, a).0 } else { *a };
    let mut out = [0u32; N];
    let mut c = 0u64;
    let mut i = 0;
    while i < N {
        // Below 35 * 2^29 + 2^6. Nothing leaves limb 8, since 70r < 2^261.
        let t = mac(c, x[i] as u64, k as u64);
        out[i] = (t & MASK) as u32;
        c = t >> W;
        i += 1;
    }
    out
}

/// The Montgomery form of `a`. Takes limbs below `2^29` and any value below `2^256`.
#[inline(always)]
pub(crate) const fn to_mont(a: &Limbs) -> Limbs {
    // R2 < r, and 2^256 * r + 2^261 * r < 2^261 * 2r.
    mont_mul(a, &R2)
}

/// `a * 2^-261 mod r`, below `r`.
#[inline(never)]
pub(crate) const fn from_mont(a: &Limbs) -> Limbs {
    let [a0, a1, a2, a3, a4, a5, a6, a7, a8] = widen(a);
    let t = a0;
    let (q0, c) = reduce_column(t);
    let t = dot!(a1.wrapping_add(c); q0 M1);
    let (q1, c) = reduce_column(t);
    let t = dot!(a2.wrapping_add(c); q0 M2, q1 M1);
    let (q2, c) = reduce_column(t);
    let t = dot!(a3.wrapping_add(c); q0 M3, q1 M2, q2 M1);
    let (q3, c) = reduce_column(t);
    let t = dot!(a4.wrapping_add(c); q0 M4, q1 M3, q2 M2, q3 M1);
    let (q4, c) = reduce_column(t);
    let t = dot!(a5.wrapping_add(c); q0 M5, q1 M4, q2 M3, q3 M2, q4 M1);
    let (q5, c) = reduce_column(t);
    let t = dot!(a6.wrapping_add(c); q0 M6, q1 M5, q2 M4, q3 M3, q4 M2, q5 M1);
    let (q6, c) = reduce_column(t);
    let t = dot!(a7.wrapping_add(c); q0 M7, q1 M6, q2 M5, q3 M4, q4 M3, q5 M2, q6 M1);
    let (q7, c) = reduce_column(t);
    let t = dot!(a8.wrapping_add(c); q0 M8, q1 M7, q2 M6, q3 M5, q4 M4, q5 M3, q6 M2, q7 M1);
    let (q8, c) = reduce_column(t);
    let t = dot!(c; q1 M8, q2 M7, q3 M6, q4 M5, q5 M4, q6 M3, q7 M2, q8 M1);
    let (o0, c) = split(t);
    let t = dot!(c; q2 M8, q3 M7, q4 M6, q5 M5, q6 M4, q7 M3, q8 M2);
    let (o1, c) = split(t);
    let t = dot!(c; q3 M8, q4 M7, q5 M6, q6 M5, q7 M4, q8 M3);
    let (o2, c) = split(t);
    let t = dot!(c; q4 M8, q5 M7, q6 M6, q7 M5, q8 M4);
    let (o3, c) = split(t);
    let t = dot!(c; q5 M8, q6 M7, q7 M6, q8 M5);
    let (o4, c) = split(t);
    let t = dot!(c; q6 M8, q7 M7, q8 M6);
    let (o5, c) = split(t);
    let t = dot!(c; q7 M8, q8 M7);
    let (o6, c) = split(t);
    let t = dot!(c; q8 M8);
    let (o7, c) = split(t);
    let x = [o0, o1, o2, o3, o4, o5, o6, o7, c as u32];
    // x <= (2r - 1 + (2^261 - 1) * r) / 2^261, so x <= r, and x = r only for a = r.
    if is_modulus(&x) {
        ZERO
    } else {
        x
    }
}

/// True when the limbs are those of `r`.
#[inline(always)]
const fn is_modulus(a: &Limbs) -> bool {
    a[0] == MODULUS[0]
        && a[1] == MODULUS[1]
        && a[2] == MODULUS[2]
        && a[3] == MODULUS[3]
        && a[4] == MODULUS[4]
        && a[5] == MODULUS[5]
        && a[6] == MODULUS[6]
        && a[7] == MODULUS[7]
        && a[8] == MODULUS[8]
}
