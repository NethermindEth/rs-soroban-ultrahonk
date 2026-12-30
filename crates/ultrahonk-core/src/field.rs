//! The field types over the limb arithmetic of the kernel `mont`.
//!
//! [`Fr`] holds the Montgomery form of a value and [`Plain`] the value itself. A product
//! with at least one `Fr` factor needs no conversion: `Fr * Fr` is an `Fr`, and
//! `Plain * Fr` is a `Plain`.

#[allow(dead_code)]
mod mont;
#[cfg(test)]
mod mont_tests;

use core::array::repeat;
use core::fmt;
use core::ops::{Add, Mul, Neg, Sub};
use mont::Limbs;

/// Terms that [`Fr::dot`] and [`Fr::dot_slices`] accept.
pub const MAX_DOT_TERMS: usize = mont::MAX_TERMS;

/// A scalar-field element in Montgomery form.
///
/// The limbs are reduced in the sense of the kernel `mont`: equality and every encoding use the
/// form below `r`.
#[derive(Clone)]
pub struct Fr(Limbs);

/// A scalar-field element held as the value itself, for a decoded value or an MSM scalar.
/// The limbs are reduced in the sense of the kernel `mont`.
#[derive(Clone)]
pub struct Plain(Limbs);

/// Little-endian 64-bit words of a big-endian encoding.
#[inline(always)]
pub(crate) const fn be_words(b: &[u8; 32]) -> [u64; 4] {
    let mut w = [0u64; 4];
    let mut j = 0;
    while j < 4 {
        let o = 24 - 8 * j;
        w[j] = u64::from_be_bytes([
            b[o],
            b[o + 1],
            b[o + 2],
            b[o + 3],
            b[o + 4],
            b[o + 5],
            b[o + 6],
            b[o + 7],
        ]);
        j += 1;
    }
    w
}

#[inline(always)]
const fn from_be_bytes(b: &[u8; 32]) -> Limbs {
    mont::from_words(&be_words(b))
}

/// Big-endian encoding of canonical limbs.
#[inline(always)]
fn to_be_bytes(l: &Limbs) -> [u8; 32] {
    let mut b = [0u8; 32];
    let [w0, w1, w2, w3] = mont::to_words(l);
    b[..8].copy_from_slice(&w3.to_be_bytes());
    b[8..16].copy_from_slice(&w2.to_be_bytes());
    b[16..24].copy_from_slice(&w1.to_be_bytes());
    b[24..].copy_from_slice(&w0.to_be_bytes());
    b
}

const fn small(x: u64) -> Limbs {
    mont::from_words(&[x, 0, 0, 0])
}

/// Parses 64 ASCII hex digits into canonical limbs. Panics on a bad digit or a value not
/// below `r`; in a `const` item the panic is a build error.
const fn from_be_hex(s: &[u8; 64]) -> Limbs {
    let mut b = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        b[i] = (hex_digit(s[2 * i]) << 4) | hex_digit(s[2 * i + 1]);
        i += 1;
    }
    let l = from_be_bytes(&b);
    assert!(mont::is_canonical(&l), "constant not below r");
    l
}

const fn hex_digit(c: u8) -> u8 {
    match c {
        b'0'..=b'9' => c - b'0',
        b'a'..=b'f' => c - b'a' + 10,
        _ => panic!("bad hex digit"),
    }
}

macro_rules! eq_debug {
    ($t:ident) => {
        impl PartialEq for $t {
            #[inline(always)]
            fn eq(&self, other: &Self) -> bool {
                mont::eq(&self.0, &other.0)
            }
        }

        impl Eq for $t {}

        impl fmt::Debug for $t {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{}(0x", stringify!($t))?;
                for b in self.to_bytes() {
                    write!(f, "{b:02x}")?;
                }
                write!(f, ")")
            }
        }
    };
}

eq_debug!(Fr);
eq_debug!(Plain);

impl Fr {
    pub const ZERO: Fr = Fr(mont::ZERO);
    pub const ONE: Fr = Fr(mont::R);

    /// Builds a constant from 64 big-endian ASCII hex digits, such as `b"30..01"`. Panics
    /// unless the value is below `r`; in a `const` item the panic is a build error.
    pub const fn from_be_hex(hex: &[u8; 64]) -> Self {
        Self(mont::to_mont(&from_be_hex(hex)))
    }

    #[inline(always)]
    pub fn zero_array<const N: usize>() -> [Self; N] {
        repeat(Self::ZERO)
    }

    #[inline(always)]
    pub fn from_u64(x: u64) -> Self {
        Self(mont::to_mont(&small(x)))
    }

    /// Decodes 32 big-endian bytes and reduces modulo `r`. A caller that must reject a
    /// non-canonical encoding checks it before this call.
    #[inline(always)]
    pub fn from_array(value: &[u8; 32]) -> Self {
        Self(mont::to_mont(&from_be_bytes(value)))
    }

    /// Canonical 32-byte big-endian encoding.
    #[inline(always)]
    pub fn to_bytes(&self) -> [u8; 32] {
        to_be_bytes(&mont::from_mont(&self.0))
    }

    /// The same value in canonical form.
    #[inline(always)]
    pub fn to_plain(&self) -> Plain {
        Plain(mont::from_mont(&self.0))
    }

    /// `hint` if it is the inverse of `self`, that is `self * hint == 1`; otherwise `None`.
    /// `None` for every hint when `self` is zero.
    #[inline(always)]
    pub fn checked_inverse(&self, hint: Fr) -> Option<Fr> {
        if (self * &hint) == Fr::ONE {
            Some(hint)
        } else {
            None
        }
    }

    /// `self^exp`.
    #[inline(always)]
    pub fn pow(&self, exp: u64) -> Self {
        Self(mont::mont_pow(&self.0, exp))
    }

    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        mont::is_zero(&self.0)
    }
}

impl Plain {
    pub const ZERO: Plain = Plain(mont::ZERO);
    pub const ONE: Plain = Plain(small(1));

    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        mont::is_zero(&self.0)
    }

    /// Decodes 32 big-endian bytes as the value itself, with no conversion. The value must be
    /// below `r`; a caller checks that first.
    #[inline(always)]
    pub fn from_array(value: &[u8; 32]) -> Self {
        let l = from_be_bytes(value);
        debug_assert!(mont::is_canonical(&l));
        Self(l)
    }

    /// Canonical 32-byte big-endian encoding.
    #[inline(always)]
    pub fn to_bytes(&self) -> [u8; 32] {
        to_be_bytes(&mont::canonical(&self.0))
    }

    /// The canonical value as little-endian 64-bit words.
    #[inline(always)]
    pub fn to_words(&self) -> [u64; 4] {
        mont::to_words(&mont::canonical(&self.0))
    }
}

/// Implements `$trait` for every owned and borrowed pair of `$lhs` and `$rhs`, through the
/// limb function `$f`.
macro_rules! binop {
    ($trait:ident, $method:ident, $f:path, $lhs:ident, $rhs:ident => $out:ident) => {
        binop!(@impl $trait, $method, $f, $lhs, $rhs => $out);
        binop!(@impl $trait, $method, $f, $lhs, &$rhs => $out);
        binop!(@impl $trait, $method, $f, &$lhs, $rhs => $out);
        binop!(@impl $trait, $method, $f, &$lhs, &$rhs => $out);
    };
    (@impl $trait:ident, $method:ident, $f:path, $lhs:ty, $rhs:ty => $out:ident) => {
        impl $trait<$rhs> for $lhs {
            type Output = $out;

            #[inline(always)]
            fn $method(self, rhs: $rhs) -> $out {
                $out($f(&self.0, &rhs.0))
            }
        }
    };
}

binop!(Add, add, mont::add, Fr, Fr => Fr);
binop!(Sub, sub, mont::sub, Fr, Fr => Fr);
binop!(Mul, mul, mont::mont_mul, Fr, Fr => Fr);

impl Neg for Fr {
    type Output = Fr;
    #[inline(always)]
    fn neg(self) -> Fr {
        Fr::ZERO - self
    }
}

impl Neg for &Fr {
    type Output = Fr;
    #[inline(always)]
    fn neg(self) -> Fr {
        Fr::ZERO - self
    }
}

/// `a + b` with uncarried limbs, for use as a factor.
#[derive(Clone)]
pub struct Sum(Limbs);

/// `a - b + 4r` with uncarried limbs, for use as a factor.
#[derive(Clone)]
pub struct Difference(Limbs);

/// The limbs behind the field types. Private, so no other crate builds a value from limbs.
mod sealed {
    use super::Limbs;

    pub trait Repr {
        fn limbs(&self) -> &Limbs;
    }

    /// A type whose every value obeys the limb contract of its class.
    pub trait Wrap: Repr + Sized {
        fn wrap(l: Limbs) -> Self;
    }

    pub trait Bound: Repr {
        /// An upper bound on the value, in units of `r`.
        const BOUND: u32;
    }
}

/// A factor in Montgomery form: an [`Fr`], a [`Sum`] or a [`Difference`].
pub trait Factor: sealed::Bound {}

/// A reduced result: an [`Fr`] or a [`Plain`]. Times a [`Factor`], it keeps its form.
pub trait Element: sealed::Wrap {
    /// `a * b + c * d`, with one reduction.
    #[inline(always)]
    fn mul_add(a: &Self, b: &impl Factor, c: &Self, d: &impl Factor) -> Self {
        Self::wrap(mont::mont_mul_add(
            a.limbs(),
            b.limbs(),
            c.limbs(),
            d.limbs(),
        ))
    }

    /// `a * b - c * d`, with one reduction.
    #[inline(always)]
    fn mul_sub(a: &Self, b: &impl Factor, c: &Self, d: &Fr) -> Self {
        Self::mul_add(a, b, c, &Fr::ZERO.sub_lazy(d))
    }

    /// `ka * a * b + kc * c * d` for small signed integers `ka` and `kc`, with one
    /// reduction and no multiplication for the integers.
    ///
    /// `KA` and `KC` must satisfy `|k| <= SCALE_MAX` and
    /// `2 * (|KA| * B::BOUND + |KC| * D::BOUND) <= 168`; a violation fails the build.
    #[inline(always)]
    fn mul_add_scaled<const KA: i32, const KC: i32, B: Factor, D: Factor>(
        a: &Self,
        b: &B,
        c: &Self,
        d: &D,
    ) -> Self {
        const {
            assert!(KA.unsigned_abs() <= mont::SCALE_MAX && KC.unsigned_abs() <= mont::SCALE_MAX);
            assert!(2 * (KA.unsigned_abs() * B::BOUND + KC.unsigned_abs() * D::BOUND) <= 168);
        }
        // Named locals, so Aeneas cfd79c8 does not reuse the names of the `const` block.
        let (ka, kc) = (KA.unsigned_abs(), KC.unsigned_abs());
        Self::wrap(mont::mont_mul_add(
            &mont::scale(a.limbs(), ka, KA < 0),
            b.limbs(),
            &mont::scale(c.limbs(), kc, KC < 0),
            d.limbs(),
        ))
    }
}

macro_rules! impl_repr {
    ($($t:ident),*) => {$(
        impl sealed::Repr for $t {
            #[inline(always)]
            fn limbs(&self) -> &Limbs {
                &self.0
            }
        }
    )*};
}

impl_repr!(Fr, Plain, Sum, Difference);

macro_rules! impl_element {
    ($($t:ident),*) => {$(
        impl sealed::Wrap for $t {
            #[inline(always)]
            fn wrap(l: Limbs) -> Self {
                Self(l)
            }
        }

        impl Element for $t {}
    )*};
}

impl_element!(Fr, Plain);

impl Fr {
    /// `a[0] * b[0] + a[1] * b[1] + ...`, with one reduction. At most
    /// [`MAX_DOT_TERMS`] terms.
    #[inline(always)]
    pub fn dot<const K: usize>(a: [Fr; K], b: [Fr; K]) -> Fr {
        let mut la = [mont::ZERO; K];
        let mut lb = [mont::ZERO; K];
        let mut i = 0;
        while i < K {
            la[i] = a[i].0;
            lb[i] = b[i].0;
            i += 1;
        }
        Fr(mont::sum_of_products(&la, &lb))
    }

    /// `self + rhs` without a carry.
    #[inline(always)]
    pub fn add_lazy(&self, rhs: &Fr) -> Sum {
        Sum(mont::add_lazy(&self.0, &rhs.0))
    }

    /// `self - rhs` without a borrow.
    #[inline(always)]
    pub fn sub_lazy(&self, rhs: &Fr) -> Difference {
        Difference(mont::sub_lazy(&self.0, &rhs.0))
    }
}

macro_rules! impl_factor {
    ($($t:ident = $bound:literal),*) => {$(
        impl sealed::Bound for $t {
            const BOUND: u32 = $bound;
        }

        impl Factor for $t {}
    )*};
}

impl_factor!(Fr = 2, Sum = 4, Difference = 6);

impl Fr {
    /// The Montgomery form of a small value, for `const` items.
    pub const fn from_u64_const(x: u64) -> Self {
        Self(mont::to_mont(&small(x)))
    }

    /// The Montgomery form of a small signed value, for `const` items.
    pub const fn from_i64_const(x: i64) -> Self {
        let m = mont::to_mont(&small(x.unsigned_abs()));
        Self(if x < 0 { mont::sub(&mont::ZERO, &m) } else { m })
    }

    /// Decodes 32 big-endian bytes, for `const` items. Panics unless the value is below `r`;
    /// in a `const` item the panic is a build error.
    pub const fn from_be_array(b: &[u8; 32]) -> Self {
        let l = from_be_bytes(b);
        assert!(mont::is_canonical(&l), "constant not below r");
        Self(mont::to_mont(&l))
    }

    /// `a[0] * b[0] + a[1] * b[1] + ...`, with one reduction. `a` and `b` must have the same
    /// length, at most [`MAX_DOT_TERMS`]; otherwise this panics.
    #[inline]
    pub fn dot_slices(a: &[Fr], b: &[Fr]) -> Fr {
        assert!(a.len() == b.len() && a.len() <= mont::MAX_TERMS);
        let mut la = [mont::ZERO; mont::MAX_TERMS];
        let mut lb = [mont::ZERO; mont::MAX_TERMS];
        let mut i = 0;
        while i < a.len() {
            la[i] = a[i].0;
            lb[i] = b[i].0;
            i += 1;
        }
        Fr(mont::sum_of_products(&la[..a.len()], &lb[..a.len()]))
    }

    /// `self * self`.
    #[inline(always)]
    pub fn square(&self) -> Fr {
        Fr(mont::mont_sqr(&self.0))
    }
}

binop!(Add, add, mont::add, Plain, Plain => Plain);
binop!(Sub, sub, mont::sub, Plain, Plain => Plain);
binop!(Mul, mul, mont::mont_mul, Plain, Fr => Plain);
binop!(Mul, mul, mont::mont_mul, Plain, Sum => Plain);
binop!(Mul, mul, mont::mont_mul, Plain, Difference => Plain);
binop!(Mul, mul, mont::mont_mul, Fr, Sum => Fr);
binop!(Mul, mul, mont::mont_mul, Fr, Difference => Fr);
binop!(Mul, mul, mont::mont_mul, Sum, Fr => Fr);
binop!(Mul, mul, mont::mont_mul, Difference, Fr => Fr);
binop!(Mul, mul, mont::mont_mul, Sum, Sum => Fr);
binop!(Mul, mul, mont::mont_mul, Sum, Difference => Fr);
binop!(Mul, mul, mont::mont_mul, Difference, Sum => Fr);

impl Neg for Plain {
    type Output = Plain;
    #[inline(always)]
    fn neg(self) -> Plain {
        Plain(mont::sub(&mont::ZERO, &self.0))
    }
}

impl Neg for &Plain {
    type Output = Plain;
    #[inline(always)]
    fn neg(self) -> Plain {
        Plain(mont::sub(&mont::ZERO, &self.0))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_inverse_rejects_a_wrong_hint() {
        let x = Fr::from_u64(5040);
        let inv =
            Fr::from_be_hex(b"2c3bfe5cebd0a9eb9f14f4f497651d85825c8d784b1a041a52513d139215f160");
        assert_eq!(x.checked_inverse(&inv + &Fr::ONE), None);
        assert_eq!(x.checked_inverse(inv.clone()), Some(inv));
        assert_eq!(Fr::ZERO.checked_inverse(Fr::ONE), None);
    }
}
