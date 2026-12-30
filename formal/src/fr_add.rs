//! BN254 scalar-field addition on four little-endian 64-bit words.
//!
//! [`add`] takes and returns canonical values: numbers below the modulus [`R`].

/// Four little-endian 64-bit words.
pub type Words = [u64; 4];

/// The BN254 scalar modulus r.
pub const R: Words = [
    0x43e1_f593_f000_0001,
    0x2833_e848_79b9_7091,
    0xb850_45b6_8181_585d,
    0x3064_4e72_e131_a029,
];

/// `a + b mod 2^256`.
fn adc(a: &Words, b: &Words) -> Words {
    let mut s = [0; 4];
    let mut carry = 0;
    let mut i = 0;
    while i < 4 {
        let t = a[i] as u128 + b[i] as u128 + carry;
        s[i] = t as u64;
        carry = t >> 64;
        i += 1;
    }
    s
}

/// `a - b mod 2^256`, and the borrow out: 1 if `a < b`, otherwise 0.
fn sbb(a: &Words, b: &Words) -> (Words, u128) {
    let mut d = [0; 4];
    let mut borrow = 0;
    let mut i = 0;
    while i < 4 {
        let t = (a[i] as u128).wrapping_sub(b[i] as u128 + borrow);
        d[i] = t as u64;
        borrow = t >> 127;
        i += 1;
    }
    (d, borrow)
}

/// `a + b mod r`, for `a` and `b` below r.
pub fn add(a: &Words, b: &Words) -> Words {
    // The sum is below 2r < 2^256, so `adc` drops no carry.
    let s = adc(a, b);
    let (d, borrow) = sbb(&s, &R);
    if borrow == 0 {
        d
    } else {
        s
    }
}
