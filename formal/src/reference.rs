//! Reference arithmetic modulo r: calls to crypto-bigint only.

use crypto_bigint::{Limb, U256};

/// The BN254 scalar-field modulus r, least significant word first.
pub const R: U256 = U256::from_words([
    0x43e1_f593_f000_0001,
    0x2833_e848_79b9_7091,
    0xb850_45b6_8181_585d,
    0x3064_4e72_e131_a029,
]);

/// `x < y`: the library subtraction `x - y` borrows.
pub fn less(x: &U256, y: &U256) -> bool {
    x.sbb(y, Limb::ZERO).1 .0 != 0
}

/// `x == y`.
pub fn same(x: &U256, y: &U256) -> bool {
    !less(x, y) && !less(y, x)
}

/// `x * y mod r`.
pub fn mul_mod(x: &U256, y: &U256) -> U256 {
    U256::const_rem_wide(x.mul_wide(y), &R).0
}

/// `x + y mod r`, for `x` and `y` below r.
pub fn add_mod(x: &U256, y: &U256) -> U256 {
    x.add_mod(y, &R)
}

/// `x - y mod r`, for `x` and `y` below r.
pub fn sub_mod(x: &U256, y: &U256) -> U256 {
    x.sub_mod(y, &R)
}

/// `x mod r`.
pub fn reduce(x: &U256) -> U256 {
    U256::const_rem(x, &R).0
}
