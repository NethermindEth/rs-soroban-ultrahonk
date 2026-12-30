//! Reference sumcheck: develop's (f5b60dd, 0.2.0-beta.1) `sumcheck.rs`, with every field
//! operation done by crypto-bigint on canonical values. [`inverse`] and [`is_zero`] are develop's
//! `Fr` methods of `field.rs`, which the other reference modules use too.
//!
//! develop's `for` loops over iterators are `while` loops over indices with the same order, for
//! the translation to Lean. Each other change is marked `// differs:`.

use crate::reference::{mul_mod, same};
use crypto_bigint::U256;

/// `r - 2`, least significant word first.
pub const R_MINUS_2: [u64; 4] = [
    0x43e1_f593_efff_ffff,
    0x2833_e848_79b9_7091,
    0xb850_45b6_8181_585d,
    0x3064_4e72_e131_a029,
];

/// develop `Fr::inverse`: `x^(r - 2) mod r`, by square and multiply from the high bit of
/// `r - 2`. For `x` not zero modulo r this is the inverse of `x` (Fermat).
// differs: develop asks the host (`bn254_fr_inv`).
pub fn inverse(x: &U256) -> U256 {
    let mut acc = U256::from_u32(1);
    let mut i = 256;
    while i > 0 {
        i -= 1;
        acc = mul_mod(&acc, &acc);
        if (R_MINUS_2[i / 64] >> (i % 64)) & 1 == 1 {
            acc = mul_mod(&acc, x);
        }
    }
    acc
}

/// develop `Fr::is_zero`.
pub fn is_zero(x: &U256) -> bool {
    // A local, not `&U256::ZERO`: Aeneas cfd79c8 fails with Not_found on that promoted constant.
    let zero = U256::ZERO;
    same(x, &zero)
}
