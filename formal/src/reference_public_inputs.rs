//! Reference public inputs: develop's (f5b60dd, 0.2.0-beta.1) `check_public_inputs` and
//! `compute_public_input_delta` in `public_inputs.rs`, with every field operation done by
//! crypto-bigint on canonical values.
//!
//! develop's `for` loops over iterators are `while` loops over indices with the same order, for
//! the translation to Lean. Each other change is marked `// differs:`.

use crypto_bigint::U256;

/// `x` as a library integer. Below r, since `x < 2^64`.
pub fn from_u64(x: u64) -> U256 {
    U256::from_words([x, 0, 0, 0])
}
