//! The claim that [`fr_add::add`] equals crypto-bigint's `add_mod`.
//!
//! Each `pub fn check_*` here must return `true` for every input. `check.sh` states this in Lean
//! for each translated `check_*`, and `lean/FieldProof/Claim.lean` proves it for `check_add`.

use crate::fr_add::{self, Words};
use ark_ff::MontConfig;
use crypto_bigint::{Limb, U256};

/// The BN254 scalar modulus, from arkworks.
const MODULUS: Words = <ark_bn254::FrConfig as MontConfig<4>>::MODULUS.0;

/// `x < y`: the library subtraction `x - y` borrows.
fn less(x: &U256, y: &U256) -> bool {
    x.sbb(y, Limb::ZERO).1 .0 != 0
}

/// For `a` and `b` below the modulus, `fr_add::add` returns the words of crypto-bigint's
/// `add_mod`. Other inputs return `true`.
pub fn check_add(a: &Words, b: &Words) -> bool {
    let r = U256::from_words(MODULUS);
    let x = U256::from_words(*a);
    let y = U256::from_words(*b);
    if !less(&x, &r) || !less(&y, &r) {
        return true;
    }
    fr_add::add(a, b) == x.add_mod(&y, &r).to_words()
}
