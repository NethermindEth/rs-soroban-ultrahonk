//! The claim that our BN254 scalar-field multiplication equals crypto-bigint's.

use crate::reference::{mul_mod, same};
use crate::reference_transcript::decode;
use crypto_bigint::U256;
use ultrahonk_core::field::Fr;

/// For any 32-byte big-endian `a` and `b`, each read modulo r, our product is `a * b mod r`.
pub fn check_mul(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let ours = Fr::from_array(a) * Fr::from_array(b);
    let expected = mul_mod(&decode(a), &decode(b));
    same(&U256::from_words(ours.to_plain().to_words()), &expected)
}
