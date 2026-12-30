//! The BN254 scalar field of `ultrahonk_core`, and the conversions and inverses that need the
//! host.
//!
//! Every value is held in contract memory and the arithmetic runs in Wasm. Only inversions and
//! the MSM scalars cross to the host. Build `ultrahonk_core` at
//! `opt-level = 2` or `3`: `"s"` and `"z"` cost more CPU instructions.

use soroban_env_common::Env as _;
use soroban_sdk::{unwrap::UnwrapInfallible, Bytes, Env, FromVal, U256};
pub(crate) use ultrahonk_core::field::{Fr, Plain};

/// The value as a host `U256`. One host call.
#[inline(always)]
pub(crate) fn to_u256(env: &Env, value: &Plain) -> U256 {
    let [w0, w1, w2, w3] = value.to_words();
    U256::from_parts(env, w3, w2, w1, w0)
}

/// The host's inverse of `x`, unchecked: a hint for a check such as [`Fr::checked_inverse`].
/// `x` must be non-zero; the host traps on zero.
pub(crate) fn host_inverse(env: &Env, x: &Fr) -> Fr {
    let inv = env
        .bn254_fr_inv(to_u256(env, &x.to_plain()).into())
        .unwrap_infallible();
    let bytes = Bytes::from_val(env, &env.u256_val_to_be_bytes(inv).unwrap_infallible());
    let mut word = [0u8; 32];
    bytes.copy_into_slice(&mut word);
    Fr::from_array(&word)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn to_bytes_round_trip() {
        let fr = Fr::from_u64(0x1234567890abcdef);
        let bytes = fr.to_bytes();

        // Big-endian encoding: the value occupies the last 8 bytes.
        assert_eq!(bytes[..24], [0u8; 24]);
        assert_eq!(
            bytes[24..],
            [0x12, 0x34, 0x56, 0x78, 0x90, 0xab, 0xcd, 0xef]
        );
    }
}
