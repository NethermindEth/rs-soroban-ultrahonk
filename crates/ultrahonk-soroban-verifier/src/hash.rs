use crate::field::Fr;
use soroban_sdk::crypto::bn254::Bn254Fr;
use soroban_sdk::{Bytes, BytesN};

/// Compute Keccak-256 using the Soroban host function.
#[inline(always)]
pub fn hash32(data: &Bytes) -> BytesN<32> {
    data.env().crypto().keccak256(data).to_bytes()
}

/// Reduces the Keccak-256 digest modulo the scalar-field modulus.
// bb v6.1.0: honk_contract.hpp, TranscriptLib; honk_zk_contract.hpp, ZKTranscriptLib
pub(crate) fn hash_to_fr(bytes: &Bytes) -> Fr {
    Fr(Bn254Fr::from_bytes(hash32(bytes)))
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::types::BN254_FR_MODULUS_BE as R;
    use soroban_sdk::Env;

    /// `a + b` for big-endian 256-bit integers. Panics if the sum does not fit.
    fn add_be_words(a: [u8; 32], b: [u8; 32]) -> [u8; 32] {
        let mut out = [0u8; 32];
        let mut carry = 0u16;
        for i in (0..32).rev() {
            let sum = a[i] as u16 + b[i] as u16 + carry;
            out[i] = sum as u8;
            carry = sum >> 8;
        }
        assert_eq!(carry, 0);
        out
    }

    /// Keccak-256 of the empty string starts with `c5`, so it is above the
    /// modulus, which starts with `30`. The challenge must be that digest
    /// with the modulus taken off as often as it fits.
    #[test]
    fn a_digest_above_the_modulus_is_reduced() {
        let env = Env::default();
        let empty = Bytes::new(&env);
        let digest = hash32(&empty).to_array();
        assert!(digest >= R);

        let challenge = hash_to_fr(&empty).to_bytes();
        assert!(challenge < R);
        let mut restored = challenge;
        while restored < digest {
            restored = add_be_words(restored, R);
        }
        assert_eq!(restored, digest);
    }
}
