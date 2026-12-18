use crate::field::Fr;
use soroban_sdk::crypto::bn254::Bn254Fr;
use soroban_sdk::{Bytes, BytesN};

/// Compute Keccak-256 using the Soroban host function.
#[inline(always)]
pub(crate) fn hash32(data: &Bytes) -> BytesN<32> {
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

    use ruint::aliases::U256;
    use soroban_sdk::Env;
    use ultrahonk_test_utils::BN254_FR_MODULUS;

    /// Keccak-256 of the empty string starts with `c5`, so it is above the
    /// modulus, which starts with `30`. The challenge must be that digest
    /// reduced modulo `r`.
    #[test]
    fn a_digest_above_the_modulus_is_reduced() {
        let env = Env::default();
        let empty = Bytes::new(&env);
        let digest = hash32(&empty).to_array();
        assert!(U256::from_be_bytes(digest) >= BN254_FR_MODULUS);

        let challenge = hash_to_fr(&empty).to_bytes();
        let int = U256::from_be_bytes::<32>;
        assert_eq!(int(challenge), int(digest) % BN254_FR_MODULUS);
    }
}
