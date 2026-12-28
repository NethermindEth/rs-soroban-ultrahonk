use crate::field::Fr;
use crate::types::{sub_limbs, to_limbs, Word, BN254_FR_MODULUS_BE};
use soroban_sdk::{Bytes, BytesN};

/// `k * r` for `k` from 0 to 5.
const FR_MODULUS_MULTIPLES: [[u64; 4]; 6] = {
    let r = to_limbs(&BN254_FR_MODULUS_BE);
    let mut multiples = [[0u64; 4]; 6];
    let mut k = 1;
    while k < 6 {
        let mut carry = 0u128;
        let mut i = 4;
        while i > 0 {
            i -= 1;
            let limb = r[i] as u128 * k as u128 + carry;
            multiples[k][i] = limb as u64;
            carry = limb >> 64;
        }
        assert!(carry == 0);
        k += 1;
    }
    multiples
};
// The quotient in `reduce_be_word_mod_r` is a valid index for every digest.
const _: () = assert!(u64::MAX / (FR_MODULUS_MULTIPLES[1][0] + 1) < 6);

/// Compute Keccak-256 using the Soroban host function.
#[inline(always)]
pub(crate) fn hash32(data: &Bytes) -> BytesN<32> {
    data.env().crypto().keccak256(data).to_bytes()
}

// `q` is the quotient or one less, so one conditional subtraction completes the reduction.
#[inline(always)]
fn reduce_be_word_mod_r(v: &Word) -> [u64; 4] {
    let v = to_limbs(v);
    let q = v[0] / (FR_MODULUS_MULTIPLES[1][0] + 1);
    let (remainder, _) = sub_limbs(&v, &FR_MODULUS_MULTIPLES[q as usize]);
    let (reduced, borrow) = sub_limbs(&remainder, &FR_MODULUS_MULTIPLES[1]);
    if borrow {
        remainder
    } else {
        reduced
    }
}

// bb v6.1.0: honk_contract.hpp, TranscriptLib; honk_zk_contract.hpp, ZKTranscriptLib
pub(crate) fn hash_to_limbs(bytes: &Bytes) -> [u64; 4] {
    reduce_be_word_mod_r(&hash32(bytes).to_array())
}

/// Reduces the Keccak-256 digest modulo the scalar-field modulus.
// bb v6.1.0: honk_contract.hpp, TranscriptLib; honk_zk_contract.hpp, ZKTranscriptLib
pub(crate) fn hash_to_fr(bytes: &Bytes) -> Fr {
    Fr::from_limbs(bytes.env(), hash_to_limbs(bytes))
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

    #[test]
    fn reduction_equals_the_remainder() {
        let r = BN254_FR_MODULUS;
        let one = U256::from(1);
        let quotient_step = ((r >> 192) + one) << 192;
        let boundaries = (1..=5)
            .flat_map(|k| [r * U256::from(k), quotient_step * U256::from(k)])
            .flat_map(|v| [v - one, v, v + one]);

        let multiplier =
            U256::from_be_bytes(core::array::from_fn::<u8, 32, _>(|i| 8 * i as u8 + 5));
        let random = core::iter::successors(Some(one), |x| {
            Some(x.wrapping_mul(multiplier).wrapping_add(one))
        })
        .map(|x| x ^ (x >> 128))
        .take(20_000);

        for value in [U256::ZERO, one, U256::MAX]
            .into_iter()
            .chain(boundaries)
            .chain(random)
        {
            let [a, b, c, d] = reduce_be_word_mod_r(&value.to_be_bytes());
            assert_eq!(U256::from_limbs([d, c, b, a]), value % r, "{value:#x}");
        }
    }
}
