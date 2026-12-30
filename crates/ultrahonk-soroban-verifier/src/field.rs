use crate::types::{to_limbs, Word};
use core::array::repeat;
use core::ops::{Add, Mul, Neg, Sub};
use soroban_sdk::{bytesn, crypto::bn254::Bn254Fr, Env, U256};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Fr(pub(crate) Bn254Fr);

impl Fr {
    #[inline(always)]
    pub(crate) fn zero(env: &Env) -> Self {
        Self(Bn254Fr::from_u256(U256::from_u32(env, 0)))
    }

    #[inline(always)]
    pub(crate) fn one(env: &Env) -> Self {
        Self(Bn254Fr::from_u256(U256::from_u32(env, 1)))
    }

    #[inline(always)]
    pub(crate) fn zero_array<const N: usize>(env: &Env) -> [Self; N] {
        repeat(Self::zero(env))
    }

    #[inline(always)]
    pub(crate) fn from_u64(env: &Env, x: u64) -> Self {
        Self(Bn254Fr::from_u256(U256::from_u128(env, x as u128)))
    }

    #[inline(always)]
    pub(crate) fn from_array(env: &Env, value: &Word) -> Self {
        Self::from_limbs(env, to_limbs(value))
    }

    #[inline(always)]
    pub(crate) fn from_limbs(env: &Env, [a, b, c, d]: [u64; 4]) -> Self {
        Self(Bn254Fr::from_u256(U256::from_parts(env, a, b, c, d)))
    }

    /// Precomputed NEG_HALF = (r - 1)/2, where `r` is the BN254 *scalar*-field
    /// modulus (not the base-field modulus `p`). Equivalently -1/2 mod r.
    #[inline(always)]
    pub(crate) fn neg_half(env: &Env) -> Self {
        Self(Bn254Fr::from_bytes(bytesn!(
            &env,
            0x183227397098d014dc2822db40c0ac2e9419f4243cdcb848a1f0fac9f8000000
        )))
    }

    #[inline(always)]
    pub(crate) fn neg_inv_5040(env: &Env) -> Self {
        Self(Bn254Fr::from_bytes(bytesn!(
            &env,
            0x04285015f560f63e193b50c1ea1c3ad7a5d75ad02e9f6c76f190b8805dea0ea1
        )))
    }

    #[inline(always)]
    pub(crate) fn inv_40320(env: &Env) -> Self {
        Self(Bn254Fr::from_bytes(bytesn!(
            &env,
            0x05877fcb9d7a153d73e29e9e92eca3b0b04b91af096340834a4a27a27242be2c
        )))
    }

    #[inline(always)]
    pub(crate) fn subgroup_size_inv(env: &Env) -> Self {
        Self(Bn254Fr::from_bytes(bytesn!(
            &env,
            0x3033ea246e506e898e97f570caffd704cb0bb460313fb720b29e139e5c100001
        )))
    }

    #[inline(always)]
    pub(crate) fn minus_one(env: &Env) -> Self {
        Self(Bn254Fr::from_bytes(bytesn!(
            &env,
            0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000
        )))
    }

    #[inline(always)]
    pub(crate) fn minus_two(env: &Env) -> Self {
        Self(Bn254Fr::from_bytes(bytesn!(
            &env,
            0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593efffffff
        )))
    }

    #[inline(always)]
    pub(crate) fn minus_three(env: &Env) -> Self {
        Self(Bn254Fr::from_bytes(bytesn!(
            &env,
            0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593effffffe
        )))
    }

    /// Diagonal of the Poseidon2 internal-round matrix — Poseidon2, not the
    /// original Poseidon: the two use different round matrices. Consumed by
    /// `relations.rs::accumulate_poseidon_internal_relation`.
    ///
    /// BB: `relations/poseidon2_internal_relation.hpp`
    #[inline(always)]
    pub(crate) fn internal_matrix_diagonal(env: &Env) -> [Self; 4] {
        [
            Self(Bn254Fr::from_bytes(bytesn!(
                &env,
                0x10dc6e9c006ea38b04b1e03b4bd9490c0d03f98929ca1d7fb56821fd19d3b6e7
            ))),
            Self(Bn254Fr::from_bytes(bytesn!(
                &env,
                0x0c28145b6a44df3e0149b3d0a30b3bb599df9756d4dd9b84a86b38cfb45a740b
            ))),
            Self(Bn254Fr::from_bytes(bytesn!(
                &env,
                0x00544b8338791518b2c7645a50392798b21f75bb60e3596170067d00141cac15
            ))),
            Self(Bn254Fr::from_bytes(bytesn!(
                &env,
                0x222c01175718386f2e2e82eb122789e352e105a3b8fa852613bc534433ee428b
            ))),
        ]
    }

    /// Convert to 32-byte big-endian representation.
    #[inline(always)]
    pub(crate) fn to_bytes(&self) -> Word {
        self.0.to_bytes().to_array()
    }

    #[inline(always)]
    pub(crate) fn inverse(&self) -> Self {
        Self(self.0.inv())
    }

    #[inline(always)]
    pub(crate) fn pow(&self, exp: u64) -> Self {
        Self(self.0.pow(exp))
    }

    #[inline(always)]
    pub(crate) fn is_zero(&self) -> bool {
        *self.0.as_u256() == U256::from_u32(self.0.env(), 0)
    }
}

/// Montgomery batch inversion: compute all inverses of `vals[..n]` using a
/// single field inversion + 3*(n-1) multiplications, writing results into `out`.
/// Both `vals` and `out` must have the same length.
/// Returns an error if any element is zero (the product is non-invertible).
pub(crate) fn batch_inverse(vals: &[Fr], out: &mut [Fr]) -> Result<(), &'static str> {
    let n = vals.len();
    assert_eq!(n, out.len(), "batch_inverse: len mismatch");

    if n == 0 {
        return Ok(());
    }

    // 1) Build prefix products in `out`: out[i] = vals[0] * vals[1] * ... * vals[i]
    out[0] = vals[0].clone();
    for i in 1..n {
        out[i] = &out[i - 1] * &vals[i];
    }

    // 2) Invert the total product
    if out[n - 1].is_zero() {
        return Err("denominator is zero");
    }
    let mut inv_acc = out[n - 1].inverse();

    // 3) Sweep back to recover individual inverses
    for i in (1..n).rev() {
        out[i] = &inv_acc * &out[i - 1];
        inv_acc = inv_acc * &vals[i];
    }
    out[0] = inv_acc;
    Ok(())
}

macro_rules! binop_fr {
    ($trait:ident, $method:ident, $host_fn:ident, $op:tt) => {
        impl $trait for Fr {
            type Output = Fr;

            fn $method(self, rhs: Fr) -> Fr {
                Fr(self.0 $op rhs.0)
            }
        }

        impl $trait<&Fr> for Fr {
            type Output = Fr;

            fn $method(self, rhs: &Fr) -> Fr {
                Fr(self.0.env().crypto().bn254().$host_fn(&self.0, &rhs.0))
            }
        }

        impl $trait<Fr> for &Fr {
            type Output = Fr;

            fn $method(self, rhs: Fr) -> Fr {
                Fr(self.0.env().crypto().bn254().$host_fn(&self.0, &rhs.0))
            }
        }

        impl $trait for &Fr {
            type Output = Fr;

            fn $method(self, rhs: &Fr) -> Fr {
                Fr(self.0.env().crypto().bn254().$host_fn(&self.0, &rhs.0))
            }
        }
    };
}

binop_fr!(Add, add, fr_add, +);
binop_fr!(Sub, sub, fr_sub, -);
binop_fr!(Mul, mul, fr_mul, *);

impl Neg for Fr {
    type Output = Fr;
    fn neg(self) -> Fr {
        Fr::zero(self.0.env()) - &self
    }
}

impl Neg for &Fr {
    type Output = Fr;
    fn neg(self) -> Fr {
        Fr::zero(self.0.env()) - self
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use soroban_sdk::{BytesN, Env};

    #[test]
    fn from_array_equals_the_sdk_conversion() {
        use ruint::aliases::U256;
        use ultrahonk_test_utils::BN254_FR_MODULUS;

        let env = Env::default();
        let one = U256::from(1);
        for word in [
            U256::ZERO.to_be_bytes(),
            one.to_be_bytes(),
            (BN254_FR_MODULUS - one).to_be_bytes(),
            BN254_FR_MODULUS.to_be_bytes(),
            (BN254_FR_MODULUS + one).to_be_bytes(),
            U256::MAX.to_be_bytes(),
            core::array::from_fn(|i| i as u8 + 1),
        ] {
            let expected = Fr(Bn254Fr::from_bytes(BytesN::from_array(&env, &word)));
            assert_eq!(Fr::from_array(&env, &word), expected, "{word:02x?}");
        }
    }

    #[test]
    fn subgroup_size_inv_inverts_the_subgroup_size() {
        let env = Env::default();
        assert_eq!(
            Fr::from_u64(&env, 256) * Fr::subgroup_size_inv(&env),
            Fr::one(&env)
        );
    }

    #[test]
    fn batch_inverse_round_trip() {
        let env = Env::default();
        let inputs = [
            Fr::from_u64(&env, 2),
            Fr::from_u64(&env, 3),
            Fr::from_u64(&env, 5),
        ];
        let mut inverses = [Fr::zero(&env), Fr::zero(&env), Fr::zero(&env)];
        batch_inverse(&inputs, &mut inverses).unwrap();

        for i in 0..3 {
            assert_eq!(&inputs[i] * &inverses[i], Fr::one(&env));
        }
    }

    #[test]
    fn batch_inverse_empty() {
        let inputs: [Fr; 0] = [];
        let mut inverses: [Fr; 0] = [];
        assert_eq!(batch_inverse(&inputs, &mut inverses), Ok(()));
    }

    #[test]
    fn batch_inverse_single() {
        let env = Env::default();
        let inputs = [Fr::from_u64(&env, 42)];
        let mut inverses = [Fr::zero(&env)];
        batch_inverse(&inputs, &mut inverses).unwrap();
        assert_eq!(&inputs[0] * &inverses[0], Fr::one(&env));
    }

    #[test]
    fn batch_inverse_all_equal() {
        let env = Env::default();
        let inputs = [
            Fr::from_u64(&env, 7),
            Fr::from_u64(&env, 7),
            Fr::from_u64(&env, 7),
        ];
        let mut inverses = [Fr::zero(&env), Fr::zero(&env), Fr::zero(&env)];
        batch_inverse(&inputs, &mut inverses).unwrap();

        let expected_inv = Fr::from_u64(&env, 7).inverse();
        for inverse in inverses {
            assert_eq!(inverse, expected_inv);
        }
    }

    #[test]
    fn batch_inverse_zero_element() {
        let env = Env::default();
        let inputs = [Fr::from_u64(&env, 2), Fr::zero(&env), Fr::from_u64(&env, 5)];
        let mut inverses = [Fr::zero(&env), Fr::zero(&env), Fr::zero(&env)];
        assert_eq!(
            batch_inverse(&inputs, &mut inverses),
            Err("denominator is zero")
        );
    }

    #[test]
    fn to_bytes_round_trip() {
        let env = Env::default();
        let fr = Fr(Bn254Fr::from_bytes(bytesn!(
            &env,
            0x0000000000000000000000000000000000000000000000001234567890abcdef
        )));
        let bytes = fr.to_bytes();

        // Big-endian encoding: the value occupies the last 8 bytes.
        assert_eq!(bytes[..24], [0u8; 24]);
        assert_eq!(
            bytes[24..],
            [0x12, 0x34, 0x56, 0x78, 0x90, 0xab, 0xcd, 0xef]
        );
    }
}
