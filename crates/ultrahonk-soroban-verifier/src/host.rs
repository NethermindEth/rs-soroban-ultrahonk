//! The Soroban host as the core's [`Host`]: each method is one host call, with the
//! conversions around it. It checks no caller's input: the core does.

use crate::ec::{host_msm, LHS_G2_BYTES, RHS_G2_BYTES};
use crate::field::{host_inverse, to_u256, Fr, Plain};
use crate::hash::hash32;
use crate::types::{G1Point, FIELD_ELEMENT_SIZE, GROUP_ELEMENT_SIZE};
use soroban_env_common::{Env as _, EnvBase as _};
use soroban_sdk::{
    crypto::bn254::{Bn254G1Affine, Bn254G2Affine},
    unwrap::{UnwrapInfallible, UnwrapOptimized},
    Bytes, BytesN, Env, TryFromVal, Val, U256,
};
use ultrahonk_core::host::Host;
use ultrahonk_core::proof::{Curve, Word};
use ultrahonk_core::public_inputs::PublicInputs;
use ultrahonk_core::shplemini::MAX_MSM_SIZE;
use ultrahonk_core::transcript::Keccak;

/// The Soroban environment's G1 points, Keccak-256, scalar inverse and pairing. The second
/// field is the circuit's public inputs, a `&Bytes`, for the calls that read them, and `()`
/// for the others.
pub(crate) struct SorobanHost<'a, I = ()>(pub(crate) &'a Env, pub(crate) I);

/// The public inputs stay a host object.
impl PublicInputs for SorobanHost<'_, &Bytes> {
    #[inline(always)]
    fn byte_len(&self) -> usize {
        self.1.len() as usize
    }

    #[inline(always)]
    fn read(&self, start: usize, out: &mut [u8]) {
        let stop = start + out.len();
        self.1.slice(start as u32..stop as u32).copy_into_slice(out);
    }
}

impl Keccak for SorobanHost<'_, &Bytes> {
    /// One host Keccak-256 of a host `Bytes`, to which the public inputs are appended as they
    /// are.
    fn hash_first(&mut self, vk_hash: &[u8; FIELD_ELEMENT_SIZE], tail: &[u8]) -> [u8; 32] {
        let mut round0 = Bytes::from_array(self.0, vk_hash);
        round0.append(self.1);
        round0.extend_from_slice(tail);
        hash32(&round0).to_array()
    }

    fn hash(&mut self, data: &[u8]) -> [u8; 32] {
        self.keccak(data)
    }
}

impl<I> Curve for SorobanHost<'_, I> {
    type Point = G1Point;

    /// The host's curve check, which accepts `(0, 0)`. It traps on a coordinate of `p` or more,
    /// so the core tests that first ([`ultrahonk_core::proof::checked_point`]).
    #[inline(always)]
    fn point(&self, x: &Word, y: &Word) -> Option<G1Point> {
        let mut bytes = [0u8; GROUP_ELEMENT_SIZE];
        bytes[..FIELD_ELEMENT_SIZE].copy_from_slice(x);
        bytes[FIELD_ELEMENT_SIZE..].copy_from_slice(y);
        let point = G1Point::from_bytes(self.0, &bytes);
        let on_curve = self.0.crypto().bn254().g1_is_on_curve(point.as_bn254());
        on_curve.then_some(point)
    }

    #[inline(always)]
    fn is_infinity(&self, point: &G1Point) -> bool {
        point.to_bytes() == [0; GROUP_ELEMENT_SIZE]
    }
}

impl<I> Host for SorobanHost<'_, I> {
    type Scalar = U256;

    #[inline(always)]
    fn scalar(&self, s: &Plain) -> U256 {
        to_u256(self.0, s)
    }

    #[inline(always)]
    fn point_bytes(&self, point: &G1Point) -> [u8; 64] {
        point.to_bytes()
    }

    #[inline(always)]
    fn point_from_bytes(&self, bytes: &[u8; 64]) -> G1Point {
        G1Point::from_bytes(self.0, bytes)
    }

    #[inline(always)]
    fn keccak(&mut self, data: &[u8]) -> [u8; 32] {
        hash32(&Bytes::from_slice(self.0, data)).to_array()
    }

    #[inline(always)]
    fn fr_inverse(&mut self, x: &Fr) -> Fr {
        host_inverse(self.0, x)
    }

    /// # Panics
    ///
    /// When the lengths differ or exceed [`MAX_MSM_SIZE`].
    #[inline(always)]
    fn g1_msm(&mut self, points: &[G1Point], scalars: &[Plain]) -> G1Point {
        let n = points.len();
        assert!(n == scalars.len() && n <= MAX_MSM_SIZE, "msm length");
        let mut point_vals = [Val::VOID.to_val(); MAX_MSM_SIZE];
        let mut scalar_vals = [Val::VOID.to_val(); MAX_MSM_SIZE];
        for i in 0..n {
            point_vals[i] = points[i].as_bn254().to_val();
            scalar_vals[i] = to_u256(self.0, &scalars[i]).to_val();
        }
        G1Point::from(host_msm(self.0, &point_vals[..n], &scalar_vals[..n]))
    }

    #[inline(always)]
    fn g1_add(&mut self, a: &G1Point, b: &G1Point) -> G1Point {
        G1Point::from(self.0.crypto().bn254().g1_add(a.as_bn254(), b.as_bn254()))
    }

    #[inline(always)]
    fn g1_mul(&mut self, point: &G1Point, scalar: &U256) -> G1Point {
        let env = self.0;
        let product = env
            .bn254_g1_mul(point.as_bn254().to_object(), scalar.into())
            .unwrap_infallible();
        let product = BytesN::<64>::try_from_val(env, &product).unwrap_optimized();
        G1Point::from(Bn254G1Affine::from_bytes(product))
    }

    #[inline(always)]
    fn pairing_check(&mut self, p0: &G1Point, p1: &G1Point) -> bool {
        pairing_check(self.0, p0.as_bn254(), p1.as_bn254())
    }
}

/// Pairing product check e(P0, rhs_g2) * e(P1, lhs_g2) == 1
///
/// bb v6.1.0: honk_contract.hpp, pairing
pub(crate) fn pairing_check(env: &Env, p0: &Bn254G1Affine, p1: &Bn254G1Affine) -> bool {
    let g1s = env
        .vec_new_from_slice(&[p0.to_val(), p1.to_val()])
        .unwrap_infallible();
    let g2s = env
        .vec_new_from_slice(&[
            Bn254G2Affine::from_array(env, &RHS_G2_BYTES).to_val(),
            Bn254G2Affine::from_array(env, &LHS_G2_BYTES).to_val(),
        ])
        .unwrap_infallible();
    env.bn254_multi_pairing_check(g1s, g2s)
        .unwrap_infallible()
        .into()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The trait's group operations agree with the SDK's on small multiples of the generator.
    #[test]
    fn group_operations_match_the_sdk() {
        let env = Env::default();
        let host = &mut SorobanHost(&env, ());
        let g = G1Point::generator(&env);
        let two = Fr::from_u64(2).to_plain();
        let three = Fr::from_u64(3).to_plain();
        let doubled = host.g1_add(&g, &g);
        assert_eq!(host.g1_mul(&g, &host.scalar(&two)), doubled);
        let tripled = host.g1_add(&doubled, &g);
        assert_eq!(
            host.g1_msm(&[g.clone(), g.clone()], &[two, Fr::from_u64(1).to_plain()]),
            tripled
        );
        assert_eq!(host.g1_mul(&g, &host.scalar(&three)), tripled);
        assert_eq!(host.point_bytes(&g), g.to_bytes());
        assert!(host.pairing_check(&G1Point::infinity(&env), &G1Point::infinity(&env)));
        let x = Fr::from_u64(7);
        assert_eq!(
            x.checked_inverse(host.fr_inverse(&x)),
            Some(host.fr_inverse(&x))
        );
        let empty: [u8; 0] = [];
        assert_eq!(host.keccak(&empty)[0], 0xc5);
    }

    /// The host's result `g - g` has the bytes that a proof uses for the point at infinity.
    #[test]
    fn a_host_result_can_be_at_infinity() {
        let env = Env::default();
        let host = &mut SorobanHost(&env, ());
        let g = G1Point::generator(&env);
        let sum = host.g1_add(&g, &g.negate(&env));
        assert!(host.is_infinity(&sum) && !host.is_infinity(&g));
        assert_eq!(host.point(&[0; 32], &[0; 32]), Some(sum));
    }

    /// `g1_msm` gives the host every term, those at infinity included.
    #[test]
    fn g1_msm_keeps_terms_at_infinity() {
        let env = Env::default();
        let host = &mut SorobanHost(&env, ());
        let g = G1Point::generator(&env);
        let three = Fr::from_u64(3).to_plain();
        let points = [G1Point::infinity(&env), g.clone(), G1Point::infinity(&env)];
        let scalars = [
            Fr::from_u64(5).to_plain(),
            three.clone(),
            Fr::from_u64(7).to_plain(),
        ];
        env.cost_estimate().budget().reset_unlimited();
        let sum = host.g1_msm(&points, &scalars);
        let terms = env
            .cost_estimate()
            .budget()
            .tracker(soroban_sdk::xdr::ContractCostType::Bn254G1Msm)
            .inputs;
        assert_eq!(terms, Some(3));
        assert_eq!(sum, host.g1_msm(&[g], &[three]));
    }
}
