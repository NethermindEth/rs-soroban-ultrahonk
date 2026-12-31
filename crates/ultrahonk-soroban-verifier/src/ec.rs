use crate::field::Fr;
use crate::types::G1Point;
use soroban_sdk::{
    crypto::bn254::{Bn254Fr, Bn254G1Affine},
    Env, Vec,
};

/// Standard BN254 G2 generator point `[1]_2`.
///
/// bb v6.1.0: honk_contract.hpp, pairing
///
/// The four 32-byte limbs are the canonical Ethereum BN254 precompile
/// encoding: x₁, x₀, y₁, y₀ (each big-endian).
pub(crate) const RHS_G2_BYTES: [u8; 128] = [
    0x19, 0x8e, 0x93, 0x93, 0x92, 0x0d, 0x48, 0x3a, 0x72, 0x60, 0xbf, 0xb7, 0x31, 0xfb, 0x5d, 0x25,
    0xf1, 0xaa, 0x49, 0x33, 0x35, 0xa9, 0xe7, 0x12, 0x97, 0xe4, 0x85, 0xb7, 0xae, 0xf3, 0x12, 0xc2,
    0x18, 0x00, 0xde, 0xef, 0x12, 0x1f, 0x1e, 0x76, 0x42, 0x6a, 0x00, 0x66, 0x5e, 0x5c, 0x44, 0x79,
    0x67, 0x43, 0x22, 0xd4, 0xf7, 0x5e, 0xda, 0xdd, 0x46, 0xde, 0xbd, 0x5c, 0xd9, 0x92, 0xf6, 0xed,
    0x09, 0x06, 0x89, 0xd0, 0x58, 0x5f, 0xf0, 0x75, 0xec, 0x9e, 0x99, 0xad, 0x69, 0x0c, 0x33, 0x95,
    0xbc, 0x4b, 0x31, 0x33, 0x70, 0xb3, 0x8e, 0xf3, 0x55, 0xac, 0xda, 0xdc, 0xd1, 0x22, 0x97, 0x5b,
    0x12, 0xc8, 0x5e, 0xa5, 0xdb, 0x8c, 0x6d, 0xeb, 0x4a, 0xab, 0x71, 0x80, 0x8d, 0xcb, 0x40, 0x8f,
    0xe3, 0xd1, 0xe7, 0x69, 0x0c, 0x43, 0xd3, 0x7b, 0x4c, 0xe6, 0xcc, 0x01, 0x66, 0xfa, 0x7d, 0xaa,
];

/// The structured-reference-string G2 element `[x]_2` (Barretenberg's `vk.g2_x`).
///
/// This is NOT the negated generator `-[1]_2`: negation preserves the x-coordinate,
/// and this constant's x differs from `RHS_G2_BYTES` entirely, so it is a different
/// point. The KZG check negates on the G1 side instead (the second G1 argument is
/// `-Q`, the negated KZG quotient commitment), so the G2 element paired with it is
/// un-negated.
///
/// bb v6.1.0: honk_contract.hpp, pairing
pub(crate) const LHS_G2_BYTES: [u8; 128] = [
    0x26, 0x0e, 0x01, 0xb2, 0x51, 0xf6, 0xf1, 0xc7, 0xe7, 0xff, 0x4e, 0x58, 0x07, 0x91, 0xde, 0xe8,
    0xea, 0x51, 0xd8, 0x7a, 0x35, 0x8e, 0x03, 0x8b, 0x4e, 0xfe, 0x30, 0xfa, 0xc0, 0x93, 0x83, 0xc1,
    0x01, 0x18, 0xc4, 0xd5, 0xb8, 0x37, 0xbc, 0xc2, 0xbc, 0x89, 0xb5, 0xb3, 0x98, 0xb5, 0x97, 0x4e,
    0x9f, 0x59, 0x44, 0x07, 0x3b, 0x32, 0x07, 0x8b, 0x7e, 0x23, 0x1f, 0xec, 0x93, 0x88, 0x83, 0xb0,
    0x04, 0xfc, 0x63, 0x69, 0xf7, 0x11, 0x0f, 0xe3, 0xd2, 0x51, 0x56, 0xc1, 0xbb, 0x9a, 0x72, 0x85,
    0x9c, 0xf2, 0xa0, 0x46, 0x41, 0xf9, 0x9b, 0xa4, 0xee, 0x41, 0x3c, 0x80, 0xda, 0x6a, 0x5f, 0xe4,
    0x22, 0xfe, 0xbd, 0xa3, 0xc0, 0xc0, 0x63, 0x2a, 0x56, 0x47, 0x5b, 0x42, 0x14, 0xe5, 0x61, 0x5e,
    0x11, 0xe6, 0xdd, 0x3f, 0x96, 0xe6, 0xce, 0xa2, 0x85, 0x4a, 0x87, 0xd4, 0xda, 0xcc, 0x5e, 0x55,
];

/// Multi-scalar multiplication on G1: ∑ sᵢ·Cᵢ
///
/// The host charges per term, so skip zero scalars and points at infinity.
/// Both contribute the identity. If no terms remain, return the identity
/// directly because the host rejects empty vectors.
///
/// bb v6.1.0: honk_contract.hpp, batchMul
#[inline(always)]
pub(crate) fn g1_msm(
    env: &Env,
    coms: &[G1Point],
    scalars: &[Fr],
) -> Result<Bn254G1Affine, &'static str> {
    if coms.len() != scalars.len() {
        return Err("msm len mismatch");
    }
    let zero = Fr::zero(env);
    let infinity = G1Point::infinity(env);
    let mut vp: Vec<Bn254G1Affine> = Vec::new(env);
    let mut vs: Vec<Bn254Fr> = Vec::new(env);
    for (c, s) in coms.iter().zip(scalars.iter()) {
        if *s == zero || *c == infinity {
            continue;
        }
        vp.push_back(c.0.clone());
        vs.push_back(s.0.clone());
    }
    if vp.is_empty() {
        return Ok(infinity.0);
    }
    Ok(env.crypto().bn254().g1_msm(vp, vs))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{hash::hash_to_fr, Flavour};
    use core::array;
    use soroban_sdk::xdr::ContractCostType::Bn254G1Msm;
    use soroban_sdk::Bytes;

    /// The two fixed G2 constants must remain distinct points, and the SRS element must
    /// not be the negated generator. If someone "corrects" `LHS_G2_BYTES` to -[1]_2 this
    /// test fails rather than the pairing silently changing meaning.
    #[test]
    fn g2_constants_are_distinct_points_not_negations() {
        // Byte layout per constant: x1 || x0 || y1 || y0, each 32 bytes big-endian.
        let gen = RHS_G2_BYTES;
        let srs = LHS_G2_BYTES;

        // Negation preserves x. If the SRS element were +/- the generator, its x would match.
        assert_ne!(
            gen[0..64],
            srs[0..64],
            "SRS G2 element must not share the generator's x-coordinate; if it did, it \
             could plausibly be +/-[1]_2 and the LHS_G2_BYTES label would be defensible"
        );
    }

    #[test]
    fn g1_msm_with_only_zero_scalars_is_identity() {
        let env = Env::default();
        let g = G1Point::generator(&env);
        let zero = Fr::zero(&env);
        let sum = g1_msm(&env, &[g.clone(), g], &[zero.clone(), zero]).expect("equal lengths");
        assert_eq!(G1Point(sum).to_bytes(), [0u8; 64]);
    }

    #[test]
    fn g1_msm_skips_zero_scalar_terms() {
        let env = Env::default();
        let g = G1Point::generator(&env);
        let three = Fr::from_u64(&env, 3);
        let expected = G1Point(env.crypto().bn254().g1_mul(g.as_bn254(), &three.0)).to_bytes();
        let with_zero = g1_msm(
            &env,
            &[g.clone(), g.clone()],
            &[three.clone(), Fr::zero(&env)],
        )
        .expect("equal lengths");
        let without = g1_msm(&env, &[g], &[three]).expect("equal lengths");
        assert_eq!(G1Point(with_zero).to_bytes(), expected);
        assert_eq!(G1Point(without).to_bytes(), expected);
    }

    fn batch_mul(env: &Env, points: &[G1Point], scalars: &[Fr]) -> Bn254G1Affine {
        let bn254 = env.crypto().bn254();
        let mut sum = G1Point::infinity(env).0;
        for (point, scalar) in points.iter().zip(scalars) {
            sum = bn254.g1_add(&sum, &bn254.g1_mul(&point.0, &scalar.0));
        }
        sum
    }

    #[test]
    fn g1_msm_matches_unfiltered_batch_mul() {
        const N: usize = Flavour::NonZk.msm_size(12); // tornado
        let env = Env::default();
        env.cost_estimate().budget().reset_unlimited();
        let infinity = G1Point::infinity(&env);
        assert_eq!(g1_msm(&env, &[], &[]), Ok(infinity.0.clone()));

        let g = G1Point::generator(&env);
        let points: [G1Point; N] = array::from_fn(|i| match i % 3 {
            0 => infinity.clone(),
            1 => g.clone(),
            _ => {
                let k = Fr::from_u64(&env, i as u64);
                G1Point(env.crypto().bn254().g1_mul(&g.0, &k.0))
            }
        });
        let scalars: [Fr; N] = array::from_fn(|i| match i % 4 {
            0 => Fr::zero(&env),
            1 => Fr::one(&env),
            2 => Fr::minus_one(&env),
            _ => hash_to_fr(&Bytes::from_array(&env, &(i as u64).to_be_bytes())),
        });

        // The first 12 offsets cover every pairing of point and scalar kinds.
        for len in [1, 2, 3, 4, 5, 6, N] {
            for (offset, (ps, ss)) in points
                .windows(len)
                .zip(scalars.windows(len))
                .take(12)
                .enumerate()
            {
                assert_eq!(
                    g1_msm(&env, ps, ss),
                    Ok(batch_mul(&env, ps, ss)),
                    "len={len}, offset={offset}"
                );
            }
        }
    }

    #[test]
    fn g1_msm_skips_points_at_infinity() {
        let env = Env::default();
        let g = G1Point::generator(&env);
        let points = [g.clone(), G1Point::infinity(&env), g.clone(), g.clone()];
        let scalars = [1, 5, 2, 0].map(|s| Fr::from_u64(&env, s));
        let three = Fr::from_u64(&env, 3);
        let expected = env.crypto().bn254().g1_mul(g.as_bn254(), &three.0);

        let sum = g1_msm(&env, &points, &scalars).expect("equal lengths");
        assert_eq!(sum, expected);
        let msm = env.cost_estimate().budget().tracker(Bn254G1Msm);
        assert_eq!(msm.iterations, 1);
        assert_eq!(msm.inputs, Some(2));
    }

    #[test]
    fn g1_msm_with_only_points_at_infinity_skips_host_call() {
        let env = Env::default();
        let infinity = G1Point::infinity(&env);
        let points = [infinity.clone(), infinity.clone()];
        let scalars = [Fr::one(&env), Fr::from_u64(&env, 2)];

        let sum = g1_msm(&env, &points, &scalars).expect("equal lengths");
        assert_eq!(sum, infinity.0);
        let msm = env.cost_estimate().budget().tracker(Bn254G1Msm);
        assert_eq!(msm.iterations, 0);
    }

    #[test]
    fn g1_msm_rejects_length_mismatch() {
        let env = Env::default();
        let g = G1Point::generator(&env);
        let one = Fr::one(&env);
        let result = g1_msm(&env, &[g.clone(), g], &[one.clone(), one.clone(), one]);
        assert!(matches!(result, Err("msm len mismatch")));
    }
}
