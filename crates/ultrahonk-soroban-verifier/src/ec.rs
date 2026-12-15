use crate::field::Fr;
use crate::types::G1Point;
use soroban_sdk::{
    crypto::bn254::{Bn254Fr, Bn254G1Affine, Bn254G2Affine},
    Env, Vec,
};

/// Standard BN254 G2 generator point `[1]_2`.
///
/// bb v6.1.0: honk_contract.hpp, pairing
///
/// The four 32-byte limbs are the canonical Ethereum BN254 precompile
/// encoding: x₁, x₀, y₁, y₀ (each big-endian).
const RHS_G2_BYTES: [u8; 128] = [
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
const LHS_G2_BYTES: [u8; 128] = [
    0x26, 0x0e, 0x01, 0xb2, 0x51, 0xf6, 0xf1, 0xc7, 0xe7, 0xff, 0x4e, 0x58, 0x07, 0x91, 0xde, 0xe8,
    0xea, 0x51, 0xd8, 0x7a, 0x35, 0x8e, 0x03, 0x8b, 0x4e, 0xfe, 0x30, 0xfa, 0xc0, 0x93, 0x83, 0xc1,
    0x01, 0x18, 0xc4, 0xd5, 0xb8, 0x37, 0xbc, 0xc2, 0xbc, 0x89, 0xb5, 0xb3, 0x98, 0xb5, 0x97, 0x4e,
    0x9f, 0x59, 0x44, 0x07, 0x3b, 0x32, 0x07, 0x8b, 0x7e, 0x23, 0x1f, 0xec, 0x93, 0x88, 0x83, 0xb0,
    0x04, 0xfc, 0x63, 0x69, 0xf7, 0x11, 0x0f, 0xe3, 0xd2, 0x51, 0x56, 0xc1, 0xbb, 0x9a, 0x72, 0x85,
    0x9c, 0xf2, 0xa0, 0x46, 0x41, 0xf9, 0x9b, 0xa4, 0xee, 0x41, 0x3c, 0x80, 0xda, 0x6a, 0x5f, 0xe4,
    0x22, 0xfe, 0xbd, 0xa3, 0xc0, 0xc0, 0x63, 0x2a, 0x56, 0x47, 0x5b, 0x42, 0x14, 0xe5, 0x61, 0x5e,
    0x11, 0xe6, 0xdd, 0x3f, 0x96, 0xe6, 0xce, 0xa2, 0x85, 0x4a, 0x87, 0xd4, 0xda, 0xcc, 0x5e, 0x55,
];

/// Uncompressed G1 point at infinity (64 zero bytes), Ethereum order x||y.
const G1_INFINITY_AFFINE_BYTES: [u8; 64] = [0u8; 64];

#[inline(always)]
pub(crate) fn rhs_g2_affine(env: &Env) -> Bn254G2Affine {
    Bn254G2Affine::from_array(env, &RHS_G2_BYTES)
}

#[inline(always)]
pub(crate) fn lhs_g2_affine(env: &Env) -> Bn254G2Affine {
    Bn254G2Affine::from_array(env, &LHS_G2_BYTES)
}

/// Multi-scalar multiplication on G1: ∑ sᵢ·Cᵢ
///
/// Thin shim over the host-native `Bn254::g1_msm` which dispatches to a
/// Pippenger-style multi-scalar multiplication in a single host boundary
/// crossing. Zero-scalar terms are filtered out before the host call because
/// the `Bn254G1Msm` budget cost is charged per input term — skipping them
/// trims both compute and metered budget. Falls back to the point at infinity
/// for empty input because the host's `bn254_g1_msm` returns `InvalidInput`
/// on empty vectors.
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
    let mut vp: Vec<Bn254G1Affine> = Vec::new(env);
    let mut vs: Vec<Bn254Fr> = Vec::new(env);
    for (c, s) in coms.iter().zip(scalars.iter()) {
        if *s == zero {
            continue;
        }
        vp.push_back(c.0.clone());
        vs.push_back(s.0.clone());
    }
    if vp.is_empty() {
        return Ok(Bn254G1Affine::from_array(env, &G1_INFINITY_AFFINE_BYTES));
    }
    Ok(env.crypto().bn254().g1_msm(vp, vs))
}

/// Pairing product check e(P0, rhs_g2) * e(P1, lhs_g2) == 1
///
/// bb v6.1.0: honk_contract.hpp, pairing
#[inline(always)]
pub(crate) fn pairing_check(env: &Env, p0: &Bn254G1Affine, p1: &Bn254G1Affine) -> bool {
    let mut g1s: Vec<Bn254G1Affine> = Vec::new(env);
    g1s.push_back(p0.clone());
    g1s.push_back(p1.clone());
    let mut g2s: Vec<Bn254G2Affine> = Vec::new(env);
    g2s.push_back(rhs_g2_affine(env));
    g2s.push_back(lhs_g2_affine(env));
    env.crypto().bn254().pairing_check(g1s, g2s)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::BN254_FP_MODULUS_BE;
    use ultrahonk_test_utils::{Fixture, Flavour as FixtureFlavour};

    /// bb v6.1.0: honk_contract.hpp, pairing, "Fixed G2 point" words.
    const BB_RHS_G2_WORDS: [[u8; 32]; 4] = [
        [
            0x19, 0x8e, 0x93, 0x93, 0x92, 0x0d, 0x48, 0x3a, 0x72, 0x60, 0xbf, 0xb7, 0x31, 0xfb,
            0x5d, 0x25, 0xf1, 0xaa, 0x49, 0x33, 0x35, 0xa9, 0xe7, 0x12, 0x97, 0xe4, 0x85, 0xb7,
            0xae, 0xf3, 0x12, 0xc2,
        ],
        [
            0x18, 0x00, 0xde, 0xef, 0x12, 0x1f, 0x1e, 0x76, 0x42, 0x6a, 0x00, 0x66, 0x5e, 0x5c,
            0x44, 0x79, 0x67, 0x43, 0x22, 0xd4, 0xf7, 0x5e, 0xda, 0xdd, 0x46, 0xde, 0xbd, 0x5c,
            0xd9, 0x92, 0xf6, 0xed,
        ],
        [
            0x09, 0x06, 0x89, 0xd0, 0x58, 0x5f, 0xf0, 0x75, 0xec, 0x9e, 0x99, 0xad, 0x69, 0x0c,
            0x33, 0x95, 0xbc, 0x4b, 0x31, 0x33, 0x70, 0xb3, 0x8e, 0xf3, 0x55, 0xac, 0xda, 0xdc,
            0xd1, 0x22, 0x97, 0x5b,
        ],
        [
            0x12, 0xc8, 0x5e, 0xa5, 0xdb, 0x8c, 0x6d, 0xeb, 0x4a, 0xab, 0x71, 0x80, 0x8d, 0xcb,
            0x40, 0x8f, 0xe3, 0xd1, 0xe7, 0x69, 0x0c, 0x43, 0xd3, 0x7b, 0x4c, 0xe6, 0xcc, 0x01,
            0x66, 0xfa, 0x7d, 0xaa,
        ],
    ];

    /// bb v6.1.0: honk_contract.hpp, pairing, "G2 point from VK" words.
    const BB_LHS_G2_WORDS: [[u8; 32]; 4] = [
        [
            0x26, 0x0e, 0x01, 0xb2, 0x51, 0xf6, 0xf1, 0xc7, 0xe7, 0xff, 0x4e, 0x58, 0x07, 0x91,
            0xde, 0xe8, 0xea, 0x51, 0xd8, 0x7a, 0x35, 0x8e, 0x03, 0x8b, 0x4e, 0xfe, 0x30, 0xfa,
            0xc0, 0x93, 0x83, 0xc1,
        ],
        [
            0x01, 0x18, 0xc4, 0xd5, 0xb8, 0x37, 0xbc, 0xc2, 0xbc, 0x89, 0xb5, 0xb3, 0x98, 0xb5,
            0x97, 0x4e, 0x9f, 0x59, 0x44, 0x07, 0x3b, 0x32, 0x07, 0x8b, 0x7e, 0x23, 0x1f, 0xec,
            0x93, 0x88, 0x83, 0xb0,
        ],
        [
            0x04, 0xfc, 0x63, 0x69, 0xf7, 0x11, 0x0f, 0xe3, 0xd2, 0x51, 0x56, 0xc1, 0xbb, 0x9a,
            0x72, 0x85, 0x9c, 0xf2, 0xa0, 0x46, 0x41, 0xf9, 0x9b, 0xa4, 0xee, 0x41, 0x3c, 0x80,
            0xda, 0x6a, 0x5f, 0xe4,
        ],
        [
            0x22, 0xfe, 0xbd, 0xa3, 0xc0, 0xc0, 0x63, 0x2a, 0x56, 0x47, 0x5b, 0x42, 0x14, 0xe5,
            0x61, 0x5e, 0x11, 0xe6, 0xdd, 0x3f, 0x96, 0xe6, 0xce, 0xa2, 0x85, 0x4a, 0x87, 0xd4,
            0xda, 0xcc, 0x5e, 0x55,
        ],
    ];

    fn be32(b: &[u8]) -> [u8; 32] {
        let mut o = [0u8; 32];
        o.copy_from_slice(b);
        o
    }

    /// Subtract big-endian 32-byte `b` from `a` (both < p). Used to compute p - y.
    fn sub_be(a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
        let mut out = [0u8; 32];
        let mut borrow = 0i16;
        for i in (0..32).rev() {
            let mut d = a[i] as i16 - b[i] as i16 - borrow;
            if d < 0 {
                d += 256;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out[i] = d as u8;
        }
        out
    }

    #[test]
    fn g2_constants_equal_bb() {
        assert_eq!(RHS_G2_BYTES.to_vec(), BB_RHS_G2_WORDS.concat());
        assert_eq!(LHS_G2_BYTES.to_vec(), BB_LHS_G2_WORDS.concat());
    }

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

        // Explicitly: the SRS element is not the generator's negation.
        let neg_y1 = sub_be(&BN254_FP_MODULUS_BE, &be32(&gen[64..96]));
        let neg_y0 = sub_be(&BN254_FP_MODULUS_BE, &be32(&gen[96..128]));
        let is_negated_generator =
            gen[0..64] == srs[0..64] && srs[64..96] == neg_y1 && srs[96..128] == neg_y0;
        assert!(
            !is_negated_generator,
            "LHS_G2_BYTES must be the SRS element [x]_2, not the negated generator -[1]_2"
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

    #[test]
    fn g1_msm_rejects_length_mismatch() {
        let env = Env::default();
        let g = G1Point::generator(&env);
        let one = Fr::one(&env);
        let result = g1_msm(&env, &[g.clone(), g], &[one.clone(), one.clone(), one]);
        assert!(matches!(result, Err("msm len mismatch")));
    }

    #[test]
    fn pairing_check_on_identity_is_true() {
        let env = Env::default();
        let o = G1Point::infinity(&env);
        assert!(pairing_check(&env, o.as_bn254(), o.as_bn254()));
    }

    #[test]
    fn pairing_check_on_generator_pair_is_false() {
        let env = Env::default();
        let g = G1Point::generator(&env);
        assert!(!pairing_check(&env, g.as_bn254(), g.as_bn254()));
    }

    /// bb's (P0, P1) passes and (P1, P0) does not, so the two G1 inputs and the two
    /// G2 points are each paired in bb's order. The identity and generator pairs
    /// above cannot show this: they give the same result in either order.
    #[test]
    fn pairing_check_takes_bbs_pair_in_order() {
        let env = Env::default();
        for flavour in [FixtureFlavour::NonZk, FixtureFlavour::Zk] {
            let reference = Fixture::load("identity", flavour).reference;
            let point = |name| G1Point::try_from_bytes(&env, &reference.point(name)).unwrap();
            let (p0, p1) = (point("shplemini.P0"), point("shplemini.P1"));
            assert!(
                pairing_check(&env, p0.as_bn254(), p1.as_bn254()),
                "{flavour:?}"
            );
            assert!(
                !pairing_check(&env, p1.as_bn254(), p0.as_bn254()),
                "{flavour:?}"
            );
        }
    }
}
