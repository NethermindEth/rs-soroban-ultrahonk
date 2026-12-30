//! Shared types and constants for the UltraHonk verifier.
//!
//! The layouts follow Barretenberg 6.1.0 and cover both proof flavours of its
//! Keccak verifier: `UltraKeccakFlavor` (non-ZK) and `UltraKeccakZKFlavor`.
//! Every stage of the verifier reads its indices from this module, so a
//! constant or a `Wire` position changed here changes all of them together.
//!
//! BB reference (v6.1.0): `dsl/acir_proofs/honk_contract.hpp` and
//! `honk_zk_contract.hpp` for the constants, the `WIRE` enum and the structs;
//! `flavor/generated/ultra_flavor_generated.hpp` for the entity order.

#[cfg(test)]
use crate::field::Fr;
use soroban_sdk::crypto::bn254::Bn254G1Affine;
use soroban_sdk::Env;
#[cfg(test)]
use ultrahonk_core::point::negate_y;
#[cfg(test)]
pub(crate) use ultrahonk_core::types::{
    RelationParameters, Transcript, BATCHED_RELATION_PARTIAL_LENGTH, LIBRA_COMMITMENTS,
    LIBRA_EVALUATIONS, NUMBER_OF_ALPHAS, NUMBER_OF_ENTITIES_ZK, NUM_MASKING_POLYNOMIALS,
    PAIRING_POINTS_SIZE, ZK_BATCHED_RELATION_PARTIAL_LENGTH,
};
pub(crate) use ultrahonk_core::types::{
    Wire, CONST_PROOF_SIZE_LOG_N, FIELD_ELEMENT_SIZE, GROUP_ELEMENT_SIZE, NUMBER_OF_ENTITIES,
    NUMBER_OF_PRECOMPUTED_ENTITIES, NUMBER_OF_WITNESS_ENTITIES, NUMBER_TO_BE_SHIFTED,
    NUMBER_UNSHIFTED,
};

const _: () = {
    assert!(Wire::QPoseidon2Internal.index() + 1 == NUMBER_OF_PRECOMPUTED_ENTITIES);
    assert!(Wire::LookupReadTags.index() + 1 == NUMBER_UNSHIFTED);
    assert!(Wire::ZPermShift.index() + 1 == NUMBER_OF_ENTITIES);
    assert!(NUMBER_UNSHIFTED + NUMBER_TO_BE_SHIFTED == NUMBER_OF_ENTITIES);
    assert!(NUMBER_OF_PRECOMPUTED_ENTITIES + NUMBER_OF_WITNESS_ENTITIES == NUMBER_UNSHIFTED);
};

/// A BN254 G1 point in affine coordinates.
///
/// Thin wrapper around the Soroban host type `Bn254G1Affine`.
///
/// BB: `curve::BN254::AffineElement`
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct G1Point(Bn254G1Affine);

impl From<Bn254G1Affine> for G1Point {
    #[inline(always)]
    fn from(point: Bn254G1Affine) -> Self {
        Self(point)
    }
}

impl G1Point {
    #[inline(always)]
    pub(crate) fn as_bn254(&self) -> &Bn254G1Affine {
        &self.0
    }

    /// [`Self::from_bytes`] of two coordinates.
    #[cfg(test)]
    pub(crate) fn from_xy(env: &Env, x: &[u8; 32], y: &[u8; 32]) -> Self {
        let mut bytes: [u8; 64] = [0u8; 64];
        bytes[..32].copy_from_slice(x);
        bytes[32..].copy_from_slice(y);
        Self::from_bytes(env, &bytes)
    }

    /// The point with the 64 bytes `x || y`, checked as the parsers check it: `None` when a
    /// coordinate is `p` or more or the point is not on the curve.
    #[cfg(test)]
    pub(crate) fn try_from_bytes(env: &Env, bytes: &[u8; 64]) -> Option<Self> {
        let x = bytes[..32].try_into().expect("x");
        let y = bytes[32..].try_into().expect("y");
        ultrahonk_core::proof::checked_point(&crate::host::SorobanHost(env, ()), x, y)
    }

    /// Unchecked. Crate-internal only: it performs no range or curve validation, so
    /// exposing it would let a consumer build a point from untrusted bytes and reach
    /// the host operations without the checks audit finding L-04 exists to add. Use
    /// [`ultrahonk_core::proof::checked_point`] for anything derived from caller-supplied data.
    #[inline(always)]
    pub(crate) fn from_bytes(env: &Env, bytes: &[u8; 64]) -> Self {
        Self(Bn254G1Affine::from_array(env, bytes))
    }

    #[inline(always)]
    pub(crate) fn to_bytes(&self) -> [u8; 64] {
        self.0.to_array()
    }

    /// `-self`, as `(x, p - y)`, or `(0, 0)` for `(0, 0)`. `self` must be on the curve or
    /// at infinity, so that `y` is below `p`.
    #[cfg(test)]
    pub(crate) fn negate(&self, env: &Env) -> Self {
        let mut bytes = self.to_bytes();
        let y = negate_y(bytes[32..].try_into().expect("y"));
        bytes[32..].copy_from_slice(&y);
        Self::from_bytes(env, &bytes)
    }

    /// bb and the host both encode infinity as `(0, 0)`.
    #[inline(always)]
    pub(crate) fn infinity(env: &Env) -> Self {
        Self::from_bytes(env, &[0; GROUP_ELEMENT_SIZE])
    }

    #[cfg(test)]
    pub(crate) fn generator(env: &Env) -> Self {
        let mut x = [0u8; 32];
        let mut y = [0u8; 32];
        x[31] = 1;
        y[31] = 2;
        G1Point::from_xy(env, &x, &y)
    }
}

/// Verification key of a bb 6.1 Keccak circuit. Both flavours use the same
/// key.
///
/// The binary key is three 32-byte big-endian integers followed by 28 G1
/// commitments of 64 bytes each (`x || y`), 1,888 bytes in total.
///
/// BB: `NativeVerificationKey_` in `flavor/flavor.hpp`, whose
/// `to_field_elements` gives the field order.
pub(crate) type VerificationKey = ultrahonk_core::vk::VerificationKey<G1Point>;

/// The key in bb's byte layout, the inverse of the vk reader.
#[cfg(test)]
pub(crate) trait VkBytes {
    fn to_bytes(&self) -> Vec<u8>;
}

#[cfg(test)]
impl VkBytes for VerificationKey {
    fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for word in [
            self.log_circuit_size,
            self.num_public_inputs,
            self.pub_inputs_offset,
        ] {
            out.extend([0u8; 24]);
            out.extend(word.to_be_bytes());
        }
        for point in &self.commitments {
            out.extend(point.to_bytes());
        }
        out
    }
}

/// A parsed UltraHonk proof of either flavour, with host points. The core parses it; see
/// [`ultrahonk_core::proof::Proof`].
#[cfg(test)]
pub(crate) type Proof = ultrahonk_core::proof::Proof<G1Point>;

/// The fields a ZK proof carries in addition to those of a non-ZK proof.
#[cfg(test)]
pub(crate) type ZkProof = ultrahonk_core::proof::ZkProof<G1Point>;

/// The proof in bb's byte order, the inverse of `load_proof`.
#[cfg(test)]
pub(crate) trait ProofBytes {
    /// The bytes of a proof for a circuit of `log_n` rounds.
    fn to_bytes(&self, log_n: usize) -> Vec<u8>;
}

#[cfg(test)]
impl ProofBytes for Proof {
    fn to_bytes(&self, log_n: usize) -> Vec<u8> {
        fn frs<'a>(out: &mut Vec<u8>, values: impl IntoIterator<Item = &'a Fr>) {
            for value in values {
                out.extend(value.to_bytes());
            }
        }
        fn g1s<'a>(out: &mut Vec<u8>, points: impl IntoIterator<Item = &'a G1Point>) {
            for point in points {
                out.extend(point.to_bytes());
            }
        }

        let zk = self.zk.as_ref();
        let coefficients = if zk.is_some() { 9 } else { 8 };
        let mut out = Vec::new();

        frs(&mut out, &self.pairing_point_object);
        g1s(&mut out, zk.map(|zk| &zk.gemini_masking_poly));
        g1s(
            &mut out,
            [
                &self.w1,
                &self.w2,
                &self.w3,
                &self.lookup_read_counts,
                &self.lookup_read_tags,
                &self.w4,
                &self.lookup_inverses,
                &self.z_perm,
            ],
        );
        g1s(&mut out, zk.map(|zk| &zk.libra_commitments[0]));
        let plains = zk.map(|zk| &zk.libra_sum).into_iter().chain(
            self.sumcheck_univariates[..log_n]
                .iter()
                .flat_map(|round| &round[..coefficients]),
        );
        for value in plains {
            out.extend(value.to_bytes());
        }
        frs(&mut out, zk.map(|zk| &zk.gemini_masking_eval));
        frs(&mut out, &self.sumcheck_evaluations);
        frs(&mut out, zk.map(|zk| &zk.libra_evaluation));
        g1s(
            &mut out,
            zk.iter().flat_map(|zk| &zk.libra_commitments[1..]),
        );
        g1s(&mut out, &self.gemini_fold_comms[..log_n - 1]);
        frs(&mut out, &self.gemini_a_evaluations[..log_n]);
        frs(&mut out, zk.iter().flat_map(|zk| &zk.libra_poly_evals));
        g1s(&mut out, [&self.shplonk_q, &self.kzg_quotient]);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ultrahonk_core::point::FP_MODULUS_BE;
    use ultrahonk_core::proof::fr_is_canonical;

    #[test]
    fn test_utils_constants_match_the_crate() {
        use ultrahonk_test_utils as tu;
        assert_eq!(tu::BN254_FP_MODULUS.to_be_bytes::<32>(), FP_MODULUS_BE);
        let r = tu::BN254_FR_MODULUS;
        let one = ruint::aliases::U256::ONE;
        assert!(!fr_is_canonical(&r.to_be_bytes()));
        assert!(fr_is_canonical(&(r - one).to_be_bytes()));
        assert_eq!(tu::WORD, FIELD_ELEMENT_SIZE);
        assert_eq!(
            tu::BATCHED_RELATION_PARTIAL_LENGTH,
            BATCHED_RELATION_PARTIAL_LENGTH
        );
        assert_eq!(
            tu::ZK_BATCHED_RELATION_PARTIAL_LENGTH,
            ZK_BATCHED_RELATION_PARTIAL_LENGTH
        );
        assert_eq!(tu::NUMBER_OF_ENTITIES, NUMBER_OF_ENTITIES);
        assert_eq!(tu::NUMBER_OF_ENTITIES_ZK, NUMBER_OF_ENTITIES_ZK);
        assert_eq!(
            tu::NUMBER_OF_PRECOMPUTED_ENTITIES,
            NUMBER_OF_PRECOMPUTED_ENTITIES
        );
        assert_eq!(tu::PAIRING_POINTS_SIZE, PAIRING_POINTS_SIZE);
        assert_eq!(tu::LIBRA_EVALUATIONS, LIBRA_EVALUATIONS);
    }

    #[test]
    fn infinity_matches_the_host() {
        let env = Env::default();
        let bn254 = env.crypto().bn254();
        let g = G1Point::generator(&env).0;
        let infinity = G1Point::infinity(&env);

        assert_eq!(bn254.g1_add(&g, &infinity.0), g);
        assert_eq!(bn254.g1_add(&g, &-&g), infinity.0);
        let decoded = G1Point::try_from_bytes(&env, &infinity.to_bytes()).unwrap();
        assert_eq!(decoded, infinity);
    }

    /// Agrees with the SDK's negation, and with the host: `p + (-p)` is infinity.
    #[test]
    fn negate_matches_the_sdk() {
        let env = Env::default();
        let bn254 = env.crypto().bn254();
        let infinity = G1Point::infinity(&env);
        assert_eq!(infinity.negate(&env).to_bytes(), [0; GROUP_ELEMENT_SIZE]);
        let g = G1Point::generator(&env);
        let mut p = g.clone();
        for _ in 0..32 {
            let negated = p.negate(&env);
            assert_eq!(negated.0, -&p.0);
            assert_eq!(G1Point::from(bn254.g1_add(&p.0, &negated.0)), infinity);
            p = G1Point::from(bn254.g1_add(&p.0, &p.0) + g.0.clone());
        }
    }
}
