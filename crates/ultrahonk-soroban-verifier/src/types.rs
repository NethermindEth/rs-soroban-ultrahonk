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

use crate::field::Fr;
use soroban_sdk::crypto::bn254::Bn254G1Affine;
use soroban_sdk::{Bytes, Env};

/// Upper bound on `log_circuit_size`. Arrays indexed by sumcheck round have
/// this length; a proof fills the first `log_circuit_size` entries.
pub(crate) const CONST_PROOF_SIZE_LOG_N: usize = 25;
pub(crate) const NUMBER_OF_SUBRELATIONS: usize = 31;
/// Powers of alpha that batch the subrelations: `alpha, ..., alpha^30`.
pub(crate) const NUMBER_OF_ALPHAS: usize = NUMBER_OF_SUBRELATIONS - 1;
/// Coefficients in one sumcheck round univariate of a non-ZK proof.
pub(crate) const BATCHED_RELATION_PARTIAL_LENGTH: usize = 8;
/// Coefficients in one sumcheck round univariate of a ZK proof.
pub(crate) const ZK_BATCHED_RELATION_PARTIAL_LENGTH: usize = 9;
pub(crate) const NUMBER_OF_ENTITIES: usize = 41;
/// Entities a ZK proof adds in front of the others: the Gemini masking
/// polynomial.
pub(crate) const NUM_MASKING_POLYNOMIALS: usize = 1;
pub(crate) const NUMBER_OF_ENTITIES_ZK: usize = NUMBER_OF_ENTITIES + NUM_MASKING_POLYNOMIALS;
pub(crate) const NUMBER_UNSHIFTED: usize = 36;
pub(crate) const NUMBER_UNSHIFTED_ZK: usize = NUMBER_UNSHIFTED + NUM_MASKING_POLYNOMIALS;
pub(crate) const NUMBER_TO_BE_SHIFTED: usize = 5;
/// Commitments stored in the verification key: `Wire::Sigma1` up to
/// `Wire::QPoseidon2Internal`.
pub(crate) const NUMBER_OF_PRECOMPUTED_ENTITIES: usize = 28;
/// Commitments to witness polynomials at the start of every proof.
pub(crate) const NUMBER_OF_WITNESS_ENTITIES: usize = 8;
/// Limbs of the pairing-point object: two G1 points, each coordinate split
/// into a low limb of 136 bits and a high limb of 120 bits.
pub(crate) const PAIRING_POINTS_SIZE: usize = 8;
/// Commitments to the Libra polynomials in a ZK proof.
pub(crate) const LIBRA_COMMITMENTS: usize = 3;
/// Evaluations of the Libra polynomials in a ZK proof.
pub(crate) const LIBRA_EVALUATIONS: usize = 4;
// bb v6.1.0: honk_zk_contract.hpp, SUBGROUP_SIZE
pub(crate) const SUBGROUP_SIZE: usize = 256;
// bb v6.1.0: honk_zk_contract.hpp, LIBRA_UNIVARIATES_LENGTH
pub(crate) const LIBRA_UNIVARIATES_LENGTH: usize = 9;
/// Openings of the Libra polynomials that the ZK opening check batches.
// bb v6.1.0: honk_zk_contract.hpp, NUM_SMALL_IPA_OPENING_CLAIMS
pub(crate) const NUM_SMALL_IPA_OPENING_CLAIMS: usize = 5;
// bb v6.1.0: honk_zk_contract.hpp, SMALL_IPA_BOUNDARY_OPENING_IDX
pub(crate) const SMALL_IPA_BOUNDARY_OPENING_IDX: usize = 3;
/// Added to the public-input offset in the numerator of the public-input
/// delta.
pub(crate) const PERMUTATION_ARGUMENT_VALUE_SEPARATOR: u64 = 1 << 28;

pub(crate) const FIELD_ELEMENT_SIZE: usize = 32;
pub(crate) const GROUP_ELEMENT_SIZE: usize = 64;
/// A 32-byte big-endian word, as bb writes field elements, coordinates and header integers.
pub(crate) type Word = [u8; FIELD_ELEMENT_SIZE];

/// Position of every polynomial in bb's entity order.
///
/// Indices 0–27 are the precomputed polynomials, in the order their
/// commitments are stored in the verification key. Indices 28–35 are the
/// witness polynomials, and 36–40 are the shifts of `Wl`, `Wr`, `Wo`, `W4`
/// and `ZPerm`. Sumcheck evaluations use the same positions. In a ZK proof
/// the evaluation of the Gemini masking polynomial is sent before them and is
/// kept apart in [`ZkProof`], so these indices hold for both flavours.
///
/// BB: `WIRE` in `honk_contract.hpp`, which mirrors
/// `UltraFlavor_Generated::EntityId`.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(crate) enum Wire {
    Sigma1 = 0,
    Sigma2 = 1,
    Sigma3 = 2,
    Sigma4 = 3,
    Id1 = 4,
    Id2 = 5,
    Id3 = 6,
    Id4 = 7,
    LagrangeFirst = 8,
    LagrangeLast = 9,
    QLookup = 10,
    Table1 = 11,
    Table2 = 12,
    Table3 = 13,
    Table4 = 14,
    Qm = 15,
    Qr = 16,
    Qo = 17,
    Qc = 18,
    Ql = 19,
    Q4 = 20,
    QArith = 21,
    QRange = 22,
    QElliptic = 23,
    QMemory = 24,
    QNnf = 25,
    QPoseidon2External = 26,
    QPoseidon2Internal = 27,
    Wl = 28,
    Wr = 29,
    Wo = 30,
    W4 = 31,
    ZPerm = 32,
    LookupInverses = 33,
    LookupReadCounts = 34,
    LookupReadTags = 35,
    WlShift = 36,
    WrShift = 37,
    WoShift = 38,
    W4Shift = 39,
    ZPermShift = 40,
}

impl Wire {
    pub(crate) const fn index(self) -> usize {
        self as usize
    }
}

const _: () = {
    assert!(Wire::QPoseidon2Internal.index() + 1 == NUMBER_OF_PRECOMPUTED_ENTITIES);
    assert!(Wire::LookupReadTags.index() + 1 == NUMBER_UNSHIFTED);
    assert!(Wire::ZPermShift.index() + 1 == NUMBER_OF_ENTITIES);
    assert!(NUMBER_UNSHIFTED + NUMBER_TO_BE_SHIFTED == NUMBER_OF_ENTITIES);
    assert!(NUMBER_OF_PRECOMPUTED_ENTITIES + NUMBER_OF_WITNESS_ENTITIES == NUMBER_UNSHIFTED);
};

/// BN254 base-field modulus `p`, big-endian.
pub(crate) const BN254_FP_MODULUS_BE: Word = [
    0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58, 0x5d,
    0x97, 0x81, 0x6a, 0x91, 0x68, 0x71, 0xca, 0x8d, 0x3c, 0x20, 0x8c, 0x16, 0xd8, 0x7c, 0xfd, 0x47,
];

// Written out: at opt-level "z" a loop here is not unrolled and costs more than a byte comparison.
#[inline(always)]
pub(crate) const fn to_limbs(v: &Word) -> [u64; 4] {
    #[inline(always)]
    const fn limb(v: &Word, i: usize) -> u64 {
        u64::from_be_bytes([
            v[i],
            v[i + 1],
            v[i + 2],
            v[i + 3],
            v[i + 4],
            v[i + 5],
            v[i + 6],
            v[i + 7],
        ])
    }
    [limb(v, 0), limb(v, 8), limb(v, 16), limb(v, 24)]
}

#[inline(always)]
pub(crate) const fn sub_limbs(a: &[u64; 4], b: &[u64; 4]) -> ([u64; 4], bool) {
    #[inline(always)]
    const fn sub(a: u64, b: u64, borrow: bool) -> (u64, bool) {
        let (d, b1) = a.overflowing_sub(b);
        let (d, b2) = d.overflowing_sub(borrow as u64);
        (d, b1 | b2)
    }
    let (d3, borrow) = sub(a[3], b[3], false);
    let (d2, borrow) = sub(a[2], b[2], borrow);
    let (d1, borrow) = sub(a[1], b[1], borrow);
    let (d0, borrow) = sub(a[0], b[0], borrow);
    ([d0, d1, d2, d3], borrow)
}

/// True when `v` is a canonical base-field element, i.e. strictly below `p`.
#[inline(always)]
pub(crate) fn fp_in_range(v: &Word) -> bool {
    const P: [u64; 4] = to_limbs(&BN254_FP_MODULUS_BE);
    sub_limbs(&to_limbs(v), &P).1
}

/// BN254 scalar-field modulus `r`, big-endian.
pub(crate) const BN254_FR_MODULUS_BE: Word = [
    0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58, 0x5d,
    0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xf0, 0x00, 0x00, 0x01,
];

/// True when `v` is a canonical scalar-field element, i.e. strictly below `r`.
#[inline(always)]
pub(crate) fn fr_is_canonical(v: &Word) -> bool {
    const R: [u64; 4] = to_limbs(&BN254_FR_MODULUS_BE);
    sub_limbs(&to_limbs(v), &R).1
}

/// Why a G1 point encoding was rejected at parse time.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub(crate) enum PointError {
    /// A coordinate was greater than or equal to the base-field modulus.
    CoordinateOutOfRange,
    /// Coordinates were in range but the point is not on the curve.
    NotOnCurve,
}

/// A BN254 G1 point in affine coordinates.
///
/// Thin wrapper around the Soroban host type `Bn254G1Affine`.
///
/// BB: `curve::BN254::AffineElement`
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct G1Point(pub(crate) Bn254G1Affine);

impl G1Point {
    #[inline(always)]
    pub(crate) fn as_bn254(&self) -> &Bn254G1Affine {
        &self.0
    }

    /// Unchecked. Crate-internal only: it performs no range or curve validation, so
    /// exposing it would let a consumer build a point from untrusted bytes and reach
    /// the host operations without the checks audit finding L-04 exists to add. Use
    /// [`Self::try_from_xy`] for anything derived from caller-supplied data.
    pub(crate) fn from_xy(env: &Env, x: &Word, y: &Word) -> Self {
        let mut bytes: [u8; 64] = [0u8; 64];
        bytes[..32].copy_from_slice(x);
        bytes[32..].copy_from_slice(y);
        Self::from_bytes(env, &bytes)
    }

    /// Validating constructor: rejects malformed encodings instead of deferring
    /// the failure to a host trap.
    ///
    /// The order of the two checks is load-bearing. `Bn254G1Affine::from_array`
    /// performs no validation at all, and the host's `g1_is_on_curve` is *not*
    /// a safe first check: it deserialises with `PointValidationMode::NoCheck`,
    /// but `NoCheck` still parses each coordinate as an `Fp`, so a coordinate at
    /// or above the base modulus makes that call itself error — which is a trap
    /// in the guest, i.e. exactly the failure mode we are removing. The guest-side
    /// range check must therefore come first.
    pub(crate) fn try_from_xy(env: &Env, x: &Word, y: &Word) -> Result<Self, PointError> {
        // 1) Guest-side range check against the BN254 base modulus. Cannot trap.
        if !fp_in_range(x) || !fp_in_range(y) {
            return Err(PointError::CoordinateOutOfRange);
        }
        let mut bytes: [u8; 64] = [0u8; 64];
        bytes[..32].copy_from_slice(x);
        bytes[32..].copy_from_slice(y);
        let pt = G1Point(Bn254G1Affine::from_array(env, &bytes));
        // 2) Only now is the host curve check safe to call. It accepts infinity.
        if !env.crypto().bn254().g1_is_on_curve(pt.as_bn254()) {
            return Err(PointError::NotOnCurve);
        }
        Ok(pt)
    }

    /// Validating constructor for the 64-byte `x || y` verification-key layout.
    pub(crate) fn try_from_bytes(env: &Env, bytes: &[u8; 64]) -> Result<Self, PointError> {
        let x: &Word = bytes[..32].try_into().expect("x");
        let y: &Word = bytes[32..].try_into().expect("y");
        Self::try_from_xy(env, x, y)
    }

    /// Unchecked. Crate-internal only, for the same reason as [`Self::from_xy`];
    /// use [`Self::try_from_bytes`] for untrusted input.
    #[inline(always)]
    pub(crate) fn from_bytes(env: &Env, bytes: &[u8; 64]) -> Self {
        G1Point(Bn254G1Affine::from_array(env, bytes))
    }

    #[inline(always)]
    pub(crate) fn to_bytes(&self) -> [u8; 64] {
        self.0.to_array()
    }

    /// bb and the host both encode infinity as `(0, 0)`.
    #[inline(always)]
    pub(crate) fn infinity(env: &Env) -> Self {
        G1Point(Bn254G1Affine::from_array(env, &[0; GROUP_ELEMENT_SIZE]))
    }

    pub(crate) fn generator(env: &Env) -> Self {
        let mut x = Word::default();
        let mut y = Word::default();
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
#[derive(Clone, Debug)]
pub(crate) struct VerificationKey {
    pub(crate) log_circuit_size: u64,
    /// Number of public inputs including the `PAIRING_POINTS_SIZE` limbs of
    /// the pairing-point object.
    pub(crate) num_public_inputs: u64,
    pub(crate) pub_inputs_offset: u64,
    /// Commitments to the precomputed polynomials, indexed by [`Wire`].
    pub(crate) commitments: [G1Point; NUMBER_OF_PRECOMPUTED_ENTITIES],
}

impl VerificationKey {
    /// The key in bb's byte layout, the inverse of the vk reader.
    pub(crate) fn to_bytes(&self, env: &Env) -> Bytes {
        let header = [
            self.log_circuit_size,
            self.num_public_inputs,
            self.pub_inputs_offset,
        ]
        .map(|value| {
            let mut word = Word::default();
            word[24..].copy_from_slice(&value.to_be_bytes());
            word
        });
        let mut out = Bytes::from_slice(env, header.as_flattened());
        for point in &self.commitments {
            out.append(point.as_bn254().as_bytes().as_bytes());
        }
        out
    }
}

/// A parsed UltraHonk proof of either flavour.
///
/// The fields every proof has are at the top level, and those only a ZK proof
/// has are in [`Self::zk`]. bb writes a proof without padding, so its length
/// depends on the flavour and on `log_circuit_size`
/// (see [`crate::Flavour::proof_bytes`]). The arrays here are sized for the
/// largest circuit. A proof fills the first `log_circuit_size` rounds and the
/// first `log_circuit_size - 1` fold commitments, and a non-ZK proof leaves
/// the ninth coefficient of each round univariate unused.
///
/// BB: `Honk.Proof` and `Honk.ZKProof`; the order on the wire is that of
/// `TranscriptLib.loadProof` and `ZKTranscriptLib.loadProof`.
#[derive(Clone, Debug)]
pub(crate) struct Proof {
    pub(crate) pairing_point_object: [Fr; PAIRING_POINTS_SIZE],
    // Wire commitments
    pub(crate) w1: G1Point,
    pub(crate) w2: G1Point,
    pub(crate) w3: G1Point,
    pub(crate) w4: G1Point,
    // Lookup and permutation helpers
    pub(crate) lookup_read_counts: G1Point,
    pub(crate) lookup_read_tags: G1Point,
    pub(crate) lookup_inverses: G1Point,
    pub(crate) z_perm: G1Point,
    // Sumcheck
    pub(crate) sumcheck_univariates:
        [[Fr; ZK_BATCHED_RELATION_PARTIAL_LENGTH]; CONST_PROOF_SIZE_LOG_N],
    /// Evaluations indexed by [`Wire`].
    pub(crate) sumcheck_evaluations: [Fr; NUMBER_OF_ENTITIES],
    // Gemini
    pub(crate) gemini_fold_comms: [G1Point; CONST_PROOF_SIZE_LOG_N - 1],
    pub(crate) gemini_a_evaluations: [Fr; CONST_PROOF_SIZE_LOG_N],
    // Shplonk and KZG
    pub(crate) shplonk_q: G1Point,
    pub(crate) kzg_quotient: G1Point,
    /// The ZK-only part: `Some` for a ZK proof, `None` otherwise.
    pub(crate) zk: Option<ZkProof>,
}

#[cfg(test)]
impl Proof {
    /// The proof in bb's byte order for a circuit of `log_n` rounds, the inverse of
    /// `load_proof_from_slice`.
    pub(crate) fn to_bytes(&self, log_n: usize) -> Vec<u8> {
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
        frs(&mut out, zk.map(|zk| &zk.libra_sum));
        for round in &self.sumcheck_univariates[..log_n] {
            frs(&mut out, &round[..coefficients]);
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

/// The fields a ZK proof carries in addition to those of a non-ZK proof.
///
/// BB: the extra members of `Honk.ZKProof`.
#[derive(Clone, Debug)]
pub(crate) struct ZkProof {
    /// Commitment to the Gemini masking polynomial, sent right after the
    /// pairing-point object.
    pub(crate) gemini_masking_poly: G1Point,
    /// Evaluation of the Gemini masking polynomial. bb stores it at index 0
    /// of `sumcheckEvaluations`, ahead of the 41 entity evaluations.
    pub(crate) gemini_masking_eval: Fr,
    pub(crate) libra_commitments: [G1Point; LIBRA_COMMITMENTS],
    pub(crate) libra_sum: Fr,
    pub(crate) libra_evaluation: Fr,
    pub(crate) libra_poly_evals: [Fr; LIBRA_EVALUATIONS],
}

/// Challenges and derived values the relations take as parameters.
///
/// BB: `Honk.RelationParameters`
#[derive(Clone, Debug)]
pub(crate) struct RelationParameters {
    pub(crate) eta: Fr,
    /// Additive offset of the ROM log-derivative relation.
    pub(crate) rom_logup_gamma: Fr,
    pub(crate) beta: Fr,
    pub(crate) gamma: Fr,
    pub(crate) public_inputs_delta: Fr,
}

/// All Fiat–Shamir challenges of one proof.
///
/// BB: `Transcript` and `ZKTranscript`
#[derive(Clone, Debug)]
pub(crate) struct Transcript {
    pub(crate) rel_params: RelationParameters,
    pub(crate) alphas: [Fr; NUMBER_OF_ALPHAS],
    pub(crate) gate_challenges: [Fr; CONST_PROOF_SIZE_LOG_N],
    /// `Some` for a ZK proof, `None` otherwise.
    pub(crate) libra_challenge: Option<Fr>,
    pub(crate) sumcheck_u_challenges: [Fr; CONST_PROOF_SIZE_LOG_N],
    pub(crate) rho: Fr,
    pub(crate) gemini_r: Fr,
    pub(crate) shplonk_nu: Fr,
    pub(crate) shplonk_z: Fr,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_utils_constants_match_the_crate() {
        use ultrahonk_test_utils as tu;
        assert_eq!(
            tu::BN254_FP_MODULUS.to_be_bytes::<32>(),
            BN254_FP_MODULUS_BE
        );
        assert_eq!(
            tu::BN254_FR_MODULUS.to_be_bytes::<32>(),
            BN254_FR_MODULUS_BE
        );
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
    fn range_checks_match_integer_order() {
        use ruint::aliases::U256;
        use ultrahonk_test_utils::{BN254_FP_MODULUS, BN254_FR_MODULUS};

        for modulus in [BN254_FR_MODULUS, BN254_FP_MODULUS] {
            let neighbours = (0..256).step_by(8).flat_map(|shift| {
                let step = U256::from(1) << shift;
                [modulus - step, modulus + step]
            });
            for value in neighbours.chain([U256::ZERO, modulus, U256::MAX]) {
                let word = value.to_be_bytes();
                assert_eq!(
                    fr_is_canonical(&word),
                    value < BN254_FR_MODULUS,
                    "{value:#x}"
                );
                assert_eq!(fp_in_range(&word), value < BN254_FP_MODULUS, "{value:#x}");
            }
        }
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
}
