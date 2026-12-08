//! Core type definitions for the UltraHonk verifier.
//!
//! `VerificationKey`, `Proof`, `Transcript`, and `RelationParameters` layouts
//! match Barretenberg v0.87.0 `UltraKeccakFlavor` (non-ZK, Keccak transcript),
//! which is the declared target. They were originally written against v0.82.2;
//! see VERIFIER_PROVENANCE.md for lineage versus target.
//!
//! BB reference: `barretenberg/stdlib_circuit_builders/ultra_flavor.hpp`

use crate::field::Fr;
use soroban_sdk::crypto::bn254::Bn254G1Affine;
use soroban_sdk::Env;

pub const CONST_PROOF_SIZE_LOG_N: usize = 28;
pub const NUMBER_OF_SUBRELATIONS: usize = 26;
pub const BATCHED_RELATION_PARTIAL_LENGTH: usize = 8;
pub const NUMBER_OF_ENTITIES: usize = 40;
pub const NUMBER_UNSHIFTED: usize = 35;
pub const NUMBER_TO_BE_SHIFTED: usize = 5;
pub const PAIRING_POINTS_SIZE: usize = 16;
pub const NUMBER_OF_ALPHAS: usize = NUMBER_OF_SUBRELATIONS - 1;

/// Pairing-point object of a proof without recursion: bb 0.87 `construct_default`
/// (`stdlib/pairing_points.hpp`) as 68-bit limbs, each the low half of a 32-byte word.
/// Note: the circuit does not fix these values (barretenberg#911). A modified prover can put
/// another valid pair in a proof without recursion; `verify` rejects that proof.
pub(crate) const DEFAULT_PAIRING_POINTS: [u128; PAIRING_POINTS_SIZE] = [
    0x42ab5d6d1986846cf,
    0xb75c020998797da78,
    0x5a107acb64952eca,
    0x31e97a575e9d,
    0xb5666547acf8bd5a4,
    0xc410db10a01750aeb,
    0xd722669117f9758a4,
    0x178cbf4206471,
    0xe91b8a11e7842c38,
    0x7fd51009034b3357f,
    0x9889939f81e9c7402,
    0xf94656a2ca48,
    0x6fb128b46c1ddb67f,
    0x93fe27776f50224bd,
    0x4a0c80c0da527a081,
    0x1b52c2020d746,
];

/// Wire indices for the UltraHonk protocol.
///
/// Maps every polynomial entity (selectors, sigmas, IDs, tables, witness wires,
/// shifted wires) to its position in the `AllEntities` tuple.  Indices 0–34 are
/// unshifted; 35–39 are the shifted counterparts of `Wl`, `Wr`, `Wo`, `W4`, `ZPerm`.
///
/// BB: `stdlib_circuit_builders/ultra_flavor.hpp::AllEntities` / `CommitmentLabels`
#[derive(Copy, Clone, Debug)]
pub enum Wire {
    Qm = 0,
    Qc = 1,
    Ql = 2,
    Qr = 3,
    Qo = 4,
    Q4 = 5,
    QLookup = 6,
    QArith = 7,
    QRange = 8,
    QElliptic = 9,
    QAux = 10,
    QPoseidon2External = 11,
    QPoseidon2Internal = 12,
    Sigma1 = 13,
    Sigma2 = 14,
    Sigma3 = 15,
    Sigma4 = 16,
    Id1 = 17,
    Id2 = 18,
    Id3 = 19,
    Id4 = 20,
    Table1 = 21,
    Table2 = 22,
    Table3 = 23,
    Table4 = 24,
    LagrangeFirst = 25,
    LagrangeLast = 26,
    Wl = 27,
    Wr = 28,
    Wo = 29,
    W4 = 30,
    ZPerm = 31,
    LookupInverses = 32,
    LookupReadCounts = 33,
    LookupReadTags = 34,
    WlShift = 35,
    WrShift = 36,
    WoShift = 37,
    W4Shift = 38,
    ZPermShift = 39,
}

impl Wire {
    pub fn index(&self) -> usize {
        *self as usize
    }
}

/// BN254 base-field modulus `p`, big-endian.
pub(crate) const BN254_FP_MODULUS_BE: [u8; 32] = [
    0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58, 0x5d,
    0x97, 0x81, 0x6a, 0x91, 0x68, 0x71, 0xca, 0x8d, 0x3c, 0x20, 0x8c, 0x16, 0xd8, 0x7c, 0xfd, 0x47,
];

/// True when `v` is a canonical base-field element, i.e. strictly below `p`.
///
/// Big-endian lexicographic comparison is the same as numeric comparison for
/// fixed-width big-endian encodings, so this is a constant-shape byte compare.
#[inline]
pub(crate) fn fp_in_range(v: &[u8; 32]) -> bool {
    *v < BN254_FP_MODULUS_BE
}

/// BN254 scalar-field modulus `r`, big-endian.
pub(crate) const BN254_FR_MODULUS_BE: [u8; 32] = [
    0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58, 0x5d,
    0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xf0, 0x00, 0x00, 0x01,
];

/// True when `v` is a canonical scalar-field element, i.e. strictly below `r`.
#[inline]
pub(crate) fn fr_is_canonical(v: &[u8; 32]) -> bool {
    *v < BN254_FR_MODULUS_BE
}

/// Why a G1 point encoding was rejected at parse time.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum PointError {
    /// A coordinate was greater than or equal to the base-field modulus.
    CoordinateOutOfRange,
    /// Coordinates were in range but the point is not on the curve, or a proof point is infinity.
    NotOnCurve,
    /// A G1 limb carried non-zero padding outside its declared width.
    NonCanonicalLimb,
}

/// A BN254 G1 point in affine coordinates.
///
/// Thin wrapper around the Soroban host type `Bn254G1Affine`.
///
/// BB: `curve::BN254::AffineElement`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct G1Point(pub Bn254G1Affine);

impl G1Point {
    #[inline(always)]
    pub fn as_bn254(&self) -> &Bn254G1Affine {
        &self.0
    }

    /// Unchecked. Crate-internal only: it performs no range or curve validation, so
    /// exposing it would let a consumer build a point from untrusted bytes and reach
    /// the host operations without the checks audit finding L-04 exists to add. Use
    /// [`Self::try_from_xy`] for anything derived from caller-supplied data.
    pub(crate) fn from_xy(env: &Env, x: &[u8; 32], y: &[u8; 32]) -> Self {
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
    ///
    /// Decodes 64 zero bytes or 64 0xFF bytes as the point at infinity. A caller that must
    /// exclude infinity checks [`Self::encodes_infinity`] or [`Self::is_infinity`].
    pub fn try_from_xy(env: &Env, x: &[u8; 32], y: &[u8; 32]) -> Result<Self, PointError> {
        // The host and bb proofs encode infinity as zeros; bb VK files use 0xFF bytes:
        // https://github.com/AztecProtocol/aztec-packages/blob/v0.87.0/barretenberg/cpp/src/barretenberg/ecc/groups/affine_element.hpp#L117-L120
        if Self::encodes_infinity(x, y) {
            return Ok(Self::infinity(env));
        }
        // 1) Guest-side range check against the BN254 base modulus. Cannot trap.
        if !fp_in_range(x) || !fp_in_range(y) {
            return Err(PointError::CoordinateOutOfRange);
        }
        let mut bytes: [u8; 64] = [0u8; 64];
        bytes[..32].copy_from_slice(x);
        bytes[32..].copy_from_slice(y);
        let pt = G1Point(Bn254G1Affine::from_array(env, &bytes));
        // 2) Only now is the host curve check safe to call.
        if !env.crypto().bn254().g1_is_on_curve(pt.as_bn254()) {
            return Err(PointError::NotOnCurve);
        }
        Ok(pt)
    }

    /// Validating constructor for the 64-byte `x || y` verification-key layout.
    pub fn try_from_bytes(env: &Env, bytes: &[u8; 64]) -> Result<Self, PointError> {
        let x: &[u8; 32] = bytes[..32].try_into().expect("x");
        let y: &[u8; 32] = bytes[32..].try_into().expect("y");
        Self::try_from_xy(env, x, y)
    }

    /// Unchecked. Crate-internal only, for the same reason as [`Self::from_xy`];
    /// use [`Self::try_from_bytes`] for untrusted input.
    #[inline(always)]
    pub(crate) fn from_bytes(env: &Env, bytes: &[u8; 64]) -> Self {
        G1Point(Bn254G1Affine::from_array(env, bytes))
    }

    #[inline(always)]
    pub fn to_bytes(&self) -> [u8; 64] {
        self.0.to_array()
    }

    #[inline(always)]
    pub fn infinity(env: &Env) -> Self {
        G1Point(Bn254G1Affine::from_array(env, &[0u8; 64]))
    }

    /// True for the point at infinity. Costs one host call; prefer [`Self::encodes_infinity`]
    /// on raw bytes.
    #[inline(always)]
    pub fn is_infinity(&self) -> bool {
        self.to_bytes() == [0u8; 64]
    }

    /// True if `x || y` is an encoding of infinity that [`Self::try_from_xy`] accepts.
    pub fn encodes_infinity(x: &[u8; 32], y: &[u8; 32]) -> bool {
        let all = |b: u8| *x == [b; 32] && *y == [b; 32];
        all(0x00) || all(0xFF)
    }

    pub fn generator(env: &Env) -> Self {
        let mut x = [0u8; 32];
        let mut y = [0u8; 32];
        x[31] = 1;
        y[31] = 2;
        G1Point::from_xy(env, &x, &y)
    }
}

/// Verification key for UltraHonk circuits.
///
/// Header: 4 big-endian `u64` fields (`circuit_size`, `log_circuit_size`,
/// `public_inputs_size`, `pub_inputs_offset`) followed by 27 G1 commitments
/// (64 bytes each) in `PrecomputedEntities` order.
///
/// BB: `ultra_keccak_flavor.hpp:132`
/// (`UltraKeccakFlavor::VerificationKey::MSGPACK_FIELDS`) — not
/// `UltraFlavor::VerificationKey`, which serialises an extra header field.
#[derive(Clone, Debug)]
pub struct VerificationKey {
    pub circuit_size: u64,
    pub log_circuit_size: u64,
    pub public_inputs_size: u64,
    pub pub_inputs_offset: u64,
    // Selectors and wire commitments:
    pub qm: G1Point,
    pub qc: G1Point,
    pub ql: G1Point,
    pub qr: G1Point,
    pub qo: G1Point,
    pub q4: G1Point,
    pub q_lookup: G1Point,
    pub q_arith: G1Point,
    pub q_delta_range: G1Point,
    pub q_elliptic: G1Point,
    pub q_aux: G1Point,
    pub q_poseidon2_external: G1Point,
    pub q_poseidon2_internal: G1Point,
    // Copy constraints:
    pub s1: G1Point,
    pub s2: G1Point,
    pub s3: G1Point,
    pub s4: G1Point,
    pub id1: G1Point,
    pub id2: G1Point,
    pub id3: G1Point,
    pub id4: G1Point,
    // Lookup table commitments:
    pub t1: G1Point,
    pub t2: G1Point,
    pub t3: G1Point,
    pub t4: G1Point,
    // Fixed first/last
    pub lagrange_first: G1Point,
    pub lagrange_last: G1Point,
}

/// UltraHonk proof structure.
///
/// Fixed-size layout (14 592 bytes = `PROOF_BYTES`):
/// - 16 Fr elements (pairing point object)
/// - 8 G1 commitments (wire + lookup)
/// - 28 × 8 Fr elements (sumcheck univariates)
/// - 40 Fr elements (sumcheck evaluations)
/// - 27 G1 commitments (Gemini fold)
/// - 28 Fr elements (Gemini fold evaluations)
/// - 2 G1 commitments (Shplonk Q + KZG quotient)
///
/// BB: `ultra_flavor.hpp:110` (`PROOF_LENGTH_WITHOUT_PUB_INPUTS`) and `:683-760`
/// (`Transcript_::{de,}serialize_full_transcript`)
#[derive(Clone, Debug)]
pub struct Proof {
    // Pairing point object (16 Fr elements)
    pub pairing_point_object: [Fr; PAIRING_POINTS_SIZE],
    // Wire commitments
    pub w1: G1Point,
    pub w2: G1Point,
    pub w3: G1Point,
    pub w4: G1Point,
    // Lookup helpers
    pub lookup_read_counts: G1Point,
    pub lookup_read_tags: G1Point,
    pub lookup_inverses: G1Point,
    pub z_perm: G1Point,
    // Sumcheck polynomials
    pub sumcheck_univariates: [[Fr; BATCHED_RELATION_PARTIAL_LENGTH]; CONST_PROOF_SIZE_LOG_N],
    pub sumcheck_evaluations: [Fr; NUMBER_OF_ENTITIES],
    // Gemini fold commitments
    pub gemini_fold_comms: [G1Point; CONST_PROOF_SIZE_LOG_N - 1],
    pub gemini_a_evaluations: [Fr; CONST_PROOF_SIZE_LOG_N],
    // Shplonk
    pub shplonk_q: G1Point,
    pub kzg_quotient: G1Point,
}

/// Relation parameters used by all subrelation accumulators.
///
/// BB: `relations/relation_parameters.hpp::RelationParameters`
#[derive(Clone, Debug)]
pub struct RelationParameters {
    pub eta: Fr,
    pub eta_two: Fr,
    pub eta_three: Fr,
    pub beta: Fr,
    pub gamma: Fr,
    pub public_inputs_delta: Fr,
}

/// Container for all Fiat–Shamir challenges derived by the transcript.
///
/// BB: Fields are scattered across `DeciderVerificationKey_` and the
///      transcript itself in the C++ codebase.
#[derive(Clone, Debug)]
pub struct Transcript {
    pub rel_params: RelationParameters,
    pub alphas: [Fr; NUMBER_OF_ALPHAS],
    pub gate_challenges: [Fr; CONST_PROOF_SIZE_LOG_N],
    pub sumcheck_u_challenges: [Fr; CONST_PROOF_SIZE_LOG_N],
    pub rho: Fr,
    pub gemini_r: Fr,
    pub shplonk_nu: Fr,
    pub shplonk_z: Fr,
}
