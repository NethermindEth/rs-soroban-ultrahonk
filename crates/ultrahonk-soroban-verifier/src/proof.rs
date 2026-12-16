//! Reading a bb 6.1 proof from bytes.
//!
//! bb writes a proof as 32-byte big-endian words without padding, so its
//! length follows from the flavour and from `log_circuit_size`
//! ([`Flavour::proof_bytes`]). A G1 point takes two words, `x` then `y`.
//! The first eight words are the limbs of the pairing-point object, which
//! holds two more points with each coordinate split in two.
//!
//! [`load_proof`] rejects a proof of any other length and checks every
//! element as it reads it. bb's Solidity verifier makes the same checks, but
//! not all of them in `loadProof`. It leaves the curve check to the EVM
//! precompiles, and it puts the two pairing points together and checks their
//! coordinates only at the end of the opening check. Soroban's host traps on
//! a coordinate that is out of range and on a point that is off the curve, so
//! here both checks are made at once, for every point, and the proof is
//! rejected with an error. A parsed [`Proof`] holds nothing the host can
//! trap on.

use crate::field::Fr;
use crate::flavour::Flavour;
use crate::types::{
    fr_is_canonical, G1Point, Proof, ZkProof, CONST_PROOF_SIZE_LOG_N, FIELD_ELEMENT_SIZE,
    LIBRA_EVALUATIONS, NUMBER_OF_ENTITIES, PAIRING_POINTS_SIZE,
};
use crate::verifier::VerifyError;
use core::array;
use soroban_sdk::{Bytes, Env};

/// The longest proof there is: a ZK proof of the largest circuit.
const MAX_PROOF_BYTES: usize = Flavour::Zk.proof_bytes(CONST_PROOF_SIZE_LOG_N);

/// Bytes a low limb of the pairing-point object may use: 136 bits.
const LOW_LIMB_BYTES: usize = 17;
/// Bytes a high limb of the pairing-point object may use: 120 bits.
const HIGH_LIMB_BYTES: usize = 15;

/// Parse a proof of the given flavour for a circuit with `log_n` sumcheck
/// rounds.
///
/// The elements are read in the order bb writes them. A ZK proof has the
/// Gemini masking commitment after the pairing-point object, the first Libra
/// commitment and the Libra sum before the sumcheck rounds, the masking
/// evaluation in front of the entity evaluations, the claimed Libra
/// evaluation and the other two Libra commitments after them, and the four
/// Libra polynomial evaluations before the Shplonk quotient.
///
/// # Errors
///
/// - [`VerifyError::ProofLength`] unless the proof is exactly
///   [`Flavour::proof_bytes`] long, or when `log_n` is outside
///   `1..=CONST_PROOF_SIZE_LOG_N`.
/// - [`VerifyError::LimbOutOfRange`] when a low limb of the pairing-point
///   object is 2^136 or more, or a high limb 2^120 or more.
/// - [`VerifyError::NonCanonicalField`] when a scalar is at or above the
///   scalar-field modulus.
/// - [`VerifyError::InvalidPoint`] when a coordinate is at or above the
///   base-field modulus or the point is not on the curve. This holds for
///   the two points of the pairing-point object as well, once their limbs
///   are put together.
/// - [`VerifyError::PointAtInfinity`] when exactly one pairing point is at
///   infinity. Eight zero limbs encode the default pair and are accepted.
// bb v6.1.0: honk_contract.hpp, loadProof, verifyShplemini; honk_zk_contract.hpp, loadProof, verifyShplemini
pub fn load_proof(
    env: &Env,
    flavour: Flavour,
    log_n: usize,
    proof_bytes: &Bytes,
) -> Result<Proof, VerifyError> {
    if !(1..=CONST_PROOF_SIZE_LOG_N).contains(&log_n)
        || proof_bytes.len() as usize != flavour.proof_bytes(log_n)
    {
        return Err(VerifyError::ProofLength);
    }
    // One host call copies the proof; everything after reads guest memory.
    let mut buf = [0u8; MAX_PROOF_BYTES];
    let data = &mut buf[..flavour.proof_bytes(log_n)];
    proof_bytes.copy_into_slice(data);
    let mut r = Reader {
        env,
        words: data.as_chunks::<FIELD_ELEMENT_SIZE>().0.iter(),
    };

    let infinity = G1Point::infinity(env);
    let mut zk = flavour.is_zk().then(|| ZkProof {
        gemini_masking_poly: infinity.clone(),
        gemini_masking_eval: Fr::zero(env),
        libra_commitments: array::from_fn(|_| infinity.clone()),
        libra_sum: Fr::zero(env),
        libra_evaluation: Fr::zero(env),
        libra_poly_evals: Fr::zero_array::<LIBRA_EVALUATIONS>(env),
    });

    let mut limbs = [&[0u8; FIELD_ELEMENT_SIZE]; PAIRING_POINTS_SIZE];
    for limb in &mut limbs {
        *limb = r.word()?;
    }
    let points = pairing_points(env, limbs)?;
    let infinity_count = points.iter().filter(|point| *point == &infinity).count();
    if infinity_count == 1 {
        return Err(VerifyError::PointAtInfinity);
    }
    let pairing_point_object = limbs.map(|limb| Fr::from_array(env, limb));

    if let Some(zk) = &mut zk {
        zk.gemini_masking_poly = r.g1()?;
    }

    let w1 = r.g1()?;
    let w2 = r.g1()?;
    let w3 = r.g1()?;
    let lookup_read_counts = r.g1()?;
    let lookup_read_tags = r.g1()?;
    let w4 = r.g1()?;
    let lookup_inverses = r.g1()?;
    let z_perm = r.g1()?;

    if let Some(zk) = &mut zk {
        zk.libra_commitments[0] = r.g1()?;
        zk.libra_sum = r.fr()?;
    }

    let mut sumcheck_univariates: [_; CONST_PROOF_SIZE_LOG_N] =
        array::from_fn(|_| Fr::zero_array(env));
    for round in sumcheck_univariates.iter_mut().take(log_n) {
        for coefficient in round
            .iter_mut()
            .take(flavour.batched_relation_partial_length())
        {
            *coefficient = r.fr()?;
        }
    }

    if let Some(zk) = &mut zk {
        zk.gemini_masking_eval = r.fr()?;
    }
    let mut sumcheck_evaluations = Fr::zero_array::<NUMBER_OF_ENTITIES>(env);
    for evaluation in sumcheck_evaluations.iter_mut() {
        *evaluation = r.fr()?;
    }

    if let Some(zk) = &mut zk {
        zk.libra_evaluation = r.fr()?;
        zk.libra_commitments[1] = r.g1()?;
        zk.libra_commitments[2] = r.g1()?;
    }

    let mut gemini_fold_comms: [_; CONST_PROOF_SIZE_LOG_N - 1] =
        array::from_fn(|_| infinity.clone());
    for commitment in gemini_fold_comms.iter_mut().take(log_n - 1) {
        *commitment = r.g1()?;
    }
    let mut gemini_a_evaluations = Fr::zero_array::<CONST_PROOF_SIZE_LOG_N>(env);
    for evaluation in gemini_a_evaluations.iter_mut().take(log_n) {
        *evaluation = r.fr()?;
    }

    if let Some(zk) = &mut zk {
        for evaluation in zk.libra_poly_evals.iter_mut() {
            *evaluation = r.fr()?;
        }
    }

    let shplonk_q = r.g1()?;
    let kzg_quotient = r.g1()?;
    debug_assert!(r.words.next().is_none());

    Ok(Proof {
        pairing_point_object,
        w1,
        w2,
        w3,
        w4,
        lookup_read_counts,
        lookup_read_tags,
        lookup_inverses,
        z_perm,
        sumcheck_univariates,
        sumcheck_evaluations,
        gemini_fold_comms,
        gemini_a_evaluations,
        shplonk_q,
        kzg_quotient,
        zk,
    })
}

/// Puts a coordinate of a pairing point together from its two limbs:
/// `lo + hi * 2^136`. Both limbs must have passed the width check, which
/// leaves the low limb its last 17 bytes and the high limb its last 15.
// bb v6.1.0: honk_contract.hpp, convertPairingPointsToG1; honk_zk_contract.hpp, convertPairingPointsToG1
pub(crate) fn combine_limbs(
    lo: &[u8; FIELD_ELEMENT_SIZE],
    hi: &[u8; FIELD_ELEMENT_SIZE],
) -> [u8; FIELD_ELEMENT_SIZE] {
    let mut out = [0u8; FIELD_ELEMENT_SIZE];
    out[..HIGH_LIMB_BYTES].copy_from_slice(&hi[FIELD_ELEMENT_SIZE - HIGH_LIMB_BYTES..]);
    out[HIGH_LIMB_BYTES..].copy_from_slice(&lo[FIELD_ELEMENT_SIZE - LOW_LIMB_BYTES..]);
    out
}

/// The two points of a pairing-point object, `P0` then `P1`, from its eight
/// limbs as big-endian words.
///
/// The width of every limb is checked before either point is put together,
/// as bb does, so a limb that is too wide is always a limb error. A limb
/// within its width is below the scalar-field modulus, which makes it a
/// canonical scalar as well: `Fr::from_array` keeps it as it is.
///
/// A point at infinity is accepted here. [`load_proof`] and
/// [`fold_pairing_points`](crate::pairing::fold_pairing_points) each apply
/// their own rule to it.
///
/// # Errors
///
/// - [`VerifyError::LimbOutOfRange`] when a low limb is wider than 136 bits
///   or a high limb is wider than 120.
/// - [`VerifyError::InvalidPoint`] when a coordinate is at or above the
///   base-field modulus or a point is not on the curve.
// bb v6.1.0: honk_contract.hpp, loadProof, convertPairingPointsToG1; honk_zk_contract.hpp, loadProof, convertPairingPointsToG1
pub(crate) fn pairing_points(
    env: &Env,
    limbs: [&[u8; FIELD_ELEMENT_SIZE]; PAIRING_POINTS_SIZE],
) -> Result<[G1Point; 2], VerifyError> {
    for (i, limb) in limbs.iter().enumerate() {
        let width = if i % 2 == 0 {
            LOW_LIMB_BYTES
        } else {
            HIGH_LIMB_BYTES
        };
        if limb[..FIELD_ELEMENT_SIZE - width].iter().any(|&b| b != 0) {
            return Err(VerifyError::LimbOutOfRange);
        }
    }
    let point = |limbs: &[&[u8; FIELD_ELEMENT_SIZE]; 4]| {
        let x = combine_limbs(limbs[0], limbs[1]);
        let y = combine_limbs(limbs[2], limbs[3]);
        G1Point::try_from_xy(env, &x, &y).map_err(|_| VerifyError::InvalidPoint)
    };
    let [p0, p1] = limbs.as_chunks::<4>().0 else {
        unreachable!("eight limbs are two chunks of four")
    };
    Ok([point(p0)?, point(p1)?])
}

/// Takes the proof's words one after another and checks each as the kind of
/// element the caller asks for.
struct Reader<'a> {
    env: &'a Env,
    words: core::slice::Iter<'a, [u8; FIELD_ELEMENT_SIZE]>,
}

impl<'a> Reader<'a> {
    /// The length check in [`load_proof`] means the words never run out, but
    /// if they did this would be an error and not a panic.
    fn word(&mut self) -> Result<&'a [u8; FIELD_ELEMENT_SIZE], VerifyError> {
        self.words.next().ok_or(VerifyError::ProofLength)
    }

    /// A scalar below the scalar-field modulus. `Fr::from_array` reduces a
    /// larger value instead of rejecting it, so `v` and `v + r` would give
    /// the same proof; the check here makes the encoding unique.
    // bb v6.1.0: honk_contract.hpp, bytesToFr; honk_zk_contract.hpp, bytesToFr
    fn fr(&mut self) -> Result<Fr, VerifyError> {
        let word = self.word()?;
        if !fr_is_canonical(word) {
            return Err(VerifyError::NonCanonicalField);
        }
        Ok(Fr::from_array(self.env, word))
    }

    /// A G1 point with both coordinates below the base-field modulus, on the
    /// curve or at infinity.
    // bb v6.1.0: honk_contract.hpp, bytesToG1Point; honk_zk_contract.hpp, bytesToG1Point
    fn g1(&mut self) -> Result<G1Point, VerifyError> {
        let x = self.word()?;
        let y = self.word()?;
        G1Point::try_from_xy(self.env, x, y).map_err(|_| VerifyError::InvalidPoint)
    }
}

#[cfg(test)]
mod tests {
    //! Tests that read the parsed proof. Rejections are checked through
    //! [`UltraHonkVerifier::verify`] with the circuit's own key; a proof the
    //! reader accepts comes back as `NotImplemented`.

    extern crate std;

    use super::*;
    use crate::UltraHonkVerifier;
    use ruint::aliases::U256;
    use std::{vec, vec::Vec};
    use ultrahonk_test_utils::{
        circuits, layout, test_env, with_word, word_at, Fixture, Slot, BN254_FP_MODULUS as Q,
        BN254_FR_MODULUS as R, WORD,
    };

    const FLAVOURS: [Flavour; 2] = [Flavour::NonZk, Flavour::Zk];

    /// Writes a parsed proof back in bb's order.
    fn reserialise(proof: &Proof, log_n: usize) -> Vec<u8> {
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

        let zk = proof.zk.as_ref();
        let coefficients = if zk.is_some() { 9 } else { 8 };
        let mut out = Vec::new();

        frs(&mut out, &proof.pairing_point_object);
        g1s(&mut out, zk.map(|zk| &zk.gemini_masking_poly));
        g1s(
            &mut out,
            [
                &proof.w1,
                &proof.w2,
                &proof.w3,
                &proof.lookup_read_counts,
                &proof.lookup_read_tags,
                &proof.w4,
                &proof.lookup_inverses,
                &proof.z_perm,
            ],
        );
        g1s(&mut out, zk.map(|zk| &zk.libra_commitments[0]));
        frs(&mut out, zk.map(|zk| &zk.libra_sum));
        for round in &proof.sumcheck_univariates[..log_n] {
            frs(&mut out, &round[..coefficients]);
        }
        frs(&mut out, zk.map(|zk| &zk.gemini_masking_eval));
        frs(&mut out, &proof.sumcheck_evaluations);
        frs(&mut out, zk.map(|zk| &zk.libra_evaluation));
        g1s(
            &mut out,
            zk.iter().flat_map(|zk| &zk.libra_commitments[1..]),
        );
        g1s(&mut out, &proof.gemini_fold_comms[..log_n - 1]);
        frs(&mut out, &proof.gemini_a_evaluations[..log_n]);
        frs(&mut out, zk.iter().flat_map(|zk| &zk.libra_poly_evals));
        g1s(&mut out, [&proof.shplonk_q, &proof.kzg_quotient]);
        out
    }

    fn load(env: &Env, flavour: Flavour, log_n: usize, proof: &[u8]) -> Result<Proof, VerifyError> {
        load_proof(env, flavour, log_n, &Bytes::from_slice(env, proof))
    }

    /// A circuit's proof of one flavour, with a verifier built from its key.
    struct Case {
        env: Env,
        flavour: Flavour,
        proof: Vec<u8>,
        public_inputs: Vec<u8>,
        log_n: usize,
        slots: Vec<Slot>,
        verifier: UltraHonkVerifier,
    }

    impl Case {
        fn of(name: &str, flavour: Flavour) -> Self {
            let env = test_env();
            let fixture = Fixture::load(name, flavour.into());
            let verifier =
                UltraHonkVerifier::new(&env, flavour, &Bytes::from_slice(&env, &fixture.vk))
                    .unwrap();
            let log_n = verifier.vk().log_circuit_size as usize;
            assert_eq!(log_n, fixture.reference.log_n());
            Self {
                slots: layout(flavour.into(), log_n),
                env,
                flavour,
                proof: fixture.proof,
                public_inputs: fixture.public_inputs,
                log_n,
                verifier,
            }
        }

        fn simple_circuit(flavour: Flavour) -> Self {
            Self::of("simple_circuit", flavour)
        }

        /// The error `verify` gives for `proof`.
        fn verify(&self, proof: &[u8]) -> VerifyError {
            self.verifier
                .verify(
                    &Bytes::from_slice(&self.env, proof),
                    &Bytes::from_slice(&self.env, &self.public_inputs),
                )
                .unwrap_err()
        }

        fn load(&self, proof: &[u8]) -> Result<Proof, VerifyError> {
            load(&self.env, self.flavour, self.log_n, proof)
        }

        /// Indices of the words that hold `slot`.
        fn words(&self, slot: Slot) -> Vec<usize> {
            (0..self.slots.len())
                .filter(|&i| self.slots[i] == slot)
                .collect()
        }
    }

    /// Writes `(x, y)` into the pairing-point object as its first or second
    /// point, each coordinate as a low limb of 136 bits and a high limb of the
    /// rest.
    fn with_pairing_point(proof: &[u8], point: usize, x: U256, y: U256) -> Vec<u8> {
        let mut out = proof.to_vec();
        for (i, coordinate) in [x, y].into_iter().enumerate() {
            let lo = coordinate & ((U256::ONE << 136) - U256::ONE);
            out = with_word(&out, point * 4 + i * 2, lo);
            out = with_word(&out, point * 4 + i * 2 + 1, coordinate >> 136);
        }
        out
    }

    #[test]
    fn every_proof_parses_and_reserialises_to_the_same_bytes() {
        let names = circuits();
        assert!(names.len() >= 9);
        for name in &names {
            for flavour in FLAVOURS {
                let case = Case::of(name, flavour);
                assert_eq!(
                    case.slots.len() * WORD,
                    case.proof.len(),
                    "{name} {flavour:?}"
                );

                let proof = case
                    .load(&case.proof)
                    .unwrap_or_else(|e| panic!("{name} {flavour:?}: {e:?}"));

                assert_eq!(proof.zk.is_some(), flavour == Flavour::Zk);
                assert!(
                    reserialise(&proof, case.log_n) == case.proof,
                    "{name} {flavour:?}"
                );
                // The reader accepts it, and the stage after the reader is missing.
                assert_eq!(
                    case.verify(&case.proof),
                    VerifyError::NotImplemented,
                    "{name} {flavour:?}"
                );
            }
        }
    }

    #[test]
    fn elements_are_read_from_bbs_positions() {
        let case = Case::simple_circuit(Flavour::NonZk);
        let bytes = &case.proof;
        let proof = case.load(bytes).unwrap();
        assert_eq!(proof.w1.to_bytes(), bytes[8 * WORD..10 * WORD]);
        assert_eq!(proof.w4.to_bytes(), bytes[18 * WORD..20 * WORD]);
        // 8 limbs, 8 points, 5 rounds of 8 coefficients.
        let evaluations = 8 + 16 + 5 * 8;
        assert_eq!(
            proof.sumcheck_evaluations[0].to_bytes(),
            bytes[evaluations * WORD..][..WORD]
        );
        assert_eq!(
            proof.kzg_quotient.to_bytes(),
            bytes[bytes.len() - 2 * WORD..]
        );

        let case = Case::simple_circuit(Flavour::Zk);
        let bytes = &case.proof;
        let proof = case.load(bytes).unwrap();
        let zk = proof.zk.as_ref().unwrap();
        assert_eq!(
            zk.gemini_masking_poly.to_bytes(),
            bytes[8 * WORD..10 * WORD]
        );
        assert_eq!(proof.w1.to_bytes(), bytes[10 * WORD..12 * WORD]);
        assert_eq!(
            zk.libra_commitments[0].to_bytes(),
            bytes[26 * WORD..28 * WORD]
        );
        assert_eq!(zk.libra_sum.to_bytes(), bytes[28 * WORD..][..WORD]);
        // 8 limbs, 10 points, the Libra sum, 5 rounds of 9 coefficients.
        let masking_eval = 8 + 20 + 1 + 5 * 9;
        assert_eq!(
            zk.gemini_masking_eval.to_bytes(),
            bytes[masking_eval * WORD..][..WORD]
        );
        assert_eq!(
            proof.sumcheck_evaluations[0].to_bytes(),
            bytes[(masking_eval + 1) * WORD..][..WORD]
        );
        assert_eq!(
            zk.libra_evaluation.to_bytes(),
            bytes[(masking_eval + 42) * WORD..][..WORD]
        );
        assert_eq!(
            proof.kzg_quotient.to_bytes(),
            bytes[bytes.len() - 2 * WORD..]
        );
    }

    #[test]
    fn a_log_n_outside_1_to_25_is_rejected_at_its_own_length() {
        for flavour in FLAVOURS {
            for log_n in [0, 26] {
                let proof = vec![0; flavour.proof_bytes(log_n)];
                assert_eq!(
                    load(&test_env(), flavour, log_n, &proof).unwrap_err(),
                    VerifyError::ProofLength
                );
            }
        }
    }

    #[test]
    fn a_proof_for_another_circuit_size_is_rejected() {
        for flavour in FLAVOURS {
            let case = Case::simple_circuit(flavour);
            for wrong_log_n in [0, 1, case.log_n - 1, case.log_n + 1, 25, 26, usize::MAX] {
                assert_eq!(
                    load(&case.env, flavour, wrong_log_n, &case.proof).unwrap_err(),
                    VerifyError::ProofLength,
                    "{flavour:?}, log_n {wrong_log_n}"
                );
            }
        }
        // The same through `verify`: a proof of a circuit with 2^5 rows against
        // the key of one with more.
        let small = Case::simple_circuit(Flavour::NonZk);
        let large = Case::of("tornado", Flavour::NonZk);
        assert!(large.log_n > small.log_n);
        assert_eq!(large.verify(&small.proof), VerifyError::ProofLength);
        assert_eq!(small.verify(&large.proof), VerifyError::ProofLength);
    }

    /// bb accepts `(0, 0)` as the point at infinity when it reads a proof, and
    /// rejects it later where it must not appear.
    #[test]
    fn the_point_at_infinity_is_accepted_in_every_slot() {
        for flavour in FLAVOURS {
            let case = Case::simple_circuit(flavour);
            for i in case.words(Slot::PointX) {
                let mut with_infinity = case.proof.clone();
                with_infinity[i * WORD..(i + 2) * WORD].fill(0);
                let proof = case
                    .load(&with_infinity)
                    .unwrap_or_else(|e| panic!("{flavour:?}, word {i}: {e:?}"));
                assert!(reserialise(&proof, case.log_n) == with_infinity);
            }
        }
    }

    /// bb puts the two pairing points together at the end of the opening check
    /// and requires their coordinates to be below the base-field modulus. Here
    /// that is checked when the proof is read, together with the curve check.
    #[test]
    fn a_pairing_point_is_checked_like_every_other_point() {
        for flavour in FLAVOURS {
            let case = Case::simple_circuit(flavour);
            // The circuit verifies no proof, so its pairing points are the default.
            assert!((0..8).all(|i| word_at(&case.proof, i) == U256::ZERO));
            // A point that is on the curve: the first commitment of the proof.
            let first = case.words(Slot::PointX)[0];
            let (x, y) = (word_at(&case.proof, first), word_at(&case.proof, first + 1));

            let first_finite = with_pairing_point(&case.proof, 0, x, y);
            let both_finite = with_pairing_point(&first_finite, 1, x, y);
            let proof = case.load(&both_finite).unwrap();
            assert!(reserialise(&proof, case.log_n) == both_finite);

            for point in 0..2 {
                let mixed = with_pairing_point(&case.proof, point, x, y);
                assert_eq!(case.verify(&mixed), VerifyError::PointAtInfinity);

                for (bad_x, bad_y) in [
                    // Off the curve.
                    (x ^ U256::ONE, y),
                    (x, y ^ U256::ONE),
                    // At or above the modulus, in limbs that are narrow enough.
                    (Q, y),
                    (x, Q),
                    (Q + U256::ONE, y),
                    (U256::ONE << 255, y),
                    (x, U256::MAX),
                ] {
                    assert_eq!(
                        case.verify(&with_pairing_point(&case.proof, point, bad_x, bad_y)),
                        VerifyError::InvalidPoint,
                        "{flavour:?}, pairing point {point}"
                    );
                }
            }
        }
    }

    #[test]
    fn layout_matches_proof_bytes_at_every_size() {
        for flavour in FLAVOURS {
            for log_n in 1..=25 {
                assert_eq!(
                    layout(flavour.into(), log_n).len() * WORD,
                    flavour.proof_bytes(log_n),
                    "{flavour:?}, log_n {log_n}"
                );
            }
        }
    }

    /// No fixture has the largest circuit size. A proof of zeros is well formed
    /// at every size: zero limbs, zero scalars and points at infinity.
    #[test]
    fn a_proof_of_every_size_is_read_to_its_end() {
        let env = test_env();
        for flavour in FLAVOURS {
            for log_n in 1..=25 {
                let zeros = vec![0u8; layout(flavour.into(), log_n).len() * WORD];
                let proof = load(&env, flavour, log_n, &zeros)
                    .unwrap_or_else(|e| panic!("{flavour:?}, log_n {log_n}: {e:?}"));
                assert!(reserialise(&proof, log_n) == zeros);

                // The last word is read: r in it is rejected as a coordinate.
                let last = zeros.len() / WORD - 1;
                assert_eq!(
                    load(&env, flavour, log_n, &with_word(&zeros, last, R)).unwrap_err(),
                    VerifyError::InvalidPoint,
                    "{flavour:?}, log_n {log_n}"
                );
                assert_eq!(
                    load(&env, flavour, log_n, &zeros[WORD..]).unwrap_err(),
                    VerifyError::ProofLength
                );
            }
        }
    }

    /// A non-ZK proof has eight coefficients in a round, and a proof has
    /// `log_n` rounds. The rest of the arrays stays zero.
    #[test]
    fn unused_array_entries_are_zero() {
        for flavour in FLAVOURS {
            let case = Case::simple_circuit(flavour);
            let zero = Fr::zero(&case.env);
            let infinity = G1Point::infinity(&case.env);
            let log_n = case.log_n;
            let proof = case.load(&case.proof).unwrap();

            let coefficients = if flavour == Flavour::Zk { 9 } else { 8 };
            for (i, round) in proof.sumcheck_univariates.iter().enumerate() {
                let used = if i < log_n { coefficients } else { 0 };
                assert!(round[used..].iter().all(|c| *c == zero));
            }
            assert!(proof.gemini_a_evaluations[log_n..]
                .iter()
                .all(|e| *e == zero));
            assert!(proof.gemini_fold_comms[log_n - 1..]
                .iter()
                .all(|c| *c == infinity));
        }
    }

    #[test]
    fn combine_limbs_joins_the_high_15_and_the_low_17_bytes() {
        let coordinate: [u8; 32] = array::from_fn(|i| i as u8 + 1);
        let int = U256::from_be_bytes::<32>(coordinate);
        let lo: U256 = int & ((U256::ONE << 136) - U256::ONE);
        let hi: U256 = int >> 136;
        assert_eq!(
            combine_limbs(&lo.to_be_bytes::<32>(), &hi.to_be_bytes::<32>()),
            coordinate
        );
    }
}
