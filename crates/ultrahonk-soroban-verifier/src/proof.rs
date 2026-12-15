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
    use super::*;
    use ruint::aliases::U256;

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
