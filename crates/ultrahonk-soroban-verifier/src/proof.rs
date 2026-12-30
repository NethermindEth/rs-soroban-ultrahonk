//! Reading a bb 6.1 proof from bytes.
//!
//! [`ultrahonk_core::proof::load_proof`] parses the proof and checks every
//! element as it reads it; this module gives it the proof's bytes and the
//! host's point check. bb's Solidity verifier makes the same checks, but not
//! all of them in `loadProof`. It leaves the curve check to the EVM
//! precompiles, and it puts the two pairing points together and checks their
//! coordinates only at the end of the opening check. Soroban's host traps on
//! a coordinate that is out of range and on a point that is off the curve, so
//! here both checks are made at once, for every point, and the proof is
//! rejected with an error. A parsed [`Proof`] holds nothing the host can
//! trap on.
//!
//! Only the tests of this stage use this module: the verifier calls
//! [`ultrahonk_core::verify::verify`], which runs every stage.

use crate::flavour::Flavour;
use crate::host::SorobanHost;
use crate::types::Proof;
use crate::verifier::{VerifyError, MAX_PROOF_BYTES};
use soroban_sdk::{Bytes, Env};
use ultrahonk_core::proof as core_proof;

/// [`load_proof`] with a buffer of its own, without the bytes.
pub(crate) fn read_proof(
    env: &Env,
    flavour: Flavour,
    log_n: usize,
    proof_bytes: &Bytes,
) -> Result<Proof, VerifyError> {
    let mut buf = [0u8; MAX_PROOF_BYTES];
    let mut proof = Proof::empty(&crate::types::G1Point::infinity(env));
    load_proof(env, flavour, log_n, proof_bytes, &mut buf, &mut proof)?;
    Ok(proof)
}

/// Parse a proof of the given flavour for a circuit with `log_n` sumcheck
/// rounds into `out`, which must start as [`Proof::empty`] with
/// [`G1Point::infinity`](crate::types::G1Point::infinity). Returns the proof's bytes, copied into `buf`.
///
/// # Errors
///
/// Those of [`ultrahonk_core::proof::load_proof`], each as the
/// [`VerifyError`] of the same name. A proof longer than `buf` is a
/// [`VerifyError::ProofLength`], as the core rejects it.
pub(crate) fn load_proof<'a>(
    env: &Env,
    flavour: Flavour,
    log_n: usize,
    proof_bytes: &Bytes,
    buf: &'a mut [u8; MAX_PROOF_BYTES],
    out: &mut Proof,
) -> Result<&'a [u8], VerifyError> {
    let len = proof_bytes.len() as usize;
    if len > MAX_PROOF_BYTES {
        return Err(VerifyError::ProofLength);
    }
    // One host call copies the proof; everything after reads guest memory.
    let data = &mut buf[..len];
    proof_bytes.copy_into_slice(data);
    let data: &'a [u8] = data;
    core_proof::load_proof(&SorobanHost(env, ()), flavour.is_zk(), log_n, data, out)?;
    Ok(data)
}

#[cfg(test)]
mod tests {
    //! Tests that read the parsed proof. Rejections are checked through
    //! [`UltraHonkVerifier::verify`] with the circuit's own key.

    use super::*;
    use crate::field::{Fr, Plain};
    use crate::test_support::{split_limbs, HarnessExt};
    use crate::types::{G1Point, ProofBytes, CONST_PROOF_SIZE_LOG_N};
    use ruint::aliases::U256;
    use ultrahonk_test_utils::{
        circuits, test_env, with_word, word_at, Harness, Layout, Region, Slot, BN254_FP_MODULUS,
        BN254_FR_MODULUS, WORD,
    };

    fn load(env: &Env, flavour: Flavour, log_n: usize, proof: &[u8]) -> Result<Proof, VerifyError> {
        read_proof(env, flavour, log_n, &Bytes::from_slice(env, proof))
    }

    /// Writes `(x, y)` into the pairing-point object as its first or second
    /// point, each coordinate as a low limb of 136 bits and a high limb of the
    /// rest.
    fn with_pairing_point(proof: &[u8], point: usize, x: U256, y: U256) -> Vec<u8> {
        let mut out = proof.to_vec();
        for (i, coordinate) in [x, y].into_iter().enumerate() {
            let (lo, hi) = split_limbs(coordinate);
            out = with_word(&out, point * 4 + i * 2, lo);
            out = with_word(&out, point * 4 + i * 2 + 1, hi);
        }
        out
    }

    #[test]
    fn every_proof_parses_and_reserialises_to_the_same_bytes() {
        for name in &circuits() {
            for flavour in Flavour::all() {
                let harness = Harness::of(name, flavour.into());
                let length = harness.fixture.proof.len();
                assert_eq!(
                    flavour.proof_bytes(harness.log_n()),
                    length,
                    "{name} {flavour:?}"
                );
                assert_eq!(
                    Layout::new(flavour.into(), harness.log_n()).bytes(),
                    length,
                    "{name} {flavour:?}"
                );

                let proof = harness
                    .load(&harness.fixture.proof)
                    .unwrap_or_else(|e| panic!("{name} {flavour:?}: {e:?}"));

                assert_eq!(proof.zk.is_some(), flavour == Flavour::Zk);
                assert!(
                    proof.to_bytes(harness.log_n()) == harness.fixture.proof,
                    "{name} {flavour:?}"
                );
            }
        }
    }

    #[test]
    fn elements_are_read_from_bbs_positions() {
        use Region::*;
        for flavour in Flavour::all() {
            let harness = Harness::default(flavour.into());
            let bytes = &harness.fixture.proof;
            let layout = harness.layout();
            let p = harness.load(bytes).unwrap();
            let check = |region: Region, word: usize, value: &[u8]| {
                let start = layout.offset(region, word);
                assert_eq!(
                    value,
                    &bytes[start..start + value.len()],
                    "{flavour:?} {region:?}"
                );
            };
            check(Pairing, 0, &p.pairing_point_object[0].to_bytes());
            check(W1, 0, &p.w1.to_bytes());
            check(W2, 0, &p.w2.to_bytes());
            check(W3, 0, &p.w3.to_bytes());
            check(ReadCounts, 0, &p.lookup_read_counts.to_bytes());
            check(ReadTags, 0, &p.lookup_read_tags.to_bytes());
            check(W4, 0, &p.w4.to_bytes());
            check(Inverses, 0, &p.lookup_inverses.to_bytes());
            check(ZPerm, 0, &p.z_perm.to_bytes());
            check(Univariates, 0, &p.sumcheck_univariates[0][0].to_bytes());
            check(
                Evals,
                usize::from(flavour.is_zk()),
                &p.sumcheck_evaluations[0].to_bytes(),
            );
            check(Folds, 0, &p.gemini_fold_comms[0].to_bytes());
            check(GeminiEvals, 0, &p.gemini_a_evaluations[0].to_bytes());
            check(ShplonkQ, 0, &p.shplonk_q.to_bytes());
            check(Kzg, 0, &p.kzg_quotient.to_bytes());
            if let Some(zk) = &p.zk {
                check(Mask, 0, &zk.gemini_masking_poly.to_bytes());
                check(LibraSum, 0, &zk.libra_sum.to_bytes());
                check(Evals, 0, &zk.gemini_masking_eval.to_bytes());
                check(LibraEval, 0, &zk.libra_evaluation.to_bytes());
                check(LibraPolyEvals, 0, &zk.libra_poly_evals[0].to_bytes());
                for (region, commitment) in [Libra0, Libra1, Libra2]
                    .into_iter()
                    .zip(&zk.libra_commitments)
                {
                    check(region, 0, &commitment.to_bytes());
                }
            }
            assert_eq!(layout.offset(Kzg, 0) + 2 * WORD, bytes.len());
        }
    }

    #[test]
    fn a_log_n_outside_1_to_25_is_rejected_at_its_own_length() {
        for flavour in Flavour::all() {
            for log_n in [0, CONST_PROOF_SIZE_LOG_N + 1] {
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
        for flavour in Flavour::all() {
            let harness = Harness::default(flavour.into());
            for wrong_log_n in [
                0,
                1,
                harness.log_n() - 1,
                harness.log_n() + 1,
                CONST_PROOF_SIZE_LOG_N,
                CONST_PROOF_SIZE_LOG_N + 1,
                usize::MAX,
            ] {
                assert_eq!(
                    load(&harness.env, flavour, wrong_log_n, &harness.fixture.proof).unwrap_err(),
                    VerifyError::ProofLength,
                    "{flavour:?}, log_n {wrong_log_n}"
                );
            }
        }
        // The same through `verify`: a proof of a circuit with 2^5 rows against
        // the key of one with more.
        let small = Harness::of("simple_circuit", Flavour::NonZk.into());
        let large = Harness::of("tornado", Flavour::NonZk.into());
        assert!(large.log_n() > small.log_n());
        assert_eq!(
            VerifyError::from(large.verify_proof(&small.fixture.proof)),
            VerifyError::ProofLength
        );
        assert_eq!(
            VerifyError::from(small.verify_proof(&large.fixture.proof)),
            VerifyError::ProofLength
        );
    }

    /// bb accepts `(0, 0)` as the point at infinity when it reads a proof, and
    /// rejects it later where it must not appear.
    #[test]
    fn the_point_at_infinity_is_accepted_in_every_slot() {
        for flavour in Flavour::all() {
            let harness = Harness::default(flavour.into());
            for i in harness.slot_words(Slot::PointX) {
                let mut with_infinity = harness.fixture.proof.clone();
                with_infinity[i * WORD..(i + 2) * WORD].fill(0);
                let proof = harness
                    .load(&with_infinity)
                    .unwrap_or_else(|e| panic!("{flavour:?}, word {i}: {e:?}"));
                assert!(proof.to_bytes(harness.log_n()) == with_infinity);
            }
        }
    }

    /// bb puts the two pairing points together at the end of the opening check
    /// and requires their coordinates to be below the base-field modulus. Here
    /// that is checked when the proof is read, together with the curve check.
    #[test]
    fn a_pairing_point_is_checked_like_every_other_point() {
        for flavour in Flavour::all() {
            let harness = Harness::default(flavour.into());
            // The circuit verifies no proof, so its pairing points are the default.
            assert!((0..8).all(|i| word_at(&harness.fixture.proof, i) == U256::ZERO));
            // A point that is on the curve: the first commitment of the proof.
            let first = harness.slot_words(Slot::PointX)[0];
            let (x, y) = (
                word_at(&harness.fixture.proof, first),
                word_at(&harness.fixture.proof, first + 1),
            );

            let first_finite = with_pairing_point(&harness.fixture.proof, 0, x, y);
            let both_finite = with_pairing_point(&first_finite, 1, x, y);
            let proof = harness.load(&both_finite).unwrap();
            assert!(proof.to_bytes(harness.log_n()) == both_finite);

            for point in 0..2 {
                let mixed = with_pairing_point(&harness.fixture.proof, point, x, y);
                assert_eq!(
                    VerifyError::from(harness.verify_proof(&mixed)),
                    VerifyError::PointAtInfinity
                );

                for (bad_x, bad_y) in [
                    // Off the curve.
                    (x ^ U256::ONE, y),
                    (x, y ^ U256::ONE),
                    // At or above the modulus, in limbs that are narrow enough.
                    (BN254_FP_MODULUS, y),
                    (x, BN254_FP_MODULUS),
                    (BN254_FP_MODULUS + U256::ONE, y),
                    (U256::ONE << 255, y),
                    (x, U256::MAX),
                ] {
                    assert_eq!(
                        VerifyError::from(harness.verify_proof(&with_pairing_point(
                            &harness.fixture.proof,
                            point,
                            bad_x,
                            bad_y
                        ))),
                        VerifyError::InvalidPoint,
                        "{flavour:?}, pairing point {point}"
                    );
                }
            }
        }
    }

    #[test]
    fn layout_matches_proof_bytes_at_every_size() {
        for flavour in Flavour::all() {
            for log_n in 1..=CONST_PROOF_SIZE_LOG_N {
                assert_eq!(
                    Layout::new(flavour.into(), log_n).bytes(),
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
        for flavour in Flavour::all() {
            for log_n in 1..=CONST_PROOF_SIZE_LOG_N {
                let zeros = vec![0u8; Layout::new(flavour.into(), log_n).bytes()];
                let proof = load(&env, flavour, log_n, &zeros)
                    .unwrap_or_else(|e| panic!("{flavour:?}, log_n {log_n}: {e:?}"));
                assert!(proof.to_bytes(log_n) == zeros);

                // The last word is read: r in it is rejected as a coordinate.
                let last = zeros.len() / WORD - 1;
                assert_eq!(
                    load(
                        &env,
                        flavour,
                        log_n,
                        &with_word(&zeros, last, BN254_FR_MODULUS)
                    )
                    .unwrap_err(),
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
        for flavour in Flavour::all() {
            let harness = Harness::default(flavour.into());
            let zero = Fr::ZERO;
            let infinity = G1Point::infinity(&harness.env);
            let log_n = harness.log_n();
            let proof = harness.load(&harness.fixture.proof).unwrap();

            let coefficients = flavour.batched_relation_partial_length();
            for (i, round) in proof.sumcheck_univariates.iter().enumerate() {
                let used = if i < log_n { coefficients } else { 0 };
                assert!(round[used..].iter().all(|c| *c == Plain::ZERO));
            }
            assert!(proof.gemini_a_evaluations[log_n..]
                .iter()
                .all(|e| *e == zero));
            assert!(proof.gemini_fold_comms[log_n - 1..]
                .iter()
                .all(|c| *c == infinity));
        }
    }
}
