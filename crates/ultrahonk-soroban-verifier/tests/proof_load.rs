//! Reading bb 6.1 proofs: every committed proof is parsed and written back,
//! and each kind of malformed proof is rejected with its own error.
//!
//! The rejections are checked through [`UltraHonkVerifier::verify`], with the
//! circuit's own key. The stages after the reader are not ported, so a proof
//! that the reader accepts comes back as `NotImplemented`. The tests that need
//! the parsed proof call [`load_proof`].
//!
//! The layout the tests use is written here a second time, from bb's
//! `loadProof` (v6.1.0, `honk_contract.hpp` and `honk_zk_contract.hpp`), and
//! does not come from the parser.

use soroban_sdk::{testutils::Ledger, Bytes, Env};
use ultrahonk_soroban_verifier::field::Fr;
use ultrahonk_soroban_verifier::proof::load_proof;
use ultrahonk_soroban_verifier::types::{G1Point, Proof};
use ultrahonk_soroban_verifier::{Flavour, UltraHonkVerifier, VerifyError};
use ultrahonk_test_utils::{circuits, Fixture};

const FLAVOURS: [Flavour; 2] = [Flavour::NonZk, Flavour::Zk];
const WORD: usize = 32;

/// BN254 scalar-field modulus, `r`.
const R: [u8; 32] = [
    0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58, 0x5d,
    0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xf0, 0x00, 0x00, 0x01,
];

/// BN254 base-field modulus, `Q` in bb's Solidity verifier.
const Q: [u8; 32] = [
    0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58, 0x5d,
    0x97, 0x81, 0x6a, 0x91, 0x68, 0x71, 0xca, 0x8d, 0x3c, 0x20, 0x8c, 0x16, 0xd8, 0x7c, 0xfd, 0x47,
];

/// What one 32-byte word of a proof holds.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Slot {
    /// A limb of the pairing-point object that must be below 2^136.
    LowLimb,
    /// A limb of the pairing-point object that must be below 2^120.
    HighLimb,
    Scalar,
    PointX,
    PointY,
}

/// The kind of every word of a proof, in the order bb writes them.
fn layout(flavour: Flavour, log_n: usize) -> Vec<Slot> {
    let zk = flavour == Flavour::Zk;
    let mut slots = Vec::new();
    let points = |slots: &mut Vec<Slot>, n: usize| {
        for _ in 0..n {
            slots.extend([Slot::PointX, Slot::PointY]);
        }
    };
    let scalars = |slots: &mut Vec<Slot>, n: usize| slots.extend([Slot::Scalar].repeat(n));

    for _ in 0..4 {
        slots.extend([Slot::LowLimb, Slot::HighLimb]);
    }
    if zk {
        points(&mut slots, 1); // Gemini masking commitment
    }
    points(&mut slots, 8); // w1, w2, w3, read counts, read tags, w4, inverses, z_perm
    if zk {
        points(&mut slots, 1); // Libra commitment 0
        scalars(&mut slots, 1); // Libra sum
    }
    scalars(&mut slots, log_n * if zk { 9 } else { 8 }); // sumcheck rounds
    scalars(&mut slots, if zk { 42 } else { 41 }); // sumcheck evaluations
    if zk {
        scalars(&mut slots, 1); // Libra evaluation
        points(&mut slots, 2); // Libra commitments 1 and 2
    }
    points(&mut slots, log_n - 1); // Gemini folds
    scalars(&mut slots, log_n); // Gemini evaluations
    if zk {
        scalars(&mut slots, 4); // Libra polynomial evaluations
    }
    points(&mut slots, 2); // Shplonk quotient, KZG quotient
    slots
}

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

fn test_env() -> Env {
    let env = Env::default();
    env.ledger().set_protocol_version(28);
    env.cost_estimate().budget().reset_unlimited();
    env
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
        let fixture = Fixture::load(name, flavour);
        let verifier =
            UltraHonkVerifier::new(&env, flavour, &Bytes::from_slice(&env, &fixture.vk)).unwrap();
        let log_n = verifier.vk().log_circuit_size as usize;
        assert_eq!(log_n, fixture.reference.log_n());
        Self {
            slots: layout(flavour, log_n),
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

fn with_word(proof: &[u8], index: usize, word: [u8; 32]) -> Vec<u8> {
    let mut out = proof.to_vec();
    out[index * WORD..(index + 1) * WORD].copy_from_slice(&word);
    out
}

fn word_at(proof: &[u8], index: usize) -> [u8; 32] {
    proof[index * WORD..(index + 1) * WORD].try_into().unwrap()
}

/// Writes `(x, y)` into the pairing-point object as its first or second
/// point, each coordinate as a low limb of 136 bits and a high limb of the
/// rest.
fn with_pairing_point(proof: &[u8], point: usize, x: [u8; 32], y: [u8; 32]) -> Vec<u8> {
    let mut out = proof.to_vec();
    for (i, coordinate) in [x, y].into_iter().enumerate() {
        let mut lo = [0u8; 32];
        let mut hi = [0u8; 32];
        lo[15..].copy_from_slice(&coordinate[15..]);
        hi[17..].copy_from_slice(&coordinate[..15]);
        out = with_word(&out, point * 4 + i * 2, lo);
        out = with_word(&out, point * 4 + i * 2 + 1, hi);
    }
    out
}

/// `a + b` for big-endian 256-bit integers. Panics if the sum does not fit.
fn add_be_words(a: [u8; 32], b: [u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut carry = 0u16;
    for i in (0..32).rev() {
        let sum = a[i] as u16 + b[i] as u16 + carry;
        out[i] = sum as u8;
        carry = sum >> 8;
    }
    assert_eq!(carry, 0);
    out
}

/// `2^bits` as a big-endian 256-bit integer.
fn pow2(bits: usize) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[31 - bits / 8] = 1 << (bits % 8);
    out
}

/// `2^bits - 1` as a big-endian 256-bit integer.
fn pow2_minus_one(bits: usize) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[32 - bits / 8..].fill(0xff);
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
        word_at(bytes, evaluations)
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
    assert_eq!(zk.libra_sum.to_bytes(), word_at(bytes, 28));
    // 8 limbs, 10 points, the Libra sum, 5 rounds of 9 coefficients.
    let masking_eval = 8 + 20 + 1 + 5 * 9;
    assert_eq!(
        zk.gemini_masking_eval.to_bytes(),
        word_at(bytes, masking_eval)
    );
    assert_eq!(
        proof.sumcheck_evaluations[0].to_bytes(),
        word_at(bytes, masking_eval + 1)
    );
    assert_eq!(
        zk.libra_evaluation.to_bytes(),
        word_at(bytes, masking_eval + 42)
    );
    assert_eq!(
        proof.kzg_quotient.to_bytes(),
        bytes[bytes.len() - 2 * WORD..]
    );
}

#[test]
fn a_proof_of_another_length_is_rejected() {
    for flavour in FLAVOURS {
        let case = Case::simple_circuit(flavour);
        let bytes = &case.proof;
        let mut one_word_longer = bytes.clone();
        one_word_longer.extend([0u8; WORD]);
        let mut one_byte_longer = bytes.clone();
        one_byte_longer.push(0);

        for wrong in [
            &bytes[..0],
            &bytes[..1],
            &bytes[..WORD - 1],
            &bytes[..bytes.len() / 2],
            &bytes[..bytes.len() - WORD],
            &bytes[..bytes.len() - 1],
            &one_byte_longer,
            &one_word_longer,
        ] {
            assert_eq!(
                case.verify(wrong),
                VerifyError::ProofLength,
                "{flavour:?}, {} bytes",
                wrong.len()
            );
        }
    }
}

/// Both flavours use the same key, so only the length tells their proofs
/// apart.
#[test]
fn a_proof_of_the_other_flavour_is_rejected() {
    let non_zk = Case::simple_circuit(Flavour::NonZk);
    let zk = Case::simple_circuit(Flavour::Zk);
    assert_eq!(zk.verify(&non_zk.proof), VerifyError::ProofLength);
    assert_eq!(non_zk.verify(&zk.proof), VerifyError::ProofLength);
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

/// Audit L-02: `v + r` stands for the same scalar as `v`, and is rejected in
/// every scalar slot. So is `r` itself.
#[test]
fn a_scalar_at_or_above_r_is_rejected_in_every_slot() {
    for flavour in FLAVOURS {
        let case = Case::simple_circuit(flavour);
        let scalars = case.words(Slot::Scalar);
        assert_eq!(scalars.len(), if flavour == Flavour::Zk { 98 } else { 86 });

        for i in scalars {
            for word in [add_be_words(word_at(&case.proof, i), R), R] {
                assert_eq!(
                    case.verify(&with_word(&case.proof, i, word)),
                    VerifyError::NonCanonicalField,
                    "{flavour:?}, word {i}"
                );
            }
        }
    }
}

/// Audit L-04: a point off the curve is rejected in every point slot, and so
/// is a coordinate at or above the base-field modulus.
#[test]
fn an_invalid_point_is_rejected_in_every_slot() {
    for flavour in FLAVOURS {
        let case = Case::simple_circuit(flavour);
        let xs = case.words(Slot::PointX);
        let ys = case.words(Slot::PointY);
        assert_eq!(xs.len(), if flavour == Flavour::Zk { 18 } else { 14 });
        assert_eq!(ys.len(), xs.len());

        for i in xs.into_iter().chain(ys) {
            // With one coordinate changed and the other kept, the point is
            // off the curve.
            let mut off_curve = word_at(&case.proof, i);
            off_curve[31] ^= 1;
            for word in [off_curve, Q, [0xff; 32]] {
                assert_eq!(
                    case.verify(&with_word(&case.proof, i, word)),
                    VerifyError::InvalidPoint,
                    "{flavour:?}, word {i}"
                );
            }
        }
    }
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

/// Audit L-01: each limb of the pairing-point object is held to its width,
/// 136 bits for a low limb and 120 bits for a high one.
#[test]
fn a_pairing_point_limb_is_held_to_its_width() {
    for flavour in FLAVOURS {
        let case = Case::simple_circuit(flavour);
        // All eight limb widths are checked before either point is validated.
        let bad_point = with_word(&case.proof, 0, pow2(0));
        let bad_limb = with_word(&bad_point, 5, pow2(120));
        assert_eq!(case.verify(&bad_limb), VerifyError::LimbOutOfRange);

        let limbs = [(Slot::LowLimb, 136), (Slot::HighLimb, 120)];
        for (slot, bits) in limbs {
            let words = case.words(slot);
            assert_eq!(words.len(), 4);
            for i in words {
                assert!(i < 8);
                // The first value that is too wide, a value at or above r, and
                // the largest word. bb checks the width first, so all three
                // are limb errors and none is a field error.
                for word in [pow2(bits), add_be_words(pow2(bits), R), [0xff; 32]] {
                    assert_eq!(
                        case.verify(&with_word(&case.proof, i, word)),
                        VerifyError::LimbOutOfRange,
                        "{flavour:?}, limb {i}"
                    );
                }
                // The widest value passes the width check. What stops it is
                // the point it makes, which is not on the curve.
                assert_eq!(
                    case.verify(&with_word(&case.proof, i, pow2_minus_one(bits))),
                    VerifyError::InvalidPoint,
                    "{flavour:?}, limb {i}"
                );
            }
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
        assert!(case.proof[..8 * WORD].iter().all(|&b| b == 0));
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

            let mut other_x = x;
            other_x[31] ^= 1;
            let mut other_y = y;
            other_y[31] ^= 1;
            for (bad_x, bad_y) in [
                // Off the curve.
                (other_x, y),
                (x, other_y),
                // At or above the modulus, in limbs that are narrow enough.
                (Q, y),
                (x, Q),
                (add_be_words(Q, pow2(0)), y),
                (pow2(255), y),
                (x, pow2_minus_one(256)),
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

/// No fixture has the largest circuit size. A proof of zeros is well formed
/// at every size: zero limbs, zero scalars and points at infinity.
#[test]
fn a_proof_of_every_size_is_read_to_its_end() {
    let env = test_env();
    for flavour in FLAVOURS {
        for log_n in 1..=25 {
            let zeros = vec![0u8; layout(flavour, log_n).len() * WORD];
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
