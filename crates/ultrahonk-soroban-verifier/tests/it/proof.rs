//! Rejections of malformed proofs, checked through `verify` with the
//! circuit's own key.

use ruint::aliases::U256;
use ultrahonk_soroban_verifier::{Flavour, VerifyError};
use ultrahonk_test_utils::{
    with_word, word_at, Harness, Slot, BN254_FP_MODULUS as Q, BN254_FR_MODULUS as R, WORD,
};

#[test]
fn a_proof_of_another_length_is_rejected() {
    for flavour in Flavour::all() {
        let harness = Harness::default(flavour);
        let bytes = &harness.fixture.proof;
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
                harness.verify_proof(wrong),
                VerifyError::ProofLength,
                "{flavour:?}, {} bytes",
                wrong.len()
            );
        }
    }
}

#[test]
fn a_proof_longer_than_the_buffer_is_rejected() {
    // The longest proof is a ZK proof with log n 25: 12,224 bytes.
    let too_long = [0u8; 12_225];
    for flavour in Flavour::all() {
        assert_eq!(
            Harness::default(flavour).verify_proof(&too_long),
            VerifyError::ProofLength,
            "{flavour:?}"
        );
    }
}

/// Both flavours use the same key, so only the length tells their proofs
/// apart.
#[test]
fn a_proof_of_the_other_flavour_is_rejected() {
    let non_zk = Harness::default(Flavour::NonZk);
    let zk = Harness::default(Flavour::Zk);
    assert_eq!(
        zk.verify_proof(&non_zk.fixture.proof),
        VerifyError::ProofLength
    );
    assert_eq!(
        non_zk.verify_proof(&zk.fixture.proof),
        VerifyError::ProofLength
    );
}

/// Audit L-02: `v + r` stands for the same scalar as `v`, and is rejected in
/// every scalar slot. So is `r` itself.
#[test]
fn a_scalar_at_or_above_r_is_rejected_in_every_slot() {
    for flavour in Flavour::all() {
        let harness = Harness::default(flavour);
        let scalars = harness.slot_words(Slot::Scalar);
        assert_eq!(scalars.len(), if flavour == Flavour::Zk { 98 } else { 86 });

        for i in scalars {
            for word in [word_at(&harness.fixture.proof, i) + R, R] {
                assert_eq!(
                    harness.verify_proof(&with_word(&harness.fixture.proof, i, word)),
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
    for flavour in Flavour::all() {
        let harness = Harness::default(flavour);
        let xs = harness.slot_words(Slot::PointX);
        let ys = harness.slot_words(Slot::PointY);
        assert_eq!(xs.len(), if flavour == Flavour::Zk { 18 } else { 14 });
        assert_eq!(ys.len(), xs.len());

        for i in xs.into_iter().chain(ys) {
            // With one coordinate changed and the other kept, the point is
            // off the curve.
            let off_curve = word_at(&harness.fixture.proof, i) ^ U256::ONE;
            for word in [off_curve, Q, U256::MAX] {
                assert_eq!(
                    harness.verify_proof(&with_word(&harness.fixture.proof, i, word)),
                    VerifyError::InvalidPoint,
                    "{flavour:?}, word {i}"
                );
            }
        }
    }
}

/// Audit L-01: each limb of the pairing-point object is held to its width,
/// 136 bits for a low limb and 120 bits for a high one.
#[test]
fn a_pairing_point_limb_is_held_to_its_width() {
    for flavour in Flavour::all() {
        let harness = Harness::default(flavour);
        // All eight limb widths are checked before either point is validated.
        let bad_point = with_word(&harness.fixture.proof, 0, U256::ONE);
        let bad_limb = with_word(&bad_point, 5, U256::ONE << 120);
        assert_eq!(harness.verify_proof(&bad_limb), VerifyError::LimbOutOfRange);

        let limbs = [(Slot::LowLimb, 136), (Slot::HighLimb, 120)];
        for (slot, bits) in limbs {
            let words = harness.slot_words(slot);
            assert_eq!(words.len(), 4);
            for i in words {
                assert!(i < 8);
                // The first value that is too wide, a value at or above r, and
                // the largest word. bb checks the width first, so all three
                // are limb errors and none is a field error.
                for word in [U256::ONE << bits, (U256::ONE << bits) + R, U256::MAX] {
                    assert_eq!(
                        harness.verify_proof(&with_word(&harness.fixture.proof, i, word)),
                        VerifyError::LimbOutOfRange,
                        "{flavour:?}, limb {i}"
                    );
                }
                // The widest value passes the width check. What stops it is
                // the point it makes, which is not on the curve.
                assert_eq!(
                    harness.verify_proof(&with_word(
                        &harness.fixture.proof,
                        i,
                        (U256::ONE << bits) - U256::ONE
                    )),
                    VerifyError::InvalidPoint,
                    "{flavour:?}, limb {i}"
                );
            }
        }
    }
}

#[test]
fn a_pairing_point_error_precedes_a_later_error() {
    for flavour in Flavour::all() {
        let harness = Harness::default(flavour);
        let first_scalar = harness.slot_words(Slot::Scalar)[0];
        let bad_scalar = with_word(&harness.fixture.proof, first_scalar, R);
        assert_eq!(
            harness.verify_proof(&bad_scalar),
            VerifyError::NonCanonicalField,
            "{flavour:?}"
        );
        // Limb 0 is within its width, but the point is off the curve.
        let bad_both = with_word(&bad_scalar, 0, U256::ONE);
        assert_eq!(
            harness.verify_proof(&bad_both),
            VerifyError::InvalidPoint,
            "{flavour:?}"
        );
    }
}
