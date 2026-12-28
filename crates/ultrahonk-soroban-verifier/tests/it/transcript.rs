//! The transcript `verify` derives, seen through the hashes it makes.

use ruint::aliases::U256;
use soroban_sdk::xdr::ContractCostType;
use ultrahonk_soroban_verifier::{Flavour, VerifyError};
use ultrahonk_test_utils::{circuits, with_word, word_at, Harness, Slot, BN254_FR_MODULUS as R};

fn hashes(harness: &Harness) -> u64 {
    harness
        .env
        .cost_estimate()
        .budget()
        .tracker(ContractCostType::ComputeKeccak256Hash)
        .iterations
}

#[test]
fn verify_makes_the_hashes_of_the_transcript() {
    for name in circuits() {
        for flavour in Flavour::all() {
            let harness = Harness::of(&name, flavour);
            let log_n = harness.log_n() as u64;
            let expected = 10
                + log_n
                + u64::from(flavour == Flavour::Zk)
                + u64::from(
                    !harness
                        .fixture
                        .bb_values
                        .flag("shplemini.pairingPointsDefault"),
                );

            let before = hashes(&harness);
            assert_eq!(
                harness.verify(&harness.fixture.proof, &harness.fixture.public_inputs),
                Ok(()),
                "{name} {flavour:?}"
            );
            assert_eq!(hashes(&harness) - before, expected, "{name} {flavour:?}");

            // Public inputs that do not fit the key are rejected before the
            // first hash.
            let before = hashes(&harness);
            assert_eq!(
                harness.verify_inputs(&[]),
                VerifyError::PublicInputsLength,
                "{name} {flavour:?}"
            );
            assert_eq!(hashes(&harness) - before, 0, "{name} {flavour:?}");
        }
    }
}

#[test]
fn a_malformed_proof_is_rejected_before_any_hash() {
    for flavour in Flavour::all() {
        let harness = Harness::default(flavour);
        let proof = &harness.fixture.proof;
        let last = |slot| *harness.slot_words(slot).last().unwrap();
        let scalar = last(Slot::Scalar);
        // The KZG quotient.
        let x = last(Slot::PointX);
        let off_curve = word_at(proof, x) ^ U256::ONE;
        for (malformed, error) in [
            (with_word(proof, scalar, R), VerifyError::NonCanonicalField),
            (with_word(proof, x, off_curve), VerifyError::InvalidPoint),
        ] {
            let before = hashes(&harness);
            assert_eq!(harness.verify_proof(&malformed), error, "{flavour:?}");
            assert_eq!(hashes(&harness) - before, 0, "{flavour:?} {error:?}");
        }
    }
}
