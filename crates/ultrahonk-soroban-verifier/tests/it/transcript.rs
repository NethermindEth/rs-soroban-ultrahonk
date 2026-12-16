//! The transcript `verify` derives, seen through the hashes it makes.

use soroban_sdk::xdr::ContractCostType;
use ultrahonk_soroban_verifier::{Flavour, VerifyError};
use ultrahonk_test_utils::{circuits, Harness};

/// `verify` derives the challenges of both flavours. Its result does not
/// show that yet, because the stages after the transcript are not ported and
/// it ends in `NotImplemented` either way. The number of Keccak hashes it
/// makes does: `10 + log_n` for a non-ZK proof, and one more, for the Libra
/// challenge, for a ZK proof.
#[test]
fn verify_makes_the_hashes_of_the_transcript() {
    for name in circuits() {
        for flavour in [Flavour::NonZk, Flavour::Zk] {
            let harness = Harness::of(&name, flavour);
            let hashes = || {
                harness
                    .env
                    .cost_estimate()
                    .budget()
                    .tracker(ContractCostType::ComputeKeccak256Hash)
                    .iterations
            };
            let log_n = harness.log_n() as u64;
            let expected = 10 + log_n + u64::from(flavour == Flavour::Zk);

            let before = hashes();
            assert_eq!(
                harness.verify_inputs(&harness.fixture.public_inputs),
                VerifyError::NotImplemented,
                "{name} {flavour:?}"
            );
            assert_eq!(hashes() - before, expected, "{name} {flavour:?}");

            // Public inputs that do not fit the key are rejected before the
            // first hash.
            let before = hashes();
            assert_eq!(
                harness.verify_inputs(&[]),
                VerifyError::PublicInputsLength,
                "{name} {flavour:?}"
            );
            assert_eq!(hashes() - before, 0, "{name} {flavour:?}");
        }
    }
}
