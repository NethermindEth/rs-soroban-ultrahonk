//! `verify_batch`: a batch passes only if every proof in it would pass alone.

use soroban_sdk::{crypto::bn254::Bn254G1Affine, xdr::ContractCostType, Vec as HostVec};
use std::{fs, path::Path};
use ultrahonk_soroban_verifier::{BatchItem, Flavour, VerifyError};
use ultrahonk_test_utils::{
    circuits, with_bytes, Harness, Region, DEFAULT_CIRCUIT, RECURSIVE_CIRCUIT,
};

/// A proof and its public inputs.
type Item<'a> = (&'a [u8], &'a [u8]);

fn verify_batch(harness: &Harness, items: &[Item]) -> Result<(), VerifyError> {
    let mut batch = HostVec::new(&harness.env);
    for (proof, public_inputs) in items {
        batch.push_back(BatchItem {
            proof: harness.bytes(proof),
            public_inputs: harness.bytes(public_inputs),
        });
    }
    harness.verifier.verify_batch(&batch)
}

/// The fixture's proof with `k` times the generator added to its KZG quotient.
/// The transcript does not cover the quotient, so only the pairing can fail.
fn with_shifted_quotient(harness: &Harness, k: i32) -> Vec<u8> {
    let env = &harness.env;
    let mut generator = [0; 64];
    (generator[31], generator[63]) = (1, 2);
    let mut delta = Bn254G1Affine::from_array(env, &generator);
    if k < 0 {
        delta = -delta;
    }
    let at = harness.layout().offset(Region::Kzg, 0);
    let quotient = harness.fixture.proof[at..at + 64].try_into().unwrap();
    let mut shifted = Bn254G1Affine::from_array(env, quotient);
    for _ in 0..k.unsigned_abs() {
        shifted = shifted + delta.clone();
    }
    with_bytes(&harness.fixture.proof, at, &shifted.to_array())
}

#[test]
fn a_batch_of_every_circuit_passes_with_one_pairing_check() {
    for name in &circuits() {
        for flavour in Flavour::all() {
            let harness = Harness::of(name, flavour);
            let item: Item = (&harness.fixture.proof, &harness.fixture.public_inputs);
            let pairings = || {
                harness
                    .env
                    .cost_estimate()
                    .budget()
                    .tracker(ContractCostType::Bn254Pairing)
                    .iterations
            };
            let before = pairings();
            assert_eq!(
                verify_batch(&harness, &[item; 3]),
                Ok(()),
                "{name} {flavour:?}"
            );
            assert_eq!(pairings() - before, 1, "{name} {flavour:?}");
        }
    }
}

// A recursive proof needs a hash for its fold even when verified in a batch.
// Only the batch challenge adds a hash beyond the individual verifications.
#[test]
fn a_batch_preserves_each_proofs_hashes() {
    for name in [DEFAULT_CIRCUIT, RECURSIVE_CIRCUIT] {
        for flavour in Flavour::all() {
            let harness = Harness::of(name, flavour);
            let hashes = || {
                harness
                    .env
                    .cost_estimate()
                    .budget()
                    .tracker(ContractCostType::ComputeKeccak256Hash)
                    .iterations
            };
            let item: Item = (&harness.fixture.proof, &harness.fixture.public_inputs);
            let proof = harness.bytes(item.0);
            let inputs = harness.bytes(item.1);
            let before = hashes();
            assert_eq!(harness.verifier.verify(&proof, &inputs), Ok(()));
            let single = hashes() - before;

            let items = [item; 3];
            for n in 1..=items.len() {
                let before = hashes();
                assert_eq!(verify_batch(&harness, &items[..n]), Ok(()));
                assert_eq!(
                    hashes() - before,
                    n as u64 * single + u64::from(n > 1),
                    "{name} {flavour:?} batch of {n}"
                );
            }
        }
    }
}

#[test]
fn an_empty_batch_is_rejected_and_a_single_valid_proof_passes() {
    for flavour in Flavour::all() {
        let harness = Harness::default(flavour);
        assert_eq!(verify_batch(&harness, &[]), Err(VerifyError::InvalidBatch));
        let item: Item = (&harness.fixture.proof, &harness.fixture.public_inputs);
        assert_eq!(verify_batch(&harness, &[item]), Ok(()), "{flavour:?}");
    }
}

#[test]
fn an_invalid_proof_is_rejected_at_every_position() {
    for flavour in Flavour::all() {
        let harness = Harness::default(flavour);
        let inputs = &harness.fixture.public_inputs;
        for (bad, expected) in [
            (vec![], VerifyError::ProofLength),
            (
                harness.proof_with_changed_first_univariate(),
                VerifyError::SumcheckFailed,
            ),
            (
                with_shifted_quotient(&harness, 1),
                VerifyError::ShpleminiFailed,
            ),
        ] {
            assert_eq!(harness.verify_proof(&bad), expected, "{flavour:?}");
            for n in 1..=3 {
                for i in 0..n {
                    let mut items: Vec<Item> = vec![(&harness.fixture.proof, inputs); n];
                    items[i].0 = &bad;
                    assert_eq!(
                        verify_batch(&harness, &items),
                        Err(expected),
                        "{flavour:?} proof {i} of {n}"
                    );
                }
            }
        }
    }
}

/// The default circuit carries no inner pair, so no recursive fold changes
/// the opposite errors introduced by the two quotient changes.
#[test]
fn opposite_changes_to_two_quotients_are_rejected() {
    for flavour in Flavour::all() {
        let harness = Harness::default(flavour);
        let inputs = &harness.fixture.public_inputs;
        let up = with_shifted_quotient(&harness, 1);
        let down = with_shifted_quotient(&harness, -1);
        for bad in [&up, &down] {
            assert_eq!(harness.verify_proof(bad), VerifyError::ShpleminiFailed);
        }
        for items in [
            vec![(&up[..], &inputs[..]), (&down, inputs)],
            vec![(&down, inputs), (&up, inputs)],
            vec![
                (&harness.fixture.proof, inputs),
                (&up, inputs),
                (&down, inputs),
            ],
        ] {
            assert_eq!(
                verify_batch(&harness, &items),
                Err(VerifyError::ShpleminiFailed),
                "{flavour:?}"
            );
        }
    }
}

/// Two different proofs under one key, each with its own public inputs.
#[test]
fn each_proof_is_checked_with_its_own_public_inputs() {
    let harness = Harness::of("tornado", Flavour::Zk);
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../circuits/tornado/fixtures/e2e");
    let read = |file: &str| fs::read(dir.join(file)).unwrap();
    let (proof, inputs) = (read("zk.proof"), read("public_inputs"));
    let fixture = &harness.fixture;
    assert_ne!(inputs, fixture.public_inputs);
    assert_eq!(
        verify_batch(
            &harness,
            &[(&fixture.proof, &fixture.public_inputs), (&proof, &inputs)]
        ),
        Ok(())
    );
    assert_eq!(
        verify_batch(
            &harness,
            &[(&fixture.proof, &inputs), (&proof, &fixture.public_inputs)]
        ),
        Err(VerifyError::SumcheckFailed)
    );
}
