//! `verify_batch`: a batch passes only if every proof in it would pass alone.

use soroban_sdk::{crypto::bn254::Bn254G1Affine, xdr::ContractCostType, Vec as HostVec};
use std::{fs, path::Path};
use ultrahonk_soroban_verifier::{BatchItem, Flavour, UltraHonkVerifier, VerifyError};
use ultrahonk_test_utils::{
    circuits, with_bytes, Harness, Region, DEFAULT_CIRCUIT, NUMBER_OF_PRECOMPUTED_ENTITIES,
    RECURSIVE_CIRCUIT,
};

type BatchMethod = fn(&UltraHonkVerifier, &HostVec<BatchItem>) -> Result<(), VerifyError>;

// Each public method and whether it weights carried pairs separately.
pub(super) const METHODS: &[(BatchMethod, bool)] = &[
    (UltraHonkVerifier::verify_batch, false),
    #[cfg(feature = "experimental-recursive-batch")]
    (UltraHonkVerifier::verify_batch_separate_pairs, true),
];

/// A proof and its public inputs.
pub(super) type Item<'a> = (&'a [u8], &'a [u8]);

fn verify_batch(harness: &Harness, items: &[Item]) -> Result<(), VerifyError> {
    harness.verifier.verify_batch(&batch_items(harness, items))
}

pub(super) fn batch_items(harness: &Harness, items: &[Item]) -> HostVec<BatchItem> {
    let mut batch = HostVec::new(&harness.env);
    for (proof, public_inputs) in items {
        batch.push_back(BatchItem {
            proof: harness.bytes(proof),
            public_inputs: harness.bytes(public_inputs),
        });
    }
    batch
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
            let calls = |ty| harness.env.cost_estimate().budget().tracker(ty).iterations;
            let items = batch_items(&harness, &[item; 3]);
            for &(verify, separate) in METHODS {
                let before = calls(ContractCostType::Bn254Pairing);
                let msms = calls(ContractCostType::Bn254G1Msm);
                assert_eq!(
                    verify(&harness.verifier, &items),
                    Ok(()),
                    "{name} {flavour:?}"
                );
                assert_eq!(
                    calls(ContractCostType::Bn254Pairing) - before,
                    1,
                    "{name} {flavour:?}"
                );
                let expected = if name == RECURSIVE_CIRCUIT && !separate {
                    5
                } else {
                    2
                };
                assert_eq!(
                    calls(ContractCostType::Bn254G1Msm) - msms,
                    expected,
                    "{name} {flavour:?} separate={separate}"
                );
            }
        }
    }
}

#[test]
fn two_ordinary_proofs_use_one_msm_and_one_quotient_multiplication() {
    use ContractCostType::{Bn254G1Add, Bn254G1Msm, Bn254G1Mul, Bn254Pairing};
    for flavour in Flavour::all() {
        let h = Harness::default(flavour);
        let item: Item = (&h.fixture.proof, &h.fixture.public_inputs);
        let counts = || {
            [Bn254G1Msm, Bn254G1Mul, Bn254G1Add, Bn254Pairing]
                .map(|ty| h.env.cost_estimate().budget().tracker(ty).iterations)
        };
        let before = counts();
        assert_eq!(verify_batch(&h, &[item; 2]), Ok(()));
        assert_eq!(counts(), before.map(|n| n + 1));
    }
}

#[test]
fn ordinary_batches_pay_for_the_key_and_generator_only_once() {
    for flavour in Flavour::all() {
        let h = Harness::default(flavour);
        let item: Item = (&h.fixture.proof, &h.fixture.public_inputs);
        let points = h.fixture.bb_values.points("shplemini.commitments");
        let scalars = h.fixture.bb_values.words("shplemini.scalars");
        assert_eq!(points.len(), scalars.len());
        let start = 1 + usize::from(flavour.is_zk());
        let key = start..start + NUMBER_OF_PRECOMPUTED_ENTITIES;
        let generator = points.len() - 2;
        let mut shared = 0;
        let mut per_proof = 0;
        for (i, (point, scalar)) in points.iter().zip(&scalars).enumerate() {
            if *point == [0; 64] || *scalar == [0; 32] {
                continue;
            }
            if key.contains(&i) || i == generator {
                shared += 1;
            } else {
                per_proof += 1;
            }
        }

        let budget = h.env.cost_estimate().budget();
        let inputs = || budget.tracker(ContractCostType::Bn254G1Msm).inputs.unwrap();
        // Repeating this proof leaves every active shared coefficient nonzero.
        // Only the batch of three uses a second MSM for the quotients.
        let items = [item; 3];
        for (n, quotients) in [(2, 0), (3, 3)] {
            let before = inputs();
            assert_eq!(verify_batch(&h, &items[..n]), Ok(()));
            assert_eq!(
                inputs() - before,
                shared + n as u64 * per_proof + quotients,
                "{flavour:?} batch of {n}"
            );
        }
    }
}

// Only the folded schedule hashes a recursion separator in a multi-proof batch.
// A multi-proof batch adds one hash per item and one for the root.
#[test]
fn a_batch_hashes_the_transcripts_and_the_selected_schedule() {
    for name in [DEFAULT_CIRCUIT, RECURSIVE_CIRCUIT] {
        for flavour in Flavour::all() {
            let harness = Harness::of(name, flavour);
            let hashes = || {
                let tracker = harness
                    .env
                    .cost_estimate()
                    .budget()
                    .tracker(ContractCostType::ComputeKeccak256Hash);
                (tracker.iterations, tracker.inputs.unwrap())
            };
            let item: Item = (&harness.fixture.proof, &harness.fixture.public_inputs);
            let proof = harness.bytes(item.0);
            let inputs = harness.bytes(item.1);
            let before = hashes();
            assert_eq!(harness.verifier.verify(&proof, &inputs), Ok(()));
            let after = hashes();
            let single = (after.0 - before.0, after.1 - before.1);

            let items = [item; 3];
            for n in 1..=items.len() {
                let batch = batch_items(&harness, &items[..n]);
                for &(verify, separate) in METHODS {
                    let before = hashes();
                    assert_eq!(verify(&harness.verifier, &batch), Ok(()));
                    let after = hashes();
                    let n = n as u64;
                    let skips_fold = n > 1 && name == RECURSIVE_CIRCUIT && separate;
                    let (per_proof, input_bytes) = if skips_fold {
                        // A separator hashes four uncompressed G1 points.
                        (single.0 - 1, single.1 - 4 * 64)
                    } else {
                        single
                    };
                    let (count, bytes) = if n == 1 {
                        (0, 0)
                    } else {
                        let leaf = 9 + 4 + u64::from(inputs.len()) + u64::from(proof.len());
                        let root = 15 + 32 + 1 + 4 + 32 * n;
                        (n + 1, n * leaf + root)
                    };
                    assert_eq!(
                        (after.0 - before.0, after.1 - before.1),
                        (n * per_proof + count, n * input_bytes + bytes),
                        "{name} {flavour:?} batch of {n} separate={separate}"
                    );
                }
            }
        }
    }
}

#[test]
fn a_bad_length_stops_the_batch_before_any_opening() {
    let h = Harness::default(Flavour::NonZk);
    let proof = &h.fixture.proof;
    let inputs = &h.fixture.public_inputs;
    let good: Item = (proof, inputs);
    let oversized = vec![0; proof.len() * 2];
    let malformed = with_bytes(proof, 0, &[0xff; 32]);
    let malformed_error = h.verify_proof(&malformed);
    let calls = |ty| h.env.cost_estimate().budget().tracker(ty).iterations;
    for (bad, expected) in [
        (
            (oversized.as_slice(), inputs.as_slice()),
            VerifyError::ProofLength,
        ),
        (
            (proof.as_slice(), oversized.as_slice()),
            VerifyError::PublicInputsLength,
        ),
        (
            (malformed.as_slice(), oversized.as_slice()),
            malformed_error,
        ),
    ] {
        let hashes = calls(ContractCostType::ComputeKeccak256Hash);
        let msms = calls(ContractCostType::Bn254G1Msm);
        assert_eq!(verify_batch(&h, &[good, bad]), Err(expected));
        // Only the first item was hashed.
        assert_eq!(calls(ContractCostType::ComputeKeccak256Hash) - hashes, 1);
        assert_eq!(calls(ContractCostType::Bn254G1Msm), msms);
    }
}

#[test]
fn an_empty_batch_is_rejected_and_a_single_valid_proof_passes() {
    for flavour in Flavour::all() {
        let harness = Harness::default(flavour);
        let calls = |ty| harness.env.cost_estimate().budget().tracker(ty).iterations;
        let hashes = calls(ContractCostType::ComputeKeccak256Hash);
        let msms = calls(ContractCostType::Bn254G1Msm);
        assert_eq!(verify_batch(&harness, &[]), Err(VerifyError::InvalidBatch));
        assert_eq!(calls(ContractCostType::ComputeKeccak256Hash), hashes);
        assert_eq!(calls(ContractCostType::Bn254G1Msm), msms);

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
