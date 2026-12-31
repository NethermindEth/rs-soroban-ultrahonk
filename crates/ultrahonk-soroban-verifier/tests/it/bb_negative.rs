//! bb v6.1.0's negative tests, as mutations of the fixtures.

use super::batch::{batch_items, Item, METHODS};
use ruint::{aliases::U256, uint};
use soroban_sdk::crypto::bn254::Bn254G1Affine;
use std::{fs, path::Path, process::Command};
use ultrahonk_soroban_verifier::{Flavour, VerifyError};
use ultrahonk_test_utils::{
    circuits, pinned_bb_version, test_env, Fixture, Harness, Layout, Region, BN254_FP_MODULUS,
    BN254_FR_MODULUS, PAIRING_POINTS_SIZE, WORD,
};
use Flavour::{NonZk, Zk};
use Region::*;
use VerifyError::*;

const ONE: U256 = U256::ONE;
const TWO: U256 = uint!(2_U256);
const MAX: U256 = U256::MAX;

/// A proof and its public inputs, edited by region.
#[derive(Clone)]
struct Input {
    proof: Vec<u8>,
    public_inputs: Vec<u8>,
    layout: Layout,
}

impl Input {
    /// Reads word `i` of region `r`.
    fn get(&self, r: Region, i: usize) -> U256 {
        U256::from_be_slice(&self.proof[self.layout.offset(r, i)..][..WORD])
    }

    /// Writes `v` to word `i` of region `r`.
    fn set(&mut self, r: Region, i: usize, v: U256) {
        let at = self.layout.offset(r, i);
        self.proof[at..at + WORD].copy_from_slice(&v.to_be_bytes::<WORD>());
    }

    /// Writes `x` and `y` to words 0 and 1 of region `r`.
    fn point(&mut self, r: Region, x: U256, y: U256) {
        self.set(r, 0, x);
        self.set(r, 1, y);
    }

    /// Writes `v` to each word `ks` of region `r`.
    fn set_words(&mut self, r: Region, ks: impl IntoIterator<Item = usize>, v: U256) {
        ks.into_iter().for_each(|k| self.set(r, k, v));
    }

    /// Adds `v` to word `i` of region `r`, modulo 2^256.
    fn add(&mut self, r: Region, i: usize, v: u64) {
        self.set(r, i, self.get(r, i) + U256::from(v));
    }

    /// Negates the point whose y is word `y` of region `r`; it must not be at infinity.
    fn negate(&mut self, r: Region, y: usize) {
        self.set(r, y, BN254_FP_MODULUS - self.get(r, y));
    }

    /// Adds the generator (1, 2) to the point at word 0 of region `r`.
    fn add_generator(&mut self, r: Region) {
        let env = test_env();
        let at = self.layout.offset(r, 0);
        let bytes: &mut [u8; 2 * WORD] = (&mut self.proof[at..][..2 * WORD]).try_into().unwrap();
        let mut generator = [0; 2 * WORD];
        (generator[WORD - 1], generator[2 * WORD - 1]) = (1, 2);
        let point = |b| Bn254G1Affine::from_array(&env, b);
        *bytes = (point(&*bytes) + point(&generator)).to_array();
    }
}

/// One of bb's negative tests, as a mutation of a fixture.
struct Case {
    /// bb's test name.
    bb_test: &'static str,
    flavours: &'static [Flavour],
    /// The error `verify` must return.
    err: VerifyError,
    mutate: fn(&mut Input),
}

/// A case for both flavours.
const fn all_cases(bb_test: &'static str, err: VerifyError, mutate: fn(&mut Input)) -> Case {
    Case {
        bb_test,
        flavours: const { &Flavour::all() },
        err,
        mutate,
    }
}

/// A case for the ZK flavour only.
const fn zk_case(bb_test: &'static str, err: VerifyError, mutate: fn(&mut Input)) -> Case {
    Case {
        bb_test,
        flavours: &[Zk],
        err,
        mutate,
    }
}

/// A case for the non-ZK flavour only.
const fn nonzk_case(bb_test: &'static str, err: VerifyError, mutate: fn(&mut Input)) -> Case {
    Case {
        bb_test,
        flavours: &[NonZk],
        err,
        mutate,
    }
}

// bb v6.1.0: NegativeTestBase.sol; NegativeTestBaseZK.sol
#[rustfmt::skip]
const CASES: &[Case] = &[
    all_cases("test_InvalidProofLength(0)", ProofLength, |i| i.proof = vec![]),
    all_cases("test_InvalidProofLength(-32)", ProofLength,
        |i| i.proof = vec![0; i.proof.len() - WORD]),
    all_cases("test_InvalidProofLength(+32)", ProofLength,
        |i| i.proof = vec![0; i.proof.len() + WORD]),
    all_cases("test_InvalidProofLength(x2)", ProofLength, |i| i.proof = vec![0; 2 * i.proof.len()]),
    all_cases("test_InvalidProofLength(-1 byte)", ProofLength, |i| _ = i.proof.pop()),
    all_cases("test_InvalidProofLength(+1 byte)", ProofLength, |i| i.proof.push(0)),
    all_cases("test_InvalidProofLength(31 bytes)", ProofLength, |i| i.proof = vec![0; 31]),
    all_cases("test_InvalidPublicInputsLength(0)", PublicInputsLength,
        |i| i.public_inputs = vec![]),
    all_cases("test_InvalidPublicInputsLength(+1)", PublicInputsLength,
        |i| i.public_inputs = vec![0; i.public_inputs.len() + WORD]),
    all_cases("test_InvalidPublicInputsLength(x2)", PublicInputsLength,
        |i| i.public_inputs = vec![0; 2 * i.public_inputs.len()]),
    // Ours: bb takes `bytes32[]`, so it cannot send a partial word.
    all_cases("test_InvalidPublicInputsLength(+1 byte)", PublicInputsLength,
        |i| i.public_inputs.push(0)),
    all_cases("test_InvalidPublicInputsLength(31 bytes)", PublicInputsLength,
        |i| i.public_inputs = vec![0; 31]),
    // Ours: InvalidPoint at parse, and on ZK too; bb tests non-ZK only and fails later,
    // with ShpleminiFailed, SumcheckFailed or a precompile revert.
    all_cases("test_OffCurve_KzgQuotient", InvalidPoint, |i| i.add(Kzg, 1, 7)),
    all_cases("test_OffCurve_WL", InvalidPoint, |i| i.add(W1, 1, 7)),
    all_cases("test_OffCurve_ShplonkQ", InvalidPoint, |i| i.add(ShplonkQ, 1, 7)),
    all_cases("test_OffCurve_GeminiFoldComm", InvalidPoint,
        |i| i.add(Folds, i.layout.words(Folds) - 1, 7)),
    all_cases("test_QPlusOne_WL", InvalidPoint, |i| i.point(W1, BN254_FP_MODULUS + ONE, TWO)),
    all_cases("test_QPlusOne_WR", InvalidPoint, |i| i.point(W2, BN254_FP_MODULUS + ONE, TWO)),
    all_cases("test_QPlusOne_WO", InvalidPoint, |i| i.point(W3, BN254_FP_MODULUS + ONE, TWO)),
    all_cases("test_QPlusOne_KzgQuotient", InvalidPoint,
        |i| i.point(Kzg, BN254_FP_MODULUS + ONE, TWO)),
    zk_case("test_QPlusOne_GeminiMaskingPoly", InvalidPoint,
        |i| i.point(Mask, BN254_FP_MODULUS + ONE, TWO)),
    all_cases("test_TwoQ_WL", InvalidPoint,
        |i| i.point(W1, BN254_FP_MODULUS + BN254_FP_MODULUS, TWO)),
    all_cases("test_ExactQ_WL", InvalidPoint, |i| i.point(W1, BN254_FP_MODULUS, TWO)),
    all_cases("test_YCoordinateExactQ", InvalidPoint, |i| i.set(W1, 1, BN254_FP_MODULUS)),
    all_cases("test_MaxUint256Coordinate", InvalidPoint, |i| i.point(W1, MAX, TWO)),
    zk_case("test_failedCoordinateGeQ", InvalidPoint, |i| {
        let at = i.layout.offset(Kzg, 1);
        i.proof[at] ^= 0xff;
    }),
    all_cases("test_PairingLimbOverflow_Limb0Bit136", LimbOutOfRange,
        |i| i.set(Pairing, 0, ONE << 136)),
    all_cases("test_PairingLimbOverflow_MaxUint256", LimbOutOfRange, |i| i.set(Pairing, 0, MAX)),
    all_cases("test_PairingLimbOverlap", LimbOutOfRange,
        |i| i.set(Pairing, 0, i.get(Pairing, 0) | ONE << 136)),
    all_cases("test_PairingLimbs_AllOverflowing", LimbOutOfRange,
        |i| i.set_words(Pairing, 0..PAIRING_POINTS_SIZE, ONE << 136)),
    all_cases("test_PairingHiLimbOverflow_Bit120", LimbOutOfRange,
        |i| i.set(Pairing, 1, ONE << 120)),
    all_cases("test_PairingHiLimbOverflow_Max136", LimbOutOfRange,
        |i| i.set(Pairing, 3, (ONE << 136) - ONE)),
    all_cases("test_PairingHiLimbOverflow_AllHiLimbs", LimbOutOfRange,
        |i| i.set_words(Pairing, [1, 3, 5, 7], ONE << 120)),
    all_cases("test_PairingLimbs_AllQPlusOne", LimbOutOfRange,
        |i| i.set_words(Pairing, 0..PAIRING_POINTS_SIZE, BN254_FP_MODULUS + ONE)),
    // Ours: InvalidPoint at parse, from the joined pairing point; bb fails later with
    // SumcheckFailed.
    all_cases("test_InvalidPairingPoints", InvalidPoint,
        |i| i.set_words(Pairing, 0..PAIRING_POINTS_SIZE, ONE)),
    all_cases("test_PairingLimbTruncation_HiLimb", InvalidPoint, |i| i.set(Pairing, 1, ONE << 52)),
    all_cases("test_PairingLoLimbMaxValid", InvalidPoint,
        |i| i.set(Pairing, 0, (ONE << 136) - ONE)),
    all_cases("test_PairingReconstructedCoordGeQ", InvalidPoint, |i| {
        i.set(Pairing, 0, U256::ZERO);
        i.set(Pairing, 1, (BN254_FP_MODULUS >> 136) + ONE);
    }),
    all_cases("test_PairingReconstructedCoordJustAboveQ", InvalidPoint, |i| {
        let hi = BN254_FP_MODULUS >> 136;
        i.set(Pairing, 0, BN254_FP_MODULUS - (hi << 136) + ONE);
        i.set(Pairing, 1, hi);
    }),
    // bb tests non-ZK only; honk_zk_contract.hpp, generateEtaChallenge has the same check.
    all_cases("test_PublicInputGreaterThanP", NonCanonicalField, |i| {
        let above_r = (BN254_FR_MODULUS + ONE).to_be_bytes::<WORD>();
        i.public_inputs[..WORD].copy_from_slice(&above_r);
    }),
    all_cases("test_EvaluationGreaterThanP", NonCanonicalField,
        |i| i.set(Evals, 0, BN254_FR_MODULUS + ONE)),
    all_cases("test_SumcheckUnivariateGreaterThanP", NonCanonicalField,
        |i| i.set(Univariates, 0, BN254_FR_MODULUS + ONE)),
    all_cases("testRevertSumcheckFailedRoundCheck", SumcheckFailed, |i| i.add(Univariates, 0, 1)),
    // Ours: on ZK too; bb tests non-ZK only.
    all_cases("testRevertSumcheckFailedFinalCheck", SumcheckFailed,
        |i| i.add(Evals, i.layout.words(Evals) - 1, 1)),
    all_cases("testRevertSumcheckFailedWitnessCommitment", SumcheckFailed, |i| i.negate(W1, 1)),
    zk_case("test_GeminiMaskingPoly_Negated", SumcheckFailed, |i| i.negate(Mask, 1)),
    nonzk_case("testRevertShpleminiFailedGeminiFoldComm", ShpleminiFailed,
        |i| i.negate(Folds, i.layout.words(Folds) - 1)),
    zk_case("testRevertConsistencyCheckFailedGeminiFoldComm", ConsistencyCheckFailed,
        |i| i.negate(Folds, i.layout.words(Folds) - 1)),
    zk_case("testRevertConsistencyCheckFailedFinalCheck", ConsistencyCheckFailed,
        |i| i.add(LibraPolyEvals, 0, 1)),
    all_cases("testRevertShpleminiFailedPairing", ShpleminiFailed, |i| i.add_generator(Kzg)),
];

/// Each case that applies to `flavour`, applied to `fixture`.
fn mutants(fixture: &Fixture, flavour: Flavour) -> Vec<(&'static Case, Input)> {
    let base = Input {
        proof: fixture.proof.clone(),
        public_inputs: fixture.public_inputs.clone(),
        layout: Layout::new(flavour, fixture.bb_values.log_n()),
    };
    let cases = CASES.iter().filter(|case| case.flavours.contains(&flavour));
    cases
        .map(|case| {
            let mut mutant = base.clone();
            (case.mutate)(&mut mutant);
            let same = mutant.proof == base.proof && mutant.public_inputs == base.public_inputs;
            assert!(
                !same,
                "{} {flavour:?}: mutation changed nothing",
                case.bb_test
            );
            (case, mutant)
        })
        .collect()
}

#[test]
fn every_case_is_rejected() {
    for name in circuits() {
        for flavour in Flavour::all() {
            let harness = Harness::of(&name, flavour);
            for (case, mutant) in mutants(&harness.fixture, flavour) {
                let got = harness.verify(&mutant.proof, &mutant.public_inputs);
                assert_eq!(got, Err(case.err), "{name} {flavour:?} {}", case.bb_test);
            }
        }
    }
}

#[test]
fn batches_reject_each_mutant_with_the_single_proof_error() {
    for flavour in Flavour::all() {
        let h = Harness::default(flavour);
        let valid: Item = (&h.fixture.proof, &h.fixture.public_inputs);
        for (case, mutant) in mutants(&h.fixture, flavour) {
            // The batch length checks have their own error-order tests.
            if matches!(case.err, ProofLength | PublicInputsLength) {
                continue;
            }
            let bad: Item = (&mutant.proof, &mutant.public_inputs);
            for items in [&[valid, bad][..], &[bad, valid, valid][..]] {
                let batch = batch_items(&h, items);
                for &(verify, separate) in METHODS {
                    assert_eq!(
                        verify(&h.verifier, &batch),
                        Err(case.err),
                        "{flavour:?} {} in a batch of {} separate={separate}",
                        case.bb_test,
                        items.len()
                    );
                }
            }
        }
    }
}

/// Whether `bb verify` accepts a proof and its public inputs; `dir` holds the files.
fn bb_accepts(dir: &Path, flavour: Flavour, vk: &[u8], proof: &[u8], public_inputs: &[u8]) -> bool {
    for (file, bytes) in [
        ("vk", vk),
        ("proof", proof),
        ("public_inputs", public_inputs),
    ] {
        fs::write(dir.join(file), bytes).unwrap();
    }
    let target = if flavour.is_zk() { "evm" } else { "evm-no-zk" };
    let out = Command::new("bb")
        .current_dir(dir)
        .args(["verify", "-t", target])
        .args("-k vk -p proof -i public_inputs".split(' '))
        .output()
        .expect("bb is not on PATH");
    out.status.success()
}

/// Checks that bb also rejects every mutant, and accepts every fixture.
/// Run it after a change to `CASES`, `Layout`, the fixtures or the bb version:
/// `cargo test -p ultrahonk_soroban_verifier --test it bb_negative::bb_rejects_every_case
/// -- --ignored`, with bb on `PATH`.
#[test]
#[ignore = "needs bb 6.1.0 on PATH"]
fn bb_rejects_every_case() {
    let out = Command::new("bb")
        .arg("--version")
        .output()
        .expect("bb is not on PATH");
    let version = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        version.trim(),
        pinned_bb_version(),
        "bb on PATH is not the version `toolchain` pins"
    );
    let dir = std::env::temp_dir().join(format!("ultrahonk-negative-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let mut accepted = vec![];
    for name in circuits() {
        for flavour in Flavour::all() {
            let fixture = Fixture::load(&name, flavour);
            let valid = bb_accepts(
                &dir,
                flavour,
                &fixture.vk,
                &fixture.proof,
                &fixture.public_inputs,
            );
            assert!(valid, "{name} {flavour:?}: bb rejects the fixture");
            for (case, mutant) in mutants(&fixture, flavour) {
                if bb_accepts(
                    &dir,
                    flavour,
                    &fixture.vk,
                    &mutant.proof,
                    &mutant.public_inputs,
                ) {
                    accepted.push(format!("{name} {flavour:?} {}", case.bb_test));
                }
            }
        }
    }
    fs::remove_dir_all(&dir).unwrap();
    assert!(accepted.is_empty(), "bb accepts:\n{}", accepted.join("\n"));
}
