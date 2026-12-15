//! `verify` end to end: every committed proof is accepted, and a proof with
//! one element changed is rejected with the error of the check that catches
//! the change.
//!
//! Each changed proof is first read back with [`load_proof`], so that the
//! reader cannot be what rejects it. The positions of the elements are
//! written from bb's `loadProof` (v6.1.0, `honk_contract.hpp` and
//! `honk_zk_contract.hpp`), not taken from the parser.

use soroban_sdk::{testutils::Ledger, Bytes, Env};
use std::{fs, path::Path};
use ultrahonk_soroban_verifier::field::Fr;
use ultrahonk_soroban_verifier::proof::load_proof;
use ultrahonk_soroban_verifier::public_inputs::check_public_inputs;
use ultrahonk_soroban_verifier::types::{G1Point, Proof};
use ultrahonk_soroban_verifier::{Flavour, UltraHonkVerifier, VerifyError};
use ultrahonk_test_utils::{circuits, Fixture};

const FLAVOURS: [Flavour; 2] = [Flavour::NonZk, Flavour::Zk];
const WORD: usize = 32;

fn test_env() -> Env {
    let env = Env::default();
    env.ledger().set_protocol_version(28);
    env.cost_estimate().budget().reset_unlimited();
    env
}

/// The proof elements the tests change.
#[derive(Clone, Copy, Debug)]
enum Element {
    GeminiMasking,
    W1,
    FirstUnivariate,
    LastEvaluation,
    LastFold,
    FirstLibraPolyEval,
    KzgQuotient,
}

/// The index of an element's first word. A point is two words, `x` then `y`.
fn word(flavour: Flavour, log_n: usize, element: Element) -> usize {
    use Element::*;
    let l = log_n;
    match (flavour, element) {
        (Flavour::NonZk, W1) => 8,
        (Flavour::NonZk, FirstUnivariate) => 24,
        (Flavour::NonZk, LastEvaluation) => 64 + 8 * l,
        (Flavour::NonZk, LastFold) => 61 + 10 * l,
        (Flavour::NonZk, KzgQuotient) => 65 + 11 * l,
        (Flavour::NonZk, GeminiMasking | FirstLibraPolyEval) => {
            panic!("a non-ZK proof has no {element:?}")
        }
        (Flavour::Zk, GeminiMasking) => 8,
        (Flavour::Zk, W1) => 10,
        (Flavour::Zk, FirstUnivariate) => 29,
        (Flavour::Zk, LastEvaluation) => 70 + 9 * l,
        (Flavour::Zk, LastFold) => 72 + 11 * l,
        (Flavour::Zk, FirstLibraPolyEval) => 74 + 12 * l,
        (Flavour::Zk, KzgQuotient) => 80 + 12 * l,
    }
}

fn negated(_: &Env, point: G1Point) -> G1Point {
    G1Point(-point.0)
}

fn plus_generator(env: &Env, point: G1Point) -> G1Point {
    G1Point(point.0 + G1Point::generator(env).0)
}

fn at_infinity(env: &Env, _: G1Point) -> G1Point {
    G1Point::infinity(env)
}

fn with_bytes(proof: &[u8], word: usize, bytes: &[u8]) -> Vec<u8> {
    let mut out = proof.to_vec();
    out[word * WORD..][..bytes.len()].copy_from_slice(bytes);
    out
}

/// A circuit's proof of one flavour, with a verifier built from its key.
struct Case {
    env: Env,
    flavour: Flavour,
    verifier: UltraHonkVerifier,
    proof: Vec<u8>,
    public_inputs: Vec<u8>,
    log_n: usize,
}

impl Case {
    fn of(name: &str, flavour: Flavour) -> Self {
        let env = test_env();
        let fixture = Fixture::load(name, flavour);
        let verifier =
            UltraHonkVerifier::new(&env, flavour, &Bytes::from_slice(&env, &fixture.vk)).unwrap();
        let log_n = verifier.vk().log_circuit_size as usize;
        let words = match flavour {
            Flavour::NonZk => 67 + 11 * log_n,
            Flavour::Zk => 82 + 12 * log_n,
        };
        assert_eq!(fixture.proof.len(), words * WORD, "{name} {flavour:?}");
        Self {
            env,
            flavour,
            verifier,
            proof: fixture.proof,
            public_inputs: fixture.public_inputs,
            log_n,
        }
    }

    fn verify(&self, proof: &[u8], public_inputs: &[u8]) -> Result<(), VerifyError> {
        self.verifier.verify(
            &Bytes::from_slice(&self.env, proof),
            &Bytes::from_slice(&self.env, public_inputs),
        )
    }

    /// `proof` as the reader returns it, which must accept it.
    fn load(&self, proof: &[u8]) -> Proof {
        load_proof(
            &self.env,
            self.flavour,
            self.log_n,
            &Bytes::from_slice(&self.env, proof),
        )
        .unwrap_or_else(|e| panic!("{:?}: the reader rejects the proof: {e:?}", self.flavour))
    }

    /// The proof with the scalar at `element` increased by one, and the new
    /// scalar.
    fn plus_one(&self, element: Element) -> (Vec<u8>, Fr) {
        let at = word(self.flavour, self.log_n, element);
        let old = self.proof[at * WORD..][..WORD].try_into().unwrap();
        let new = Fr::from_array(&self.env, old) + Fr::one(&self.env);
        (with_bytes(&self.proof, at, &new.to_bytes()), new)
    }

    /// The proof with the point at `element` replaced by `change` of it, and
    /// the new point.
    fn with_point(
        &self,
        element: Element,
        change: fn(&Env, G1Point) -> G1Point,
    ) -> (Vec<u8>, G1Point) {
        let at = word(self.flavour, self.log_n, element);
        let old = self.proof[at * WORD..][..2 * WORD].try_into().unwrap();
        let new = change(&self.env, G1Point::try_from_bytes(&self.env, old).unwrap());
        (with_bytes(&self.proof, at, &new.to_bytes()), new)
    }
}

#[test]
fn every_committed_proof_verifies() {
    let names = circuits();
    assert!(names.len() >= 10);
    for name in &names {
        for flavour in FLAVOURS {
            let case = Case::of(name, flavour);
            assert_eq!(
                case.verify(&case.proof, &case.public_inputs),
                Ok(()),
                "{name} {flavour:?}"
            );
        }
    }
}

#[test]
fn the_tornado_e2e_proof_verifies() {
    let case = Case::of("tornado", Flavour::NonZk);
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../circuits/tornado/fixtures/e2e");
    let read = |file: &str| fs::read(dir.join(file)).unwrap();
    assert_eq!(
        case.verify(&read("non_zk.proof"), &read("public_inputs")),
        Ok(())
    );
}

// bb v6.1.0: NegativeTestBase.sol and NegativeTestBaseZK.sol, testRevertSumcheckFailedRoundCheck
#[test]
fn a_changed_round_univariate_fails_sumcheck() {
    for name in ["simple_circuit", "coverage"] {
        for flavour in FLAVOURS {
            let case = Case::of(name, flavour);
            let (bad, value) = case.plus_one(Element::FirstUnivariate);
            assert_eq!(case.load(&bad).sumcheck_univariates[0][0], value);
            assert_eq!(
                case.verify(&bad, &case.public_inputs),
                Err(VerifyError::SumcheckFailed),
                "{name} {flavour:?}"
            );
        }
    }
}

// bb v6.1.0: NegativeTestBase.sol, testRevertSumcheckFailedFinalCheck
#[test]
fn a_changed_sumcheck_evaluation_fails_the_final_check() {
    for flavour in FLAVOURS {
        let case = Case::of("simple_circuit", flavour);
        let (bad, value) = case.plus_one(Element::LastEvaluation);
        assert_eq!(case.load(&bad).sumcheck_evaluations.last(), Some(&value));
        assert_eq!(
            case.verify(&bad, &case.public_inputs),
            Err(VerifyError::SumcheckFailed),
            "{flavour:?}"
        );
    }
}

// bb v6.1.0: NegativeTestBase.sol and NegativeTestBaseZK.sol,
// testRevertSumcheckFailedWitnessCommitment; NegativeTestBaseZK.sol, test_GeminiMaskingPoly_Negated
#[test]
fn a_negated_witness_commitment_fails_sumcheck() {
    for flavour in FLAVOURS {
        let case = Case::of("simple_circuit", flavour);
        let (bad, point) = case.with_point(Element::W1, negated);
        assert_eq!(case.load(&bad).w1, point);
        assert_eq!(
            case.verify(&bad, &case.public_inputs),
            Err(VerifyError::SumcheckFailed),
            "{flavour:?}"
        );
    }

    let case = Case::of("simple_circuit", Flavour::Zk);
    let (bad, point) = case.with_point(Element::GeminiMasking, negated);
    assert_eq!(case.load(&bad).zk.unwrap().gemini_masking_poly, point);
    assert_eq!(
        case.verify(&bad, &case.public_inputs),
        Err(VerifyError::SumcheckFailed)
    );
}

// bb v6.1.0: NegativeTestBase.sol, testRevertShpleminiFailedGeminiFoldComm;
// NegativeTestBaseZK.sol, testRevertConsistencyCheckFailedGeminiFoldComm
#[test]
fn a_negated_fold_commitment_fails_the_opening() {
    for (flavour, expected) in [
        (Flavour::NonZk, VerifyError::ShpleminiFailed),
        (Flavour::Zk, VerifyError::ConsistencyCheckFailed),
    ] {
        let case = Case::of("simple_circuit", flavour);
        let (bad, point) = case.with_point(Element::LastFold, negated);
        assert_eq!(case.load(&bad).gemini_fold_comms[case.log_n - 2], point);
        assert_eq!(
            case.verify(&bad, &case.public_inputs),
            Err(expected),
            "{flavour:?}"
        );
    }
}

// bb v6.1.0: NegativeTestBase.sol and NegativeTestBaseZK.sol, testRevertShpleminiFailedPairing
#[test]
fn a_shifted_kzg_quotient_fails_the_pairing() {
    for name in ["simple_circuit", "recursive"] {
        for flavour in FLAVOURS {
            let case = Case::of(name, flavour);
            let (bad, point) = case.with_point(Element::KzgQuotient, plus_generator);
            assert_eq!(case.load(&bad).kzg_quotient, point);
            assert_eq!(
                case.verify(&bad, &case.public_inputs),
                Err(VerifyError::ShpleminiFailed),
                "{name} {flavour:?}"
            );
        }
    }
}

// bb v6.1.0: NegativeTestBaseZK.sol, testRevertConsistencyCheckFailedFinalCheck
#[test]
fn a_changed_libra_evaluation_fails_the_consistency_check() {
    let case = Case::of("simple_circuit", Flavour::Zk);
    let (bad, value) = case.plus_one(Element::FirstLibraPolyEval);
    assert_eq!(case.load(&bad).zk.unwrap().libra_poly_evals[0], value);
    assert_eq!(
        case.verify(&bad, &case.public_inputs),
        Err(VerifyError::ConsistencyCheckFailed)
    );
}

#[test]
fn a_proof_checked_against_another_key_fails_sumcheck() {
    for flavour in FLAVOURS {
        let case = Case::of("simple_circuit", flavour);
        let other = Case::of("fib_chain", flavour);
        assert_eq!(other.log_n, case.log_n);
        assert_eq!(
            other.verifier.vk().num_public_inputs,
            case.verifier.vk().num_public_inputs
        );
        assert_ne!(other.verifier.vk_hash(), case.verifier.vk_hash());
        other.load(&case.proof);
        assert_eq!(
            other.verify(&case.proof, &case.public_inputs),
            Err(VerifyError::SumcheckFailed),
            "{flavour:?}"
        );
    }
}

#[test]
fn a_changed_public_input_fails_sumcheck() {
    for name in ["simple_circuit", "many_pubs"] {
        for flavour in FLAVOURS {
            let case = Case::of(name, flavour);
            let last = case.public_inputs.len() - WORD;
            let old = case.public_inputs[last..].try_into().unwrap();
            let new = Fr::from_array(&case.env, old) + Fr::one(&case.env);
            let mut inputs = case.public_inputs.clone();
            inputs[last..].copy_from_slice(&new.to_bytes());
            assert_ne!(inputs, case.public_inputs);
            assert_eq!(
                check_public_inputs(&Bytes::from_slice(&case.env, &inputs), case.verifier.vk()),
                Ok(())
            );
            assert_eq!(
                case.verify(&case.proof, &inputs),
                Err(VerifyError::SumcheckFailed),
                "{name} {flavour:?}"
            );
        }
    }
}

#[test]
fn points_at_infinity_are_rejected_without_a_trap() {
    for flavour in FLAVOURS {
        for name in ["simple_circuit", "recursive"] {
            let case = Case::of(name, flavour);
            let (bad, point) = case.with_point(Element::KzgQuotient, at_infinity);
            assert_eq!(case.load(&bad).kzg_quotient, point);
            assert_eq!(
                case.verify(&bad, &case.public_inputs),
                Err(VerifyError::ShpleminiFailed),
                "{name} {flavour:?}"
            );
        }

        let case = Case::of("simple_circuit", flavour);
        let (bad, point) = case.with_point(Element::W1, at_infinity);
        assert_eq!(case.load(&bad).w1, point);
        assert_eq!(
            case.verify(&bad, &case.public_inputs),
            Err(VerifyError::SumcheckFailed),
            "{flavour:?}"
        );
    }
}
