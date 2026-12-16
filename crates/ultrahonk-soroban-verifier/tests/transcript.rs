//! The public-input checks and delta, and the hashes `verify` makes for the transcript.

use ruint::{aliases::U256, uint};
use soroban_sdk::xdr::ContractCostType;
use soroban_sdk::{testutils::Ledger, Bytes, Env};
use ultrahonk_soroban_verifier::field::Fr;
use ultrahonk_soroban_verifier::proof::load_proof;
use ultrahonk_soroban_verifier::public_inputs::{check_public_inputs, compute_public_input_delta};
use ultrahonk_soroban_verifier::transcript::generate_transcript;
use ultrahonk_soroban_verifier::types::{Proof, Transcript};
use ultrahonk_soroban_verifier::{Flavour, UltraHonkVerifier, VerifyError};
use ultrahonk_test_utils::{circuits, Fixture, Reference};

const WORD: usize = 32;
const FLAVOURS: [Flavour; 2] = [Flavour::NonZk, Flavour::Zk];

/// BN254 scalar-field modulus `r`.
const R: U256 = uint!(0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001_U256);

fn test_env() -> Env {
    let env = Env::default();
    env.ledger().set_protocol_version(28);
    env.cost_estimate().budget().reset_unlimited();
    env
}

/// A circuit's proof of one flavour with a verifier built from its key.
struct Case {
    env: Env,
    proof_bytes: Vec<u8>,
    public_inputs: Vec<u8>,
    reference: Reference,
    verifier: UltraHonkVerifier,
    log_n: usize,
    proof: Proof,
}

impl Case {
    fn of(name: &str, flavour: Flavour) -> Self {
        let env = test_env();
        let fixture = Fixture::load(name, flavour);
        let verifier =
            UltraHonkVerifier::new(&env, flavour, &Bytes::from_slice(&env, &fixture.vk)).unwrap();
        let log_n = verifier.vk().log_circuit_size as usize;
        let proof = load_proof(
            &env,
            flavour,
            log_n,
            &Bytes::from_slice(&env, &fixture.proof),
        )
        .unwrap();
        Self {
            env,
            proof_bytes: fixture.proof,
            public_inputs: fixture.public_inputs,
            reference: fixture.reference,
            verifier,
            log_n,
            proof,
        }
    }

    fn simple_circuit() -> Self {
        Self::of("simple_circuit", Flavour::NonZk)
    }

    fn bytes(&self, bytes: &[u8]) -> Bytes {
        Bytes::from_slice(&self.env, bytes)
    }

    fn transcript_of(&self, proof: &Proof, public_inputs: &[u8], vk_hash: &Fr) -> Transcript {
        generate_transcript(
            &self.env,
            proof,
            &self.bytes(public_inputs),
            vk_hash,
            self.log_n,
        )
    }

    fn transcript(&self) -> Transcript {
        self.transcript_of(&self.proof, &self.public_inputs, self.verifier.vk_hash())
    }

    fn delta(&self, public_inputs: &[u8], beta: &Fr, gamma: &Fr) -> Result<Fr, VerifyError> {
        compute_public_input_delta(
            &self.env,
            &self.bytes(public_inputs),
            &self.proof.pairing_point_object,
            beta,
            gamma,
            self.verifier.vk().pub_inputs_offset,
        )
    }

    /// The error `verify` gives for the circuit's proof with `public_inputs`.
    fn verify(&self, public_inputs: &[u8]) -> VerifyError {
        self.verifier
            .verify(&self.bytes(&self.proof_bytes), &self.bytes(public_inputs))
            .unwrap_err()
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn word_at(bytes: &[u8], index: usize) -> U256 {
    U256::from_be_slice(&bytes[index * WORD..(index + 1) * WORD])
}

fn with_word(bytes: &[u8], index: usize, word: U256) -> Vec<u8> {
    let mut out = bytes.to_vec();
    out[index * WORD..(index + 1) * WORD].copy_from_slice(&word.to_be_bytes::<WORD>());
    out
}

/// The delta needs only β and γ from the transcript. With bb's values for
/// both it is checked on its own, so a wrong delta is told apart from a
/// wrong challenge.
#[test]
fn the_delta_equals_bbs_given_bbs_beta_and_gamma() {
    let names = circuits();
    for (name, flavour) in names.iter().flat_map(|n| FLAVOURS.map(|f| (n, f))) {
        let case = Case::of(name, flavour);
        let beta = Fr::from_array(&case.env, &case.reference.word("challenges.beta"));
        let gamma = Fr::from_array(&case.env, &case.reference.word("challenges.gamma"));
        let delta = case.delta(&case.public_inputs, &beta, &gamma).unwrap();
        assert_eq!(
            hex(&delta.to_bytes()),
            hex(&case.reference.word("publicInputsDelta")),
            "{name} {flavour:?}"
        );
    }
}

#[test]
fn verify_rejects_public_inputs_of_another_count() {
    for name in ["simple_circuit", "many_pubs"] {
        let case = Case::of(name, Flavour::NonZk);
        let inputs = &case.public_inputs;
        assert_eq!(
            inputs.len() / WORD + 8,
            case.verifier.vk().num_public_inputs as usize
        );
        let mut one_more = inputs.clone();
        one_more.extend([0u8; WORD]);
        let mut one_byte_more = inputs.clone();
        one_byte_more.push(0);

        for wrong in [
            &inputs[..0],
            &inputs[..inputs.len() - WORD],
            &inputs[..inputs.len() - 1],
            &one_byte_more,
            &one_more,
        ] {
            assert_eq!(
                case.verify(wrong),
                VerifyError::PublicInputsLength,
                "{name}, {} bytes",
                wrong.len()
            );
        }
        assert_eq!(case.verify(inputs), VerifyError::NotImplemented, "{name}");
    }
}

/// Audit L-02 and its follow-up: `v + r` is the same scalar as `v`. The
/// transcript would hash it as written and the delta would reduce it, so it
/// is rejected before either reads it.
#[test]
fn verify_rejects_a_public_input_at_or_above_r() {
    let case = Case::of("many_pubs", Flavour::NonZk);
    let inputs = &case.public_inputs;
    for i in 0..inputs.len() / WORD {
        for word in [word_at(inputs, i) + R, R, U256::MAX] {
            assert_eq!(
                case.verify(&with_word(inputs, i, word)),
                VerifyError::NonCanonicalField,
                "input {i}"
            );
        }
    }
    // The length is checked first, as in bb.
    let mut bad_and_short = with_word(inputs, 0, R);
    bad_and_short.truncate(inputs.len() - WORD);
    assert_eq!(case.verify(&bad_and_short), VerifyError::PublicInputsLength);
}

#[test]
fn check_public_inputs_accepts_what_the_key_expects() {
    for name in circuits() {
        let case = Case::of(&name, Flavour::NonZk);
        assert_eq!(
            check_public_inputs(&case.bytes(&case.public_inputs), case.verifier.vk()),
            Ok(()),
            "{name}"
        );
    }
}

/// `r - 1` is the largest canonical value and is accepted in every slot.
#[test]
fn the_largest_canonical_public_input_is_accepted() {
    let case = Case::of("many_pubs", Flavour::NonZk);
    for i in 0..case.public_inputs.len() / WORD {
        let largest = with_word(&case.public_inputs, i, R - U256::ONE);
        assert_eq!(
            check_public_inputs(&case.bytes(&largest), case.verifier.vk()),
            Ok(()),
            "input {i}"
        );
    }
}

/// A circuit can have no public inputs of its own. Its key then counts only
/// the eight limbs of the pairing-point object, and the caller passes
/// nothing. No fixture is such a circuit, so the key here is made from one
/// that is not.
#[test]
fn a_circuit_without_public_inputs_takes_an_empty_buffer() {
    let case = Case::simple_circuit();
    let mut vk = case.verifier.vk().clone();
    vk.num_public_inputs = 8;

    assert_eq!(check_public_inputs(&case.bytes(&[]), &vk), Ok(()));
    assert_eq!(
        check_public_inputs(&case.bytes(&[0u8; WORD]), &vk),
        Err(VerifyError::PublicInputsLength)
    );
    // The delta is then a quotient over the eight limbs alone.
    let t = case.transcript();
    assert!(case
        .delta(&[], &t.rel_params.beta, &t.rel_params.gamma)
        .is_ok());
}

/// Audit 969a141: a zero denominator is an error. With β = 1 and γ = 6 the
/// first denominator factor is `γ - β·(offset + 1) + input`, which is zero
/// for an input of zero at offset 5.
#[test]
fn a_zero_denominator_is_rejected() {
    let case = Case::simple_circuit();
    let env = &case.env;
    assert_eq!(case.verifier.vk().pub_inputs_offset, 5);
    let beta = Fr::one(env);
    let gamma = Fr::from_u64(env, 6);
    let zero_input = [0u8; WORD];

    assert_eq!(
        case.delta(&zero_input, &beta, &gamma),
        Err(VerifyError::InvertOfZero)
    );
    // The factors after the first are `γ - 6 - k` for the eight limbs, which
    // are zero in this proof, so γ from 6 to 14 gives a zero and 5 does not.
    assert!(case
        .delta(&zero_input, &beta, &Fr::from_u64(env, 5))
        .is_ok());
    assert_eq!(
        case.delta(&zero_input, &beta, &Fr::from_u64(env, 14)),
        Err(VerifyError::InvertOfZero)
    );
    assert!(case
        .delta(&zero_input, &beta, &Fr::from_u64(env, 15))
        .is_ok());
}

/// `verify` derives the challenges of both flavours. Its result does not
/// show that yet, because the stages after the transcript are not ported and
/// it ends in `NotImplemented` either way. The number of Keccak hashes it
/// makes does: `10 + log_n` for a non-ZK proof, and one more, for the Libra
/// challenge, for a ZK proof.
#[test]
fn verify_makes_the_hashes_of_the_transcript() {
    for name in circuits() {
        for flavour in FLAVOURS {
            let case = Case::of(&name, flavour);
            let hashes = || {
                case.env
                    .cost_estimate()
                    .budget()
                    .tracker(ContractCostType::ComputeKeccak256Hash)
                    .iterations
            };
            let expected = 10 + case.log_n as u64 + u64::from(flavour == Flavour::Zk);

            let before = hashes();
            assert_eq!(
                case.verify(&case.public_inputs),
                VerifyError::NotImplemented,
                "{name} {flavour:?}"
            );
            assert_eq!(hashes() - before, expected, "{name} {flavour:?}");

            // Public inputs that do not fit the key are rejected before the
            // first hash.
            let before = hashes();
            assert_eq!(
                case.verify(&[]),
                VerifyError::PublicInputsLength,
                "{name} {flavour:?}"
            );
            assert_eq!(hashes() - before, 0, "{name} {flavour:?}");
        }
    }
}

#[test]
fn the_proof_is_read_before_the_public_inputs() {
    let case = Case::simple_circuit();
    assert!(!case.public_inputs.is_empty());
    let short = &case.proof_bytes[..case.proof_bytes.len() - WORD];
    assert_eq!(
        case.verifier.verify(&case.bytes(short), &case.bytes(&[])),
        Err(VerifyError::ProofLength)
    );
}

#[test]
fn public_input_counts_below_eight_are_rejected() {
    let case = Case::simple_circuit();
    let mut vk = case.verifier.vk().clone();
    for count in [0, 7] {
        vk.num_public_inputs = count;
        assert_eq!(
            check_public_inputs(&case.bytes(&[]), &vk),
            Err(VerifyError::PublicInputsLength)
        );
    }
}
