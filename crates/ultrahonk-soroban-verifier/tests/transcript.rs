//! `verify`'s checks of the public inputs and its transcript hashes, through the public API.

use ruint::{aliases::U256, uint};
use soroban_sdk::xdr::ContractCostType;
use soroban_sdk::{testutils::Ledger, Bytes, Env};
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
    verifier: UltraHonkVerifier,
    log_n: usize,
    reference: Reference,
}

impl Case {
    fn of(name: &str, flavour: Flavour) -> Self {
        let env = test_env();
        let fixture = Fixture::load(name, flavour);
        let verifier =
            UltraHonkVerifier::new(&env, flavour, &Bytes::from_slice(&env, &fixture.vk)).unwrap();
        let log_n = verifier.vk().log_circuit_size as usize;
        Self {
            env,
            proof_bytes: fixture.proof,
            public_inputs: fixture.public_inputs,
            verifier,
            log_n,
            reference: fixture.reference,
        }
    }

    fn simple_circuit() -> Self {
        Self::of("simple_circuit", Flavour::NonZk)
    }

    fn bytes(&self, bytes: &[u8]) -> Bytes {
        Bytes::from_slice(&self.env, bytes)
    }

    /// The error `verify` gives for the circuit's proof with `public_inputs`.
    fn verify(&self, public_inputs: &[u8]) -> VerifyError {
        self.verifier
            .verify(&self.bytes(&self.proof_bytes), &self.bytes(public_inputs))
            .unwrap_err()
    }
}

fn word_at(bytes: &[u8], index: usize) -> U256 {
    U256::from_be_slice(&bytes[index * WORD..(index + 1) * WORD])
}

fn with_word(bytes: &[u8], index: usize, word: U256) -> Vec<u8> {
    let mut out = bytes.to_vec();
    out[index * WORD..(index + 1) * WORD].copy_from_slice(&word.to_be_bytes::<WORD>());
    out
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
        assert_eq!(
            case.verifier
                .verify(&case.bytes(&case.proof_bytes), &case.bytes(inputs)),
            Ok(()),
            "{name}"
        );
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
            let expected = 10
                + case.log_n as u64
                + u64::from(flavour == Flavour::Zk)
                + u64::from(!case.reference.flag("shplemini.pairingPointsDefault"));

            let before = hashes();
            assert_eq!(
                case.verifier.verify(
                    &case.bytes(&case.proof_bytes),
                    &case.bytes(&case.public_inputs)
                ),
                Ok(()),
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
