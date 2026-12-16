//! [`Harness`]: a circuit's fixture with a verifier built from its key.

use crate::proof::{self, Element};
use crate::{test_env, Fixture, Flavour, Slot, DEFAULT_CIRCUIT};
use soroban_sdk::{Bytes, Env};
use ultrahonk_soroban_verifier::{UltraHonkVerifier, VerifyError};

/// A circuit's proof of one flavour, with a verifier built from its key.
pub struct Harness {
    pub env: Env,
    pub fixture: Fixture,
    pub verifier: UltraHonkVerifier,
}

impl Harness {
    /// Loads `name`'s fixture of `flavour` and builds a verifier from its key.
    pub fn of(name: &str, flavour: Flavour) -> Self {
        let env = test_env();
        let fixture = Fixture::load(name, flavour);
        let verifier =
            UltraHonkVerifier::new(&env, flavour, &Bytes::from_slice(&env, &fixture.vk)).unwrap();
        Self {
            env,
            fixture,
            verifier,
        }
    }

    /// The harness of `DEFAULT_CIRCUIT`, whose doc gives the shape tests rely on.
    pub fn default(flavour: Flavour) -> Self {
        Self::of(DEFAULT_CIRCUIT, flavour)
    }

    /// The circuit's log size, from bb's values.
    pub fn log_n(&self) -> usize {
        self.fixture.bb_values.log_n()
    }

    /// Indices of the words of the proof that hold `slot`.
    pub fn slot_words(&self, slot: Slot) -> Vec<usize> {
        let slots = proof::layout(self.verifier.flavour(), self.log_n());
        (0..slots.len()).filter(|&i| slots[i] == slot).collect()
    }

    /// Index of the first word of `element` in the proof.
    pub fn word_of(&self, element: Element) -> usize {
        proof::word_of(self.verifier.flavour(), self.log_n(), element)
    }

    /// `bytes` as `Bytes` in the harness's `Env`.
    pub fn bytes(&self, bytes: &[u8]) -> Bytes {
        Bytes::from_slice(&self.env, bytes)
    }

    /// `verify`'s result for `proof` with `public_inputs`.
    pub fn verify(&self, proof: &[u8], public_inputs: &[u8]) -> Result<(), VerifyError> {
        self.verifier
            .verify(&self.bytes(proof), &self.bytes(public_inputs))
    }

    /// The error `verify` gives for `proof` with the circuit's public inputs.
    pub fn verify_proof(&self, proof: &[u8]) -> VerifyError {
        self.verify(proof, &self.fixture.public_inputs).unwrap_err()
    }

    /// The error `verify` gives for the circuit's proof with `public_inputs`.
    pub fn verify_inputs(&self, public_inputs: &[u8]) -> VerifyError {
        self.verify(&self.fixture.proof, public_inputs).unwrap_err()
    }
}
