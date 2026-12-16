//! [`Harness`]: a circuit's fixture with a verifier built from its key.

use crate::{test_env, Fixture, Flavour};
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

    /// The circuit's log size, from bb's values.
    pub fn log_n(&self) -> usize {
        self.fixture.reference.log_n()
    }

    /// `bytes` as `Bytes` in the harness's `Env`.
    pub fn bytes(&self, bytes: &[u8]) -> Bytes {
        Bytes::from_slice(&self.env, bytes)
    }

    /// The error `verify` gives for `proof` with the circuit's public inputs.
    pub fn verify_proof(&self, proof: &[u8]) -> VerifyError {
        self.verifier
            .verify(&self.bytes(proof), &self.bytes(&self.fixture.public_inputs))
            .unwrap_err()
    }

    /// The error `verify` gives for the circuit's proof with `public_inputs`.
    pub fn verify_inputs(&self, public_inputs: &[u8]) -> VerifyError {
        self.verifier
            .verify(&self.bytes(&self.fixture.proof), &self.bytes(public_inputs))
            .unwrap_err()
    }
}
