//! [`Harness`]: a circuit's fixture with a verifier built from its key.

use crate::{
    test_env, with_word, word_at, Fixture, Flavour, Layout, Region, Slot, BN254_FR_MODULUS,
    DEFAULT_CIRCUIT, WORD,
};
use ruint::aliases::U256;
use soroban_sdk::{Bytes, Env};
use ultrahonk_soroban_verifier::{UltraHonkVerifier, VerifyError};

/// A circuit's proof of one flavour, with a verifier built from its key.
pub struct Harness {
    /// Soroban environment shared by the verifier and the test inputs.
    pub env: Env,
    /// Committed proof, key, public inputs and reference values for this test.
    pub fixture: Fixture,
    /// Verifier bound to the key and flavour selected when the harness was built.
    pub verifier: UltraHonkVerifier,
}

impl Harness {
    /// Load the named circuit's fixture and build a verifier for `flavour`.
    ///
    /// # Panics
    ///
    /// Panics if [`Fixture::load`] fails or the verifier rejects the key.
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

    /// Layout of the fixture proof.
    pub fn layout(&self) -> Layout {
        Layout::new(self.verifier.flavour(), self.log_n())
    }

    /// A copy of the proof with `sumcheck_univariates[0][0]` increased by one.
    pub fn proof_with_changed_first_univariate(&self) -> Vec<u8> {
        let index = self.layout().offset(Region::Univariates, 0) / WORD;
        let value = word_at(&self.fixture.proof, index).add_mod(U256::ONE, BN254_FR_MODULUS);
        with_word(&self.fixture.proof, index, value)
    }

    /// Indices of the words of the proof that hold `slot`.
    pub fn slot_words(&self, slot: Slot) -> Vec<usize> {
        let slots = self.layout().slots();
        (0..slots.len()).filter(|&i| slots[i] == slot).collect()
    }

    /// `bytes` as `Bytes` in the harness's `Env`.
    pub fn bytes(&self, bytes: &[u8]) -> Bytes {
        Bytes::from_slice(&self.env, bytes)
    }

    /// Verify the supplied proof and public inputs with the harness's key and flavour.
    ///
    /// # Errors
    ///
    /// Returns the [`VerifyError`] from [`UltraHonkVerifier::verify`].
    pub fn verify(&self, proof: &[u8], public_inputs: &[u8]) -> Result<(), VerifyError> {
        self.verifier
            .verify(&self.bytes(proof), &self.bytes(public_inputs))
    }

    /// Return the error from checking the supplied proof with the fixture's public inputs.
    ///
    /// # Panics
    ///
    /// Panics if verification succeeds. Use [`Self::verify`] to handle either outcome.
    pub fn verify_proof(&self, proof: &[u8]) -> VerifyError {
        self.verify(proof, &self.fixture.public_inputs).unwrap_err()
    }

    /// Return the error from checking the fixture's proof with the supplied public inputs.
    ///
    /// # Panics
    ///
    /// Panics if verification succeeds. Use [`Self::verify`] to handle either outcome.
    pub fn verify_inputs(&self, public_inputs: &[u8]) -> VerifyError {
        self.verify(&self.fixture.proof, public_inputs).unwrap_err()
    }
}
