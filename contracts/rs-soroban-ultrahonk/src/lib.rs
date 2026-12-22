#![no_std]

//! Verify UltraHonk proofs against a key and flavour fixed at deployment.
//! Check both [`UltraHonkVerifierContract::vk_bytes`] and
//! [`UltraHonkVerifierContract::flavour`] before trusting an instance.
//! A successful call neither identifies the submitter nor prevents replay.

use soroban_sdk::{
    contract, contracterror, contractimpl, panic_with_error, symbol_short, Bytes, Env, Symbol,
};
pub use ultrahonk_soroban_verifier::Flavour;
use ultrahonk_soroban_verifier::{UltraHonkVerifier, VerifyError, VkLoadError};

/// On-chain UltraHonk proof verifier.
///
/// The verification key (VK) and the proof flavour are immutable: they are set
/// once at deployment time and cannot be changed afterwards. The deployer is
/// solely responsible for supplying the correct ones. There is no admin key,
/// governance mechanism, or upgrade path to modify them after deployment.
///
/// **Trust model:** This wrapper has no governor, no deployer auth, and no
/// access controls. Anyone can deploy an instance with an arbitrary VK and
/// either flavour. Callers MUST independently verify the stored VK (via
/// `vk_bytes`) against a known-good circuit, and the stored flavour (via
/// `flavour`), before trusting any proofs verified by this contract. The VK
/// alone does not settle the flavour, because both flavours of a circuit share
/// one key. Do not rely on the contract address alone as a trust anchor.
#[contract]
pub struct UltraHonkVerifierContract;

/// Contract state and deployment errors. Key parsing and proof verification
/// use [`VkLoadError`] and [`VerifyError`] respectively.
#[contracterror]
#[repr(u32)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Error {
    /// The verifier is missing from instance storage.
    VkNotSet = 1,
    /// Constructor has already been called; VK and flavour are immutable.
    AlreadyInitialized = 2,
}

#[contractimpl]
impl UltraHonkVerifierContract {
    fn key_verifier() -> Symbol {
        symbol_short!("verifier")
    }

    fn verifier(env: &Env) -> Result<UltraHonkVerifier, Error> {
        env.storage()
            .instance()
            .get(&Self::key_verifier())
            .ok_or(Error::VkNotSet)
    }

    /// Validate the verification key and store it with the selected flavour.
    /// Both flavours use the same key for a circuit.
    ///
    /// # Errors
    ///
    /// Returns [`VkLoadError`] if the verifier cannot load `vk_bytes`.
    ///
    /// # Panics
    ///
    /// Raises [`Error::AlreadyInitialized`] if a verifier is already stored.
    pub fn __constructor(env: Env, vk_bytes: Bytes, flavour: Flavour) -> Result<(), VkLoadError> {
        if env.storage().instance().has(&Self::key_verifier()) {
            panic_with_error!(&env, Error::AlreadyInitialized);
        }
        let verifier = UltraHonkVerifier::new(&env, flavour, &vk_bytes)?;
        env.storage()
            .instance()
            .set(&Self::key_verifier(), &verifier);
        Ok(())
    }

    /// Return the stored verification key bytes for auditability.
    ///
    /// # Errors
    ///
    /// Returns [`Error::VkNotSet`] if the stored verifier is missing.
    pub fn vk_bytes(env: Env) -> Result<Bytes, Error> {
        Ok(Self::verifier(&env)?.vk_bytes())
    }

    /// Return the flavour of the proofs this instance accepts.
    ///
    /// # Errors
    ///
    /// Returns [`Error::VkNotSet`] if the stored verifier is missing.
    pub fn flavour(env: Env) -> Result<Flavour, Error> {
        Ok(Self::verifier(&env)?.flavour())
    }

    /// Verify `proof_bytes` against the stored key and flavour. Supply the
    /// public inputs in circuit order as concatenated 32-byte big-endian
    /// field elements. The proof already contains the pairing points.
    ///
    /// # Errors
    ///
    /// Returns [`VerifyError`] if verification fails. A proof of the other
    /// flavour for this circuit returns [`VerifyError::ProofLength`].
    ///
    /// # Panics
    ///
    /// Raises [`Error::VkNotSet`] if the stored verifier is missing. A typed
    /// client's `try_verify_proof` reports this as
    /// `Err(Err(InvokeError::Contract(1)))`. The stored key is not checked again.
    pub fn verify_proof(
        env: Env,
        public_inputs: Bytes,
        proof_bytes: Bytes,
    ) -> Result<(), VerifyError> {
        // A function returns one error type, so errors of the stored state are raised as panics.
        let verifier = Self::verifier(&env).unwrap_or_else(|e| panic_with_error!(&env, e));
        verifier.verify(&proof_bytes, &public_inputs)
    }
}
