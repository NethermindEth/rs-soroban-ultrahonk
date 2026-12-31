#![no_std]

//! Verify UltraHonk proofs against a key and flavour fixed at deployment.
//! Check both [`UltraHonkVerifierContract::vk_bytes`] and
//! [`UltraHonkVerifierContract::flavour`] before trusting an instance.
//! A successful call neither identifies the submitter nor prevents replay.

use soroban_sdk::{contract, contractimpl, symbol_short, Bytes, Env, Symbol};
pub use ultrahonk_soroban_verifier::{BatchItem, Flavour};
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

#[contractimpl]
impl UltraHonkVerifierContract {
    fn key_verifier() -> Symbol {
        symbol_short!("verifier")
    }

    fn verifier(env: &Env) -> UltraHonkVerifier {
        env.storage()
            .instance()
            .get(&Self::key_verifier())
            .expect("the constructor stores the verifier")
    }

    /// Validate the verification key and store it with the selected flavour.
    /// Both flavours use the same key for a circuit.
    ///
    /// # Errors
    ///
    /// Returns [`VkLoadError`] if the verifier cannot load `vk_bytes`.
    pub fn __constructor(env: Env, vk_bytes: Bytes, flavour: Flavour) -> Result<(), VkLoadError> {
        let verifier = UltraHonkVerifier::new(&env, flavour, &vk_bytes)?;
        env.storage()
            .instance()
            .set(&Self::key_verifier(), &verifier);
        Ok(())
    }

    /// Return the stored verification key bytes for auditability.
    pub fn vk_bytes(env: Env) -> Bytes {
        Self::verifier(&env).vk_bytes()
    }

    /// Return the flavour of the proofs this instance accepts.
    pub fn flavour(env: Env) -> Flavour {
        Self::verifier(&env).flavour()
    }

    /// Verify `proof_bytes` against the stored key and flavour. Supply the
    /// public inputs in circuit order as concatenated 32-byte big-endian
    /// field elements. The proof already contains the pairing points.
    ///
    /// # Errors
    ///
    /// Returns [`VerifyError`] if verification fails. A proof of the other
    /// flavour for this circuit returns [`VerifyError::ProofLength`].
    pub fn verify_proof(
        env: Env,
        public_inputs: Bytes,
        proof_bytes: Bytes,
    ) -> Result<(), VerifyError> {
        Self::verifier(&env).verify(&proof_bytes, &public_inputs)
    }

    /// Verify a batch of proofs against the stored key and flavour. The batch
    /// succeeds only if every proof is valid for its own public inputs.
    ///
    /// Two or more proofs share one pairing check. By default, each proof
    /// folds in any pairing points it carries. Building this contract with
    /// `experimental-recursive-batch` selects `verify_batch_separate_pairs`,
    /// which weights each carried pair separately. A batch of one uses
    /// the same checks as `verify_proof`.
    ///
    /// # Errors
    ///
    /// Returns [`VerifyError::InvalidBatch`] for an empty batch or an element
    /// that fails to decode as a [`BatchItem`]. An invalid proof returns its
    /// verification error. If several items are invalid, the error is unspecified.
    pub fn verify_batch(env: Env, items: soroban_sdk::Vec<BatchItem>) -> Result<(), VerifyError> {
        let verifier = Self::verifier(&env);
        #[cfg(feature = "experimental-recursive-batch")]
        return verifier.verify_batch_separate_pairs(&items);
        #[cfg(not(feature = "experimental-recursive-batch"))]
        verifier.verify_batch(&items)
    }
}
