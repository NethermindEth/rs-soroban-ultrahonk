#![no_std]

//! Verify a non-ZK proof of a Poseidon2 preimage with the identity circuit.
//! The example accepts a public hash supplied with each proof. Anyone can
//! replay a valid call, so success does not authenticate the caller. The
//! non-ZK proof can reveal information about the preimage.

use soroban_sdk::{contract, contractimpl, panic_with_error, symbol_short, Bytes, Env, Symbol};
use ultrahonk_soroban_verifier::{Flavour, UltraHonkVerifier, VerifyError, VkLoadError};

/// Identity verification contract.
///
/// The verification key (VK) is immutable: it is set once at deployment time
/// and cannot be changed afterwards. The deployer is solely responsible for
/// supplying the correct VK. There is no admin key, governance mechanism, or
/// upgrade path to modify the VK after deployment.
///
/// Callers should verify the stored VK (via `vk_bytes`) matches the expected
/// circuit before trusting proofs.
#[contract]
pub struct IdentityContract;

#[contractimpl]
impl IdentityContract {
    /// The contract checks non-ZK proofs.
    const FLAVOUR: Flavour = Flavour::NonZk;

    fn key_vk() -> Symbol {
        symbol_short!("vk")
    }

    /// Validate and store the key for the identity circuit.
    ///
    /// # Errors
    ///
    /// Returns [`VkLoadError`] if the verifier cannot load the key.
    pub fn __constructor(env: Env, vk_bytes: Bytes) -> Result<(), VkLoadError> {
        // Validate VK bytes by attempting to parse them before storing.
        // This rejects empty, truncated, or structurally invalid VKs at deploy time.
        let _ = UltraHonkVerifier::new(&env, Self::FLAVOUR, &vk_bytes)?;
        env.storage().instance().set(&Self::key_vk(), &vk_bytes);
        Ok(())
    }

    /// Return the original key bytes for comparison with a trusted key.
    pub fn vk_bytes(env: Env) -> Bytes {
        env.storage()
            .instance()
            .get(&Self::key_vk())
            .expect("the constructor stores the key")
    }

    /// Verify a non-ZK proof against the stored key. For the identity
    /// circuit, `public_inputs` is one 32-byte big-endian Poseidon2 hash.
    /// The contract stores neither the hash nor a record of the call.
    ///
    /// # Errors
    ///
    /// Returns [`VerifyError`] if the proof or public inputs fail verification.
    ///
    /// # Panics
    ///
    /// Raises [`VkLoadError`] if the verifier cannot reload the key.
    pub fn prove_identity(
        env: Env,
        public_inputs: Bytes,
        proof_bytes: Bytes,
    ) -> Result<(), VerifyError> {
        // A function returns one error type, so errors of the stored key are raised as panics.
        let verifier = UltraHonkVerifier::new(&env, Self::FLAVOUR, &Self::vk_bytes(env.clone()))
            .unwrap_or_else(|e| panic_with_error!(&env, e));
        verifier.verify(&proof_bytes, &public_inputs)
    }
}
