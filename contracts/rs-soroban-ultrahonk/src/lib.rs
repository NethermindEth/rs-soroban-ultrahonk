#![no_std]
use soroban_sdk::{contract, contracterror, contractimpl, symbol_short, Bytes, Env, Symbol};
use ultrahonk_soroban_verifier::{Flavour, UltraHonkVerifier, VerifyError, VkLoadError};

/// On-chain UltraHonk proof verifier.
///
/// The verification key (VK) is immutable: it is set once at deployment time
/// and cannot be changed afterwards. The deployer is solely responsible for
/// supplying the correct VK. There is no admin key, governance mechanism, or
/// upgrade path to modify the VK after deployment.
///
/// **Trust model:** This wrapper has no governor, no deployer auth, and no
/// access controls. Anyone can deploy an instance with an arbitrary VK.
/// Callers MUST independently verify the stored VK (via `vk_bytes`) against
/// a known-good circuit before trusting any proofs verified by this contract.
/// Do not rely on the contract address alone as a trust anchor.
#[contract]
pub struct UltraHonkVerifierContract;

#[contracterror]
#[repr(u32)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Error {
    /// VK byte slice does not match the expected exact length.
    VkInvalidLength = 1,
    /// VK header contains out-of-range structural parameters.
    VkInvalidParameters = 2,
    /// Proof byte slice does not match the expected exact length.
    ProofParseError = 3,
    /// Cryptographic verification failed.
    VerificationFailed = 4,
    /// No VK has been stored in contract instance storage.
    VkNotSet = 5,
    /// Constructor has already been called; VK is immutable.
    AlreadyInitialized = 6,
    /// A VK G1 commitment was malformed: a coordinate at or above the base field
    /// modulus, a point not on the BN254 curve, or the point at infinity.
    VkInvalidPoint = 7,
}

impl From<VkLoadError> for Error {
    fn from(e: VkLoadError) -> Self {
        match e {
            VkLoadError::InvalidLength => Error::VkInvalidLength,
            VkLoadError::InvalidParameters => Error::VkInvalidParameters,
            VkLoadError::InvalidPoint => Error::VkInvalidPoint,
            // Key loading is not ported to bb 6.1 yet, so no key is accepted.
            VkLoadError::NotImplemented => Error::VkInvalidParameters,
        }
    }
}

impl From<VerifyError> for Error {
    fn from(e: VerifyError) -> Self {
        match e {
            VerifyError::ProofLength => Error::ProofParseError,
            _ => Error::VerificationFailed,
        }
    }
}

#[contractimpl]
impl UltraHonkVerifierContract {
    /// The contract checks non-ZK proofs until it takes the flavour at
    /// deployment.
    const FLAVOUR: Flavour = Flavour::NonZk;

    fn key_vk() -> Symbol {
        symbol_short!("vk")
    }

    /// Initialize the on-chain VK once at deploy time.
    /// Validates the VK bytes by parsing them before storage so that empty or
    /// malformed VKs are rejected at deployment time.
    pub fn __constructor(env: Env, vk_bytes: Bytes) -> Result<(), Error> {
        if env.storage().instance().has(&Self::key_vk()) {
            return Err(Error::AlreadyInitialized);
        }
        let _ = UltraHonkVerifier::new(&env, Self::FLAVOUR, &vk_bytes)?;
        env.storage().instance().set(&Self::key_vk(), &vk_bytes);
        Ok(())
    }

    /// Return the stored verification key bytes for auditability.
    pub fn vk_bytes(env: Env) -> Result<Bytes, Error> {
        env.storage()
            .instance()
            .get(&Self::key_vk())
            .ok_or(Error::VkNotSet)
    }

    /// Verify an UltraHonk proof using the stored VK.
    pub fn verify_proof(env: Env, public_inputs: Bytes, proof_bytes: Bytes) -> Result<(), Error> {
        let vk_bytes: Bytes = env
            .storage()
            .instance()
            .get(&Self::key_vk())
            .ok_or(Error::VkNotSet)?;
        // Deserialize verification key bytes
        let verifier = UltraHonkVerifier::new(&env, Self::FLAVOUR, &vk_bytes)?;

        // Verify
        verifier.verify(&proof_bytes, &public_inputs)?;
        Ok(())
    }
}
