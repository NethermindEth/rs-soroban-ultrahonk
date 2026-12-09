#![no_std]
use soroban_sdk::{contract, contracterror, contractimpl, symbol_short, Bytes, Env, Symbol};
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
impl IdentityContract {
    /// The contract checks non-ZK proofs.
    const FLAVOUR: Flavour = Flavour::NonZk;

    fn key_vk() -> Symbol {
        symbol_short!("vk")
    }

    pub fn __constructor(env: Env, vk_bytes: Bytes) -> Result<(), Error> {
        if env.storage().instance().has(&Self::key_vk()) {
            return Err(Error::AlreadyInitialized);
        }
        // Validate VK bytes by attempting to parse them before storing.
        // This rejects empty, truncated, or structurally invalid VKs at deploy time.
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

    pub fn prove_identity(env: Env, public_inputs: Bytes, proof_bytes: Bytes) -> Result<(), Error> {
        let vk_bytes: Bytes = env
            .storage()
            .instance()
            .get(&Self::key_vk())
            .ok_or(Error::VkNotSet)?;

        let verifier = UltraHonkVerifier::new(&env, Self::FLAVOUR, &vk_bytes)?;

        verifier.verify(&proof_bytes, &public_inputs)?;

        Ok(())
    }
}
