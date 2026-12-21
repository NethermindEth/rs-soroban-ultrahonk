#![no_std]
use soroban_sdk::{
    contract, contracterror, contractimpl, contracttype, symbol_short, Bytes, Env, Symbol,
};
use ultrahonk_soroban_verifier::{self as verifier, UltraHonkVerifier, VerifyError, VkLoadError};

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

/// The flavour of the proofs an instance accepts, chosen at deployment.
///
/// It crosses the contract boundary as a `u32`: 0 for non-ZK, 1 for ZK. An
/// enum without values would travel as a vector holding a symbol, and reading
/// and writing that pulls four more host functions into the Wasm. Every
/// import is paid each time the Wasm is instantiated, so on deployment and on
/// every `verify_proof` call.
#[contracttype]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
#[repr(u32)]
pub enum Flavour {
    /// Proofs made with `bb prove -t evm-no-zk`. They do not hide the witness.
    NonZk = 0,
    /// Zero-knowledge proofs, made with `bb prove -t evm`. The constructor
    /// accepts this flavour only when the contract is built with the `zk`
    /// feature.
    Zk = 1,
}

impl From<Flavour> for verifier::Flavour {
    fn from(flavour: Flavour) -> Self {
        match flavour {
            Flavour::NonZk => verifier::Flavour::NonZk,
            Flavour::Zk => verifier::Flavour::Zk,
        }
    }
}

#[contracterror]
#[repr(u32)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Error {
    /// VK byte slice does not match the expected exact length.
    VkInvalidLength = 1,
    /// VK header contains out-of-range structural parameters.
    VkInvalidParameters = 2,
    /// Proof byte slice does not match the expected exact length. A proof of
    /// the flavour this instance was not deployed with fails this way.
    ProofParseError = 3,
    /// Cryptographic verification failed.
    VerificationFailed = 4,
    /// No VK and flavour have been stored in contract instance storage.
    VkNotSet = 5,
    /// Constructor has already been called; VK and flavour are immutable.
    AlreadyInitialized = 6,
    /// A VK G1 commitment was malformed: a coordinate at or above the base field
    /// modulus, a point that is not on the BN254 curve, or a sigma, ID or
    /// Lagrange commitment at infinity.
    VkInvalidPoint = 7,
    /// The ZK flavour was requested from a build without the `zk` feature.
    ZkNotEnabled = 8,
}

impl From<VkLoadError> for Error {
    fn from(e: VkLoadError) -> Self {
        match e {
            VkLoadError::InvalidLength => Error::VkInvalidLength,
            VkLoadError::InvalidParameters => Error::VkInvalidParameters,
            VkLoadError::InvalidPoint => Error::VkInvalidPoint,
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
    fn key_vk() -> Symbol {
        symbol_short!("vk")
    }

    fn key_flavour() -> Symbol {
        symbol_short!("flavour")
    }

    /// Initialize the on-chain VK and proof flavour once at deploy time.
    /// Validates the VK bytes by parsing them before storage so that empty or
    /// malformed VKs are rejected at deployment time.
    pub fn __constructor(env: Env, vk_bytes: Bytes, flavour: Flavour) -> Result<(), Error> {
        if env.storage().instance().has(&Self::key_vk()) {
            return Err(Error::AlreadyInitialized);
        }
        if flavour == Flavour::Zk && !cfg!(feature = "zk") {
            return Err(Error::ZkNotEnabled);
        }
        let _ = UltraHonkVerifier::new(&env, flavour.into(), &vk_bytes)?;
        env.storage().instance().set(&Self::key_vk(), &vk_bytes);
        env.storage().instance().set(&Self::key_flavour(), &flavour);
        Ok(())
    }

    /// Return the stored verification key bytes for auditability.
    pub fn vk_bytes(env: Env) -> Result<Bytes, Error> {
        env.storage()
            .instance()
            .get(&Self::key_vk())
            .ok_or(Error::VkNotSet)
    }

    /// Return the flavour of the proofs this instance accepts.
    pub fn flavour(env: Env) -> Result<Flavour, Error> {
        env.storage()
            .instance()
            .get(&Self::key_flavour())
            .ok_or(Error::VkNotSet)
    }

    /// Verify an UltraHonk proof of the stored flavour using the stored VK.
    pub fn verify_proof(env: Env, public_inputs: Bytes, proof_bytes: Bytes) -> Result<(), Error> {
        let vk_bytes = Self::vk_bytes(env.clone())?;
        let flavour = Self::flavour(env.clone())?;
        // Deserialize verification key bytes
        let verifier = UltraHonkVerifier::new(&env, flavour.into(), &vk_bytes)?;

        // Verify
        verifier.verify(&proof_bytes, &public_inputs)?;
        Ok(())
    }
}
