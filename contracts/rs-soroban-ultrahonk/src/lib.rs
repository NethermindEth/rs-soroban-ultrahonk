#![no_std]

//! Verify UltraHonk proofs against a key and flavour fixed at deployment.
//! Check both [`UltraHonkVerifierContract::vk_bytes`] and
//! [`UltraHonkVerifierContract::flavour`] before trusting an instance.
//! A successful call neither identifies the submitter nor prevents replay.

use soroban_sdk::{
    contract, contracterror, contractimpl, contracttype, panic_with_error, symbol_short, Bytes,
    Env, Symbol,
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

/// Contract state and deployment errors. Key parsing and proof verification
/// use [`VkLoadError`] and [`VerifyError`] respectively.
#[contracterror]
#[repr(u32)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Error {
    /// The requested key or flavour is missing from instance storage.
    VkNotSet = 1,
    /// Constructor has already been called; VK and flavour are immutable.
    AlreadyInitialized = 2,
    /// The ZK flavour was requested from a build without the `zk` feature.
    ZkNotEnabled = 3,
}

#[contractimpl]
impl UltraHonkVerifierContract {
    fn key_vk() -> Symbol {
        symbol_short!("vk")
    }

    fn key_flavour() -> Symbol {
        symbol_short!("flavour")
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
    /// Raises [`Error::AlreadyInitialized`] if a key is already stored or
    /// [`Error::ZkNotEnabled`] if a build without the `zk` feature receives
    /// [`Flavour::Zk`].
    pub fn __constructor(env: Env, vk_bytes: Bytes, flavour: Flavour) -> Result<(), VkLoadError> {
        if env.storage().instance().has(&Self::key_vk()) {
            panic_with_error!(&env, Error::AlreadyInitialized);
        }
        if flavour == Flavour::Zk && !cfg!(feature = "zk") {
            panic_with_error!(&env, Error::ZkNotEnabled);
        }
        let _ = UltraHonkVerifier::new(&env, flavour.into(), &vk_bytes)?;
        env.storage().instance().set(&Self::key_vk(), &vk_bytes);
        env.storage().instance().set(&Self::key_flavour(), &flavour);
        Ok(())
    }

    /// Return the stored verification key bytes for auditability.
    ///
    /// # Errors
    ///
    /// Returns [`Error::VkNotSet`] if the key is missing.
    pub fn vk_bytes(env: Env) -> Result<Bytes, Error> {
        env.storage()
            .instance()
            .get(&Self::key_vk())
            .ok_or(Error::VkNotSet)
    }

    /// Return the flavour of the proofs this instance accepts.
    ///
    /// # Errors
    ///
    /// Returns [`Error::VkNotSet`] if the flavour is missing.
    pub fn flavour(env: Env) -> Result<Flavour, Error> {
        env.storage()
            .instance()
            .get(&Self::key_flavour())
            .ok_or(Error::VkNotSet)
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
    /// Raises [`Error::VkNotSet`] if the key or flavour is missing or
    /// [`VkLoadError`] if the key cannot be reloaded. A typed client's
    /// `try_verify_proof` reports these as `Err(Err(InvokeError::Contract(code)))`.
    pub fn verify_proof(
        env: Env,
        public_inputs: Bytes,
        proof_bytes: Bytes,
    ) -> Result<(), VerifyError> {
        // A function returns one error type, so errors of the stored state are raised as panics.
        let vk_bytes = Self::vk_bytes(env.clone()).unwrap_or_else(|e| panic_with_error!(&env, e));
        let flavour = Self::flavour(env.clone()).unwrap_or_else(|e| panic_with_error!(&env, e));
        let verifier = UltraHonkVerifier::new(&env, flavour.into(), &vk_bytes)
            .unwrap_or_else(|e| panic_with_error!(&env, e));
        verifier.verify(&proof_bytes, &public_inputs)
    }
}
