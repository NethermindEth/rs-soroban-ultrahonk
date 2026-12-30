#![cfg_attr(not(test), no_std)]

//! The host-independent part of the UltraHonk verifier for Barretenberg 6.1.0 Keccak proofs
//! on BN254: the scalar field, the key and proof parsers, the Fiat–Shamir transcript, the
//! public-input checks and delta, the relations, sumcheck, the ZK consistency check, the
//! Shplemini batch opening, the fold of a recursive proof's pairing points into the final
//! pairing check, and [`verify::verify`], which runs them all.
//!
//! The crate has no dependencies and makes no host call. Every host operation of the verifier
//! is a method of [`host::Host`]. The parser takes the curve checks from the caller as a
//! [`proof::Curve`], the part of a `Host` it needs; the pairing fold takes a whole `Host`.
//! The transcript takes Keccak-256 from the caller as a [`transcript::Keccak`]; the checks
//! take the challenges as arguments, in a [`types::Transcript`]. A value the caller computes
//! elsewhere, such as an inverse, enters as a hint that this crate checks: see
//! [`field::Fr::checked_inverse`].
//!
//! Build this crate at `opt-level = 2` or `3`, which cost the same; `"s"` costs about 2-5% more.

pub mod consistency;
pub mod field;
pub mod host;
pub mod pairing;
pub mod point;
pub mod proof;
pub mod public_inputs;
pub mod relations;
pub mod shplemini;
pub mod sumcheck;
pub mod transcript;
pub mod types;
pub mod verify;
pub mod vk;

/// Why a check of this crate rejected a proof.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum CheckError {
    /// A sumcheck round or the final relation check failed.
    SumcheckFailed,
    /// ZK only: the Gemini challenge lies in the Libra subgroup.
    GeminiChallengeInSubgroup,
    /// ZK only: the Libra evaluations are inconsistent.
    ConsistencyCheckFailed,
    /// The key's `log_circuit_size` is out of range, an opening denominator is zero, or the
    /// host inverse of the opening denominators is wrong.
    ShpleminiFailed,
}
