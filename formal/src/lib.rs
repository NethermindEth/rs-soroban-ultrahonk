//! One claim, stated in Rust: the optimised verifier equals the one published as 0.2.0-beta.1.
//!
//! [`verify_checks`] holds the claim. `ultrahonk-core` is the optimised verifier's own crate, not
//! a copy, and the `reference_*` modules are the published verifier.

pub mod group;
pub mod group_checks;
pub mod host_log;
pub mod reference;
pub mod reference_consistency;
pub mod reference_error;
pub mod reference_pairing;
pub mod reference_proof;
pub mod reference_public_inputs;
pub mod reference_relations;
pub mod reference_shplemini;
pub mod reference_sumcheck;
pub mod reference_transcript;
pub mod reference_verify;
pub mod reference_vk;
pub mod verify_checks;
