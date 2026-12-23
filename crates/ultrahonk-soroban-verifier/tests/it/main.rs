//! Tests of the verifier through its public API only.
//!
//! Every test module builds into this one binary, so all the tests run in
//! parallel; cargo runs separate test binaries one after another. See
//! <https://matklad.github.io/2021/02/27/delete-cargo-integration-tests.html>.

mod batch;
mod bb_negative;
mod generated;
mod proof;
mod public_inputs;
mod transcript;
mod verify;
mod vk;
