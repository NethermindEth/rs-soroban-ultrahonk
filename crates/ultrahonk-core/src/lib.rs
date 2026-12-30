#![cfg_attr(not(test), no_std)]

//! The host-independent part of the UltraHonk verifier: so far, the BN254 scalar field.

pub mod field;
