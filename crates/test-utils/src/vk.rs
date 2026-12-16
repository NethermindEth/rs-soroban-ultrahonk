//! bb's key layout: three header words, then 28 commitments, written from bb's
//! `loadVerificationKey` (v6.1.0, `honk_contract.hpp`) and not from the parser.

use crate::{Slot, WORD};

/// Bytes in bb's key.
pub const BYTES: usize = 1888;

/// Offset of the first commitment, after the three header words.
pub const FIRST_POINT: usize = 3 * WORD;

/// Commitments in bb's key.
pub const POINTS: usize = 28;

/// The kind of every word of a key, in the order bb writes them.
pub fn layout() -> Vec<Slot> {
    let mut slots = vec![Slot::Header; FIRST_POINT / WORD];
    slots.extend([Slot::PointX, Slot::PointY].repeat(POINTS));
    slots
}
