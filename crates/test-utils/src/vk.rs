//! bb's key layout: three header words, then 28 commitments, written from bb's
//! `loadVerificationKey` (v6.1.0, `honk_contract.hpp`) and not from the parser.

use crate::WORD;

/// The kind of word at a verification key offset.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Slot {
    /// One of the three header words (log circuit size, public input count, offset).
    Header,
    /// The x-coordinate of a key commitment.
    PointX,
    /// The y-coordinate of a key commitment.
    PointY,
}

/// Bytes in bb's key.
pub const BYTES: usize = FIRST_POINT + POINTS * 2 * WORD;

/// Offset of the first commitment, after the three header words.
pub const FIRST_POINT: usize = 3 * WORD;

/// Commitments in bb's key.
pub const POINTS: usize = crate::NUMBER_OF_PRECOMPUTED_ENTITIES;

/// The kind of every word of a key, in the order bb writes them.
pub fn layout() -> Vec<Slot> {
    let mut slots = vec![Slot::Header; FIRST_POINT / WORD];
    slots.extend([Slot::PointX, Slot::PointY].repeat(POINTS));
    slots
}
