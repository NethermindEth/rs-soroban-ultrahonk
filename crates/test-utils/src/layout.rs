//! The kind of every word of a proof, written from bb's `loadProof` (v6.1.0,
//! `honk_contract.hpp` and `honk_zk_contract.hpp`) and not from the parser.

use crate::Flavour;

/// What one 32-byte word of a proof holds.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Slot {
    /// A limb of the pairing-point object that must be below 2^136.
    LowLimb,
    /// A limb of the pairing-point object that must be below 2^120.
    HighLimb,
    Scalar,
    PointX,
    PointY,
}

/// The kind of every word of a proof, in the order bb writes them.
pub fn layout(flavour: Flavour, log_n: usize) -> Vec<Slot> {
    let zk = flavour == Flavour::Zk;
    let mut slots = Vec::new();
    let points = |slots: &mut Vec<Slot>, n: usize| {
        for _ in 0..n {
            slots.extend([Slot::PointX, Slot::PointY]);
        }
    };
    let scalars = |slots: &mut Vec<Slot>, n: usize| slots.extend([Slot::Scalar].repeat(n));

    for _ in 0..4 {
        slots.extend([Slot::LowLimb, Slot::HighLimb]);
    }
    if zk {
        points(&mut slots, 1); // Gemini masking commitment
    }
    points(&mut slots, 8); // w1, w2, w3, read counts, read tags, w4, inverses, z_perm
    if zk {
        points(&mut slots, 1); // Libra commitment 0
        scalars(&mut slots, 1); // Libra sum
    }
    scalars(&mut slots, log_n * if zk { 9 } else { 8 }); // sumcheck rounds
    scalars(&mut slots, if zk { 42 } else { 41 }); // sumcheck evaluations
    if zk {
        scalars(&mut slots, 1); // Libra evaluation
        points(&mut slots, 2); // Libra commitments 1 and 2
    }
    points(&mut slots, log_n - 1); // Gemini folds
    scalars(&mut slots, log_n); // Gemini evaluations
    if zk {
        scalars(&mut slots, 4); // Libra polynomial evaluations
    }
    points(&mut slots, 2); // Shplonk quotient, KZG quotient
    slots
}
