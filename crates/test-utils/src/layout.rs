//! The element and kind of every word of a proof, written from bb's `loadProof` (v6.1.0,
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

/// A proof element, in bb's order.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Element {
    PairingPoints,
    GeminiMaskingPoly,
    W1,
    W2,
    W3,
    LookupReadCounts,
    LookupReadTags,
    W4,
    LookupInverses,
    ZPerm,
    /// Libra commitment `i`, of 0 to 2.
    LibraCommitment(usize),
    LibraSum,
    SumcheckUnivariates,
    GeminiMaskingEval,
    SumcheckEvaluations,
    LibraEvaluation,
    GeminiFoldComms,
    GeminiAEvaluations,
    LibraPolyEvals,
    ShplonkQ,
    KzgQuotient,
}

/// The words of one element.
enum Words {
    /// The four points of the pairing-point object, each coordinate as a low and a high limb.
    Limbs,
    Points(usize),
    Scalars(usize),
}

impl Words {
    fn slots(&self) -> Vec<Slot> {
        match *self {
            Words::Limbs => [Slot::LowLimb, Slot::HighLimb].repeat(4),
            Words::Points(n) => [Slot::PointX, Slot::PointY].repeat(n),
            Words::Scalars(n) => [Slot::Scalar].repeat(n),
        }
    }
}

/// Every element of the proof in bb's order, with no words for an element the flavour lacks.
fn elements(flavour: Flavour, log_n: usize) -> [(Element, Words); 23] {
    use Element::*;
    use Words::*;
    let zk = usize::from(flavour == Flavour::Zk);
    [
        (PairingPoints, Limbs),
        (GeminiMaskingPoly, Points(zk)),
        (W1, Points(1)),
        (W2, Points(1)),
        (W3, Points(1)),
        (LookupReadCounts, Points(1)),
        (LookupReadTags, Points(1)),
        (W4, Points(1)),
        (LookupInverses, Points(1)),
        (ZPerm, Points(1)),
        (LibraCommitment(0), Points(zk)),
        (LibraSum, Scalars(zk)),
        (SumcheckUnivariates, Scalars(log_n * (8 + zk))),
        (GeminiMaskingEval, Scalars(zk)),
        (SumcheckEvaluations, Scalars(41)),
        (LibraEvaluation, Scalars(zk)),
        (LibraCommitment(1), Points(zk)),
        (LibraCommitment(2), Points(zk)),
        (GeminiFoldComms, Points(log_n - 1)),
        (GeminiAEvaluations, Scalars(log_n)),
        (LibraPolyEvals, Scalars(4 * zk)),
        (ShplonkQ, Points(1)),
        (KzgQuotient, Points(1)),
    ]
}

/// The kind of every word of a proof, in the order bb writes them.
pub fn layout(flavour: Flavour, log_n: usize) -> Vec<Slot> {
    elements(flavour, log_n)
        .iter()
        .flat_map(|(_, words)| words.slots())
        .collect()
}

/// Index of the first word of `element`. Panics if the flavour has no such element.
pub fn word_of(flavour: Flavour, log_n: usize, element: Element) -> usize {
    let mut word = 0;
    for (e, words) in elements(flavour, log_n) {
        let slots = words.slots();
        if e == element {
            assert!(!slots.is_empty(), "{flavour:?} has no {element:?}");
            return word;
        }
        word += slots.len();
    }
    panic!("no element {element:?}")
}
