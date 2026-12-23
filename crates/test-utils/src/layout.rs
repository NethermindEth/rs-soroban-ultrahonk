//! Word layout of a bb v6.1.0 proof, written from bb's `loadProof`, not from the parser.
// bb v6.1.0: honk_contract.hpp, loadProof; honk_zk_contract.hpp, loadProof

use crate::{
    Flavour, BATCHED_RELATION_PARTIAL_LENGTH, LIBRA_EVALUATIONS, NUMBER_OF_ENTITIES,
    NUMBER_OF_ENTITIES_ZK, PAIRING_POINTS_SIZE, WORD, ZK_BATCHED_RELATION_PARTIAL_LENGTH,
};

/// Words in one G1 point: `x`, then `y`.
const POINT: usize = 2;

/// A named region of a proof. Point regions hold `x` then `y` for each point.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Region {
    /// The pairing-point object: 8 limbs, low then high for each coordinate.
    Pairing,
    /// ZK only: the Gemini masking commitment.
    Mask,
    /// Commitment to the first witness wire.
    W1,
    /// Commitment to the second witness wire.
    W2,
    /// Commitment to the third witness wire.
    W3,
    /// Commitment to the lookup read counts.
    ReadCounts,
    /// Commitment to the lookup read tags.
    ReadTags,
    /// Commitment to the fourth witness wire.
    W4,
    /// Commitment to the lookup inverses.
    Inverses,
    /// Commitment to the permutation grand product.
    ZPerm,
    /// First Libra commitment, before the sumcheck rounds. ZK only.
    Libra0,
    /// Libra sum used to form the initial sumcheck target. ZK only.
    LibraSum,
    /// Sumcheck univariates, `log_n` rounds.
    Univariates,
    /// Sumcheck evaluations. On ZK, word 0 is the Gemini masking evaluation.
    Evals,
    /// Libra evaluation used in the final sumcheck target. ZK only.
    LibraEval,
    /// Second Libra commitment, after the Libra evaluation. ZK only.
    Libra1,
    /// Third Libra commitment, before the Gemini fold commitments. ZK only.
    Libra2,
    /// Gemini fold commitments, `log_n - 1` points.
    Folds,
    /// Gemini evaluations, `log_n` words.
    GeminiEvals,
    /// Four Libra polynomial evaluations used in the consistency check. ZK only.
    LibraPolyEvals,
    /// Shplonk quotient commitment.
    ShplonkQ,
    /// KZG quotient commitment.
    Kzg,
}

use Region::*;

impl Region {
    /// The wire commitments, in the order of bb's `WIRE` enum.
    // bb v6.1.0: honk_contract.hpp, WIRE
    pub const WIRES: [Region; 8] = [W1, W2, W3, W4, ZPerm, Inverses, ReadCounts, ReadTags];

    /// Return true for points stored as consecutive x and y coordinates.
    /// [`Region::Pairing`] uses limbs instead and returns false.
    pub fn is_point(self) -> bool {
        matches!(
            self,
            Mask | W1
                | W2
                | W3
                | ReadCounts
                | ReadTags
                | W4
                | Inverses
                | ZPerm
                | Libra0
                | Libra1
                | Libra2
                | Folds
                | ShplonkQ
                | Kzg
        )
    }

    /// Returns what word `i` of the region holds.
    fn slot(self, i: usize) -> Slot {
        match self {
            Pairing => [Slot::LowLimb, Slot::HighLimb][i % 2],
            r if r.is_point() => [Slot::PointX, Slot::PointY][i % 2],
            _ => Slot::Scalar,
        }
    }
}

/// What one word of a proof holds.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Slot {
    /// A pairing-point limb that must be below 2^136.
    LowLimb,
    /// A pairing-point limb that must be below 2^120.
    HighLimb,
    /// A field element below `r`.
    Scalar,
    /// The x-coordinate of a G1 point.
    PointX,
    /// The y-coordinate of a G1 point.
    PointY,
}

/// The regions of one proof, in bb's order, with their lengths in words.
#[derive(Clone, Debug)]
pub struct Layout(Vec<(Region, usize)>);

impl Layout {
    /// Returns the layout of a `flavour` proof with `log_n` sumcheck rounds.
    ///
    /// Panics if `log_n` is 0.
    pub fn new(flavour: Flavour, log_n: usize) -> Self {
        assert!(log_n > 0, "log_n is 0");
        let zk = flavour.is_zk();
        let mut v = vec![(Pairing, PAIRING_POINTS_SIZE)];
        v.extend(zk.then_some((Mask, POINT)));
        v.extend([W1, W2, W3, ReadCounts, ReadTags, W4, Inverses, ZPerm].map(|r| (r, POINT)));
        if zk {
            v.extend([(Libra0, POINT), (LibraSum, 1)]);
        }
        let (width, evals) = if zk {
            (ZK_BATCHED_RELATION_PARTIAL_LENGTH, NUMBER_OF_ENTITIES_ZK)
        } else {
            (BATCHED_RELATION_PARTIAL_LENGTH, NUMBER_OF_ENTITIES)
        };
        v.extend([(Univariates, log_n * width), (Evals, evals)]);
        if zk {
            v.extend([(LibraEval, 1), (Libra1, POINT), (Libra2, POINT)]);
        }
        v.extend([(Folds, POINT * (log_n - 1)), (GeminiEvals, log_n)]);
        v.extend(zk.then_some((LibraPolyEvals, LIBRA_EVALUATIONS)));
        v.extend([(ShplonkQ, POINT), (Kzg, POINT)]);
        Self(v)
    }

    /// Returns the regions in order, with their lengths in words.
    pub fn regions(&self) -> impl Iterator<Item = (Region, usize)> + '_ {
        self.0.iter().copied()
    }

    /// Returns the byte offset of word `i` of region `r`.
    ///
    /// Panics if the flavour has no `r` or `r` has `i` words or fewer.
    pub fn offset(&self, r: Region, i: usize) -> usize {
        let mut off = 0;
        for &(s, n) in &self.0 {
            if s == r {
                assert!(i < n, "{r:?} has {n} words, not {}", i + 1);
                return off + WORD * i;
            }
            off += WORD * n;
        }
        panic!("no {r:?} in this flavour")
    }

    /// Returns the length of region `r` in words.
    ///
    /// Panics if the flavour has no `r`.
    pub fn words(&self, r: Region) -> usize {
        let found = self.0.iter().find(|(s, _)| *s == r);
        found
            .unwrap_or_else(|| panic!("no {r:?} in this flavour"))
            .1
    }

    /// Returns what each word of the proof holds, in order.
    pub fn slots(&self) -> Vec<Slot> {
        self.regions()
            .flat_map(|(r, n)| (0..n).map(move |i| r.slot(i)))
            .collect()
    }

    /// Returns the proof length in bytes.
    pub fn bytes(&self) -> usize {
        self.0.iter().map(|(_, n)| WORD * n).sum()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{circuits, Fixture, BN254_FR_MODULUS, NUMBER_OF_PRECOMPUTED_ENTITIES};
    use ruint::{aliases::U256, uint};

    /// Word `i` of region `r` of `proof`.
    fn word(proof: &[u8], layout: &Layout, r: Region, i: usize) -> U256 {
        U256::from_be_slice(&proof[layout.offset(r, i)..][..WORD])
    }

    /// Inverse of the generator of bb's size-256 Libra subgroup.
    // bb v6.1.0: honk_zk_contract.hpp, SUBGROUP_GENERATOR_INVERSE
    const SUBGROUP_GENERATOR_INVERSE: U256 =
        uint!(0x204bd3277422fad364751ad938e2b5e6a54cf8c68712848a692c553d0329f5d6_U256);

    /// Checks the ZK Libra words: the Libra polynomial evaluations and the Libra evaluation
    /// must satisfy bb's small-subgroup consistency check with bb's own intermediates.
    // bb v6.1.0: honk_zk_contract.hpp, checkEvalsConsistency
    #[test]
    fn libra_words_match_fixtures() {
        let r = BN254_FR_MODULUS;
        let sub = |a: U256, b: U256| a.add_mod(r - b, r);
        for name in circuits() {
            let fx = Fixture::load(&name, Flavour::Zk);
            let bb = &fx.bb_values;
            let layout = Layout::new(Flavour::Zk, bb.log_n());
            let w = |reg, i| word(&fx.proof, &layout, reg, i);
            let v = |path: &str| U256::from_be_bytes(bb.word(path));
            let [e0, e1, e2, e3]: [U256; LIBRA_EVALUATIONS] =
                core::array::from_fn(|i| w(LibraPolyEvals, i));
            let gemini_r = v("challenges.geminiR");
            let challenge_poly = v("shplemini.consistency.challengePolyEval");
            let first = v("shplemini.consistency.lagrangeFirst").mul_mod(e2, r);
            let middle = sub(gemini_r, SUBGROUP_GENERATOR_INVERSE)
                .mul_mod(sub(sub(e1, e2), e0.mul_mod(challenge_poly, r)), r);
            let last = v("shplemini.consistency.lagrangeLast").mul_mod(sub(e2, w(LibraEval, 0)), r);
            let vanishing = v("shplemini.consistency.vanishingPolyEval").mul_mod(e3, r);
            let diff = sub(first.add_mod(middle, r).add_mod(last, r), vanishing);
            assert_eq!(diff, U256::ZERO, "{name}");
        }
    }

    /// Checks the sumcheck univariates and, on ZK, the Libra sum: each round's
    /// `u(0) + u(1)` must equal bb's round target, and on ZK the first target is
    /// `libraChallenge * libraSum`.
    // bb v6.1.0: honk_contract.hpp, verifySumcheck; honk_zk_contract.hpp, verifySumcheck
    #[test]
    fn sumcheck_words_match_fixtures() {
        let r = BN254_FR_MODULUS;
        for name in circuits() {
            for f in Flavour::all() {
                let fx = Fixture::load(&name, f);
                let bb = &fx.bb_values;
                let layout = Layout::new(f, bb.log_n());
                let w = |reg, i| word(&fx.proof, &layout, reg, i);
                let targets: Vec<U256> = bb
                    .words("sumcheck.roundTargets")
                    .iter()
                    .map(|t| U256::from_be_bytes(*t))
                    .collect();
                let width = layout.words(Univariates) / bb.log_n();
                for (round, &target) in targets.iter().take(bb.log_n()).enumerate() {
                    let at = round * width;
                    let sum = w(Univariates, at).add_mod(w(Univariates, at + 1), r);
                    assert_eq!(sum, target, "{name} {f:?} round {round}");
                }
                if f.is_zk() {
                    let challenge = U256::from_be_bytes(bb.word("challenges.libraChallenge"));
                    let target = challenge.mul_mod(w(LibraSum, 0), r);
                    assert_eq!(target, targets[0], "{name} {f:?}");
                }
            }
        }
    }

    #[test]
    fn layout_matches_fixtures() {
        for name in circuits() {
            for f in Flavour::all() {
                let fx = Fixture::load(&name, f);
                let n = fx.bb_values.log_n();
                let layout = Layout::new(f, n);
                assert_eq!(layout.bytes(), fx.proof.len(), "{name} {f:?}");
                // bb v6.1.0: honk_contract.hpp, verifyShplemini;
                // honk_zk_contract.hpp, verifyShplemini
                // The `commitments` list in order: (region, point) from the proof, or None.
                let mut order = vec![Some((ShplonkQ, 0))];
                if f.is_zk() {
                    order.push(Some((Mask, 0)));
                }
                // The VK's commitments.
                order.extend([None; NUMBER_OF_PRECOMPUTED_ENTITIES]);
                order.extend(Region::WIRES.map(|r| Some((r, 0))));
                order.extend((0..n - 1).map(|j| Some((Folds, j))));
                if f.is_zk() {
                    order.extend([Libra0, Libra1, Libra2].map(|r| Some((r, 0))));
                }
                // The generator (1, 2), then the KZG quotient.
                order.extend([None, Some((Kzg, 0))]);
                let cs = fx.bb_values.points("shplemini.commitments");
                assert_eq!(order.len(), cs.len(), "{name} {f:?}");
                for (c, slot) in order.into_iter().enumerate() {
                    if let Some((r, i)) = slot {
                        assert!(r.is_point(), "{r:?}");
                        let at = layout.offset(r, POINT * i);
                        let point = &fx.proof[at..at + POINT * WORD];
                        assert_eq!(point, cs[c], "{name} {f:?} {r:?}[{i}]");
                    }
                }
            }
        }
    }
}
