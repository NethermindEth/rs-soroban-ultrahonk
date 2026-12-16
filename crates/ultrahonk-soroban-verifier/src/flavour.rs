//! The two proof flavours of bb's Keccak verifier and the sizes that depend
//! on them.

use crate::types::{
    BATCHED_RELATION_PARTIAL_LENGTH, FIELD_ELEMENT_SIZE, LIBRA_COMMITMENTS, LIBRA_EVALUATIONS,
    NUMBER_OF_ENTITIES, NUMBER_OF_ENTITIES_ZK, NUMBER_OF_WITNESS_ENTITIES, NUMBER_UNSHIFTED,
    NUMBER_UNSHIFTED_ZK, PAIRING_POINTS_SIZE, ZK_BATCHED_RELATION_PARTIAL_LENGTH,
};

/// Which kind of proof a verifier accepts.
///
/// A verification key does not say which flavour its proofs have, because
/// both use the same key. The caller states it when building the verifier.
///
/// BB: `--verifier_target evm-no-zk` produces [`Flavour::NonZk`] proofs
/// (`UltraKeccakFlavor`) and `--verifier_target evm` produces
/// [`Flavour::Zk`] proofs (`UltraKeccakZKFlavor`).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Flavour {
    /// Proofs that do not hide the witness.
    NonZk,
    /// Proofs that hide the witness.
    Zk,
}

impl Flavour {
    /// Both flavours.
    pub const fn all() -> [Flavour; 2] {
        [Flavour::NonZk, Flavour::Zk]
    }

    /// Whether proofs of this flavour hide the witness.
    pub const fn is_zk(self) -> bool {
        matches!(self, Flavour::Zk)
    }

    /// Coefficients in one sumcheck round univariate.
    pub(crate) const fn batched_relation_partial_length(self) -> usize {
        match self {
            Flavour::NonZk => BATCHED_RELATION_PARTIAL_LENGTH,
            Flavour::Zk => ZK_BATCHED_RELATION_PARTIAL_LENGTH,
        }
    }

    /// Sumcheck evaluations in the proof.
    pub(crate) const fn number_of_entities(self) -> usize {
        match self {
            Flavour::NonZk => NUMBER_OF_ENTITIES,
            Flavour::Zk => NUMBER_OF_ENTITIES_ZK,
        }
    }

    /// Unshifted commitments in the batch opening.
    #[expect(dead_code)] // called by the ZK opening claim, which is not ported yet
    pub(crate) const fn number_unshifted(self) -> usize {
        match self {
            Flavour::NonZk => NUMBER_UNSHIFTED,
            Flavour::Zk => NUMBER_UNSHIFTED_ZK,
        }
    }

    /// Length of a proof in 32-byte words, for a circuit with `log_n` sumcheck
    /// rounds. A G1 point takes two words.
    ///
    /// BB: `calculateProofSize` in `honk_contract.hpp` and
    /// `honk_zk_contract.hpp`.
    pub(crate) const fn proof_fields(self, log_n: usize) -> usize {
        let fold_comms = log_n.saturating_sub(1);
        let common = PAIRING_POINTS_SIZE
            + NUMBER_OF_WITNESS_ENTITIES * 2
            + log_n * self.batched_relation_partial_length()
            + self.number_of_entities()
            + fold_comms * 2
            + log_n
            // shplonk_q and kzg_quotient
            + 2 * 2;
        match self {
            Flavour::NonZk => common,
            // The Gemini masking commitment, the Libra commitments and
            // evaluations, the Libra sum and the claimed Libra evaluation.
            Flavour::Zk => common + 2 + LIBRA_COMMITMENTS * 2 + LIBRA_EVALUATIONS + 2,
        }
    }

    /// Length of a proof in bytes, for a circuit with `log_n` sumcheck rounds.
    pub(crate) const fn proof_bytes(self, log_n: usize) -> usize {
        self.proof_fields(log_n) * FIELD_ELEMENT_SIZE
    }

    /// Number of points in the multi-scalar multiplication of the opening
    /// check.
    ///
    /// BB: the length of `scalars` in `verifyShplemini` (`honk_contract.hpp`)
    /// and `$MSMSize` (`honk_zk_contract.hpp`).
    pub(crate) const fn msm_size(self, log_n: usize) -> usize {
        match self {
            Flavour::NonZk => NUMBER_UNSHIFTED + log_n + 2,
            Flavour::Zk => NUMBER_UNSHIFTED_ZK + log_n + LIBRA_COMMITMENTS + 2,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// bb 6.1 proofs of `simple_circuit`, whose `log_circuit_size` is 5, are
    /// 3,904 bytes without ZK and 4,544 bytes with it.
    #[test]
    fn proof_sizes_match_bb() {
        assert_eq!(Flavour::NonZk.proof_fields(5), 122);
        assert_eq!(Flavour::Zk.proof_fields(5), 142);
        assert_eq!(Flavour::NonZk.proof_bytes(5), 3904);
        assert_eq!(Flavour::Zk.proof_bytes(5), 4544);
    }

    #[test]
    fn msm_sizes_match_bb() {
        assert_eq!(Flavour::NonZk.msm_size(5), 43);
        assert_eq!(Flavour::Zk.msm_size(5), 47);
    }
}

/// Conversions to and from the test-utils `Flavour`, which is a separate type
/// because the dev-dependency builds its own copy of this crate.
#[cfg(test)]
mod fixture_flavour {
    use super::Flavour;
    use ultrahonk_test_utils::Flavour as FixtureFlavour;

    impl From<FixtureFlavour> for Flavour {
        fn from(flavour: FixtureFlavour) -> Self {
            match flavour {
                FixtureFlavour::NonZk => Self::NonZk,
                FixtureFlavour::Zk => Self::Zk,
            }
        }
    }

    impl From<Flavour> for FixtureFlavour {
        fn from(flavour: Flavour) -> Self {
            match flavour {
                Flavour::NonZk => Self::NonZk,
                Flavour::Zk => Self::Zk,
            }
        }
    }

    #[test]
    fn fixture_flavours_convert() {
        for (fixture_flavour, flavour) in [
            (FixtureFlavour::NonZk, Flavour::NonZk),
            (FixtureFlavour::Zk, Flavour::Zk),
        ] {
            assert_eq!(Flavour::from(fixture_flavour), flavour);
            assert_eq!(FixtureFlavour::from(flavour), fixture_flavour);
        }
    }
}
