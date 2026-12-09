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
    NonZk,
    Zk,
}

impl Flavour {
    pub const fn is_zk(self) -> bool {
        matches!(self, Flavour::Zk)
    }

    /// Coefficients in one sumcheck round univariate.
    pub const fn batched_relation_partial_length(self) -> usize {
        match self {
            Flavour::NonZk => BATCHED_RELATION_PARTIAL_LENGTH,
            Flavour::Zk => ZK_BATCHED_RELATION_PARTIAL_LENGTH,
        }
    }

    /// Sumcheck evaluations in the proof.
    pub const fn number_of_entities(self) -> usize {
        match self {
            Flavour::NonZk => NUMBER_OF_ENTITIES,
            Flavour::Zk => NUMBER_OF_ENTITIES_ZK,
        }
    }

    /// Unshifted commitments in the batch opening.
    pub const fn number_unshifted(self) -> usize {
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
    pub const fn proof_fields(self, log_n: usize) -> usize {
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
    pub const fn proof_bytes(self, log_n: usize) -> usize {
        self.proof_fields(log_n) * FIELD_ELEMENT_SIZE
    }

    /// Number of points in the multi-scalar multiplication of the opening
    /// check.
    ///
    /// BB: the length of `scalars` in `verifyShplemini` (`honk_contract.hpp`)
    /// and `$MSMSize` (`honk_zk_contract.hpp`).
    pub const fn msm_size(self, log_n: usize) -> usize {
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
    fn proof_bytes_match_every_fixture() {
        use ultrahonk_test_utils::{circuits, Fixture, Flavour as FixtureFlavour};

        for circuit in circuits() {
            for flavour in [FixtureFlavour::NonZk, FixtureFlavour::Zk] {
                let fixture = Fixture::load(&circuit, flavour);
                assert_eq!(
                    Flavour::from(flavour).proof_bytes(fixture.reference.log_n()),
                    fixture.proof.len(),
                    "{circuit} {flavour:?}"
                );
            }
        }
    }

    #[test]
    fn msm_sizes_match_bb() {
        assert_eq!(Flavour::NonZk.msm_size(5), 43);
        assert_eq!(Flavour::Zk.msm_size(5), 47);
    }
}
