//! The two proof flavours of bb's Keccak verifier and the sizes that depend
//! on them.

use crate::types::FIELD_ELEMENT_SIZE;
#[cfg(test)]
use crate::types::{BATCHED_RELATION_PARTIAL_LENGTH, ZK_BATCHED_RELATION_PARTIAL_LENGTH};
use soroban_sdk::contracttype;

/// Which kind of proof a verifier accepts.
///
/// A verification key does not say which flavour its proofs have, because
/// both use the same key. The caller states it when building the verifier.
///
/// BB: `--verifier_target evm-no-zk` produces [`Flavour::NonZk`] proofs
/// (`UltraKeccakFlavor`) and `--verifier_target evm` produces
/// [`Flavour::Zk`] proofs (`UltraKeccakZKFlavor`).
///
/// A contract passes and stores it as a `u32`: 0 for non-ZK, 1 for ZK.
#[contracttype]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
#[repr(u32)]
pub enum Flavour {
    /// Proofs that do not hide the witness.
    NonZk = 0,
    /// Proofs that hide the witness.
    Zk = 1,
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
    #[cfg(test)]
    pub(crate) const fn batched_relation_partial_length(self) -> usize {
        match self {
            Flavour::NonZk => BATCHED_RELATION_PARTIAL_LENGTH,
            Flavour::Zk => ZK_BATCHED_RELATION_PARTIAL_LENGTH,
        }
    }

    /// Length of a proof in 32-byte words, for a circuit with `log_n` sumcheck
    /// rounds. A G1 point takes two words.
    ///
    /// BB: `calculateProofSize` in `honk_contract.hpp` and
    /// `honk_zk_contract.hpp`.
    pub(crate) const fn proof_fields(self, log_n: usize) -> usize {
        ultrahonk_core::proof::proof_fields(self.is_zk(), log_n)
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
    #[cfg(test)]
    pub(crate) const fn msm_size(self, log_n: usize) -> usize {
        ultrahonk_core::types::msm_size(self.is_zk(), log_n)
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
