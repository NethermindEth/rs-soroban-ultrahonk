//! Lets unit tests use `ultrahonk-test-utils`.
//!
//! The dev-dependency builds a second copy of this crate, so its `Flavour`
//! is a different type from `crate::Flavour`.

use ultrahonk_test_utils::Flavour as FixtureFlavour;

impl From<FixtureFlavour> for crate::Flavour {
    fn from(flavour: FixtureFlavour) -> Self {
        match flavour {
            FixtureFlavour::NonZk => Self::NonZk,
            FixtureFlavour::Zk => Self::Zk,
        }
    }
}

mod tests {
    use super::FixtureFlavour;
    use crate::Flavour;
    use ultrahonk_test_utils::Fixture;

    #[test]
    fn fixture_flavours_convert() {
        for (fixture_flavour, flavour) in [
            (FixtureFlavour::NonZk, Flavour::NonZk),
            (FixtureFlavour::Zk, Flavour::Zk),
        ] {
            let fixture = Fixture::load("simple_circuit", fixture_flavour);
            assert_eq!(Flavour::from(fixture_flavour), flavour);
            assert_eq!(
                flavour.proof_bytes(fixture.reference.log_n()),
                fixture.proof.len()
            );
        }
    }
}
