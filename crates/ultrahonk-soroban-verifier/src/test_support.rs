//! Lets unit tests use `ultrahonk-test-utils`.
//!
//! The dev-dependency builds a second copy of this crate, so its `Flavour`
//! is a different type from `crate::Flavour`.

impl From<ultrahonk_test_utils::Flavour> for crate::Flavour {
    fn from(flavour: ultrahonk_test_utils::Flavour) -> Self {
        if flavour.is_zk() {
            Self::Zk
        } else {
            Self::NonZk
        }
    }
}
