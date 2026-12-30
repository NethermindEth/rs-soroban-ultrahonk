//! The checks on a circuit's public inputs and the public-input delta.
//!
//! The caller passes the public inputs as 32-byte big-endian words, in
//! circuit order. The eight limbs of the pairing-point object are public
//! inputs as well, but they come with the proof and are not part of what the
//! caller passes.
//!
//! Only the tests of this stage use this module: the verifier calls
//! [`ultrahonk_core::verify::verify`], which runs every stage.

use crate::field::Fr;
use crate::host::SorobanHost;
use crate::types::{VerificationKey, PAIRING_POINTS_SIZE};
use crate::verifier::VerifyError;
use soroban_sdk::{Bytes, Env};
use ultrahonk_core::public_inputs as core_public_inputs;

/// Checks the public inputs against the key before anything is computed from
/// them.
///
/// bb takes the inputs as a `bytes32[]`, compares their count with the key's
/// in `verify`, and checks each against the scalar-field modulus while it
/// hashes them. Here both checks are made first, so that the transcript and
/// the delta read inputs that are known to be canonical.
///
/// # Errors
///
/// - [`VerifyError::PublicInputsLength`] when the bytes are not a whole
///   number of 32-byte words, or when their count is not the key's count
///   less the eight limbs of the pairing-point object.
/// - [`VerifyError::NonCanonicalField`] when an input is at or above the
///   scalar-field modulus.
// bb v6.1.0: honk_contract.hpp, verify, generateEtaChallenge; honk_zk_contract.hpp, verify, generateEtaChallenge
pub(crate) fn check_public_inputs(
    public_inputs: &Bytes,
    vk: &VerificationKey,
) -> Result<(), VerifyError> {
    Ok(core_public_inputs::check_public_inputs(
        &SorobanHost(public_inputs.env(), public_inputs),
        vk.num_public_inputs,
    )?)
}

/// The public-input delta of [`PublicInputDelta`], over the circuit's inputs
/// first and the eight limbs of the pairing-point object after them, with the
/// host's inverse of the denominator as the hint. `offset` is the row of the
/// first public input, which the key stores and the key loader requires to
/// be 5.
///
/// The inputs must have passed [`check_public_inputs`]. An input at or above
/// the scalar-field modulus would be reduced here, while the transcript
/// hashes it as written.
///
/// # Errors
///
/// [`VerifyError::InvertOfZero`] when the denominator is zero, or when the host's inverse of
/// it fails the check in the core.
// bb v6.1.0: honk_contract.hpp, computePublicInputDelta; honk_zk_contract.hpp, computePublicInputDelta
pub(crate) fn compute_public_input_delta(
    env: &Env,
    public_inputs: &Bytes,
    pairing_point_object: &[Fr; PAIRING_POINTS_SIZE],
    beta: &Fr,
    gamma: &Fr,
    offset: u64,
) -> Result<Fr, VerifyError> {
    core_public_inputs::compute_public_input_delta(
        &mut SorobanHost(env, public_inputs),
        pairing_point_object,
        beta,
        gamma,
        offset,
    )
    .ok_or(VerifyError::InvertOfZero)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::host_inverse;
    use crate::test_support::HarnessExt;
    use crate::Flavour;
    use ruint::aliases::U256;
    use ultrahonk_core::public_inputs::PublicInputDelta;
    use ultrahonk_test_utils::{circuits, with_word, Harness, BN254_FR_MODULUS, WORD};

    /// No fixture has more public inputs than one read holds (32), so the reads after the first
    /// are checked here, against the inputs absorbed one by one.
    #[test]
    fn every_input_enters_the_delta_once_and_in_order() {
        let env = Env::default();
        let (beta, gamma) = (Fr::from_u64(3), Fr::from_u64(1 << 20));
        let limbs = Fr::zero_array::<PAIRING_POINTS_SIZE>();
        for words in [0, 1, 31, 32, 33, 64, 70] {
            let inputs: Vec<Fr> = (0..words).map(|i| Fr::from_u64(1000 + i * i)).collect();
            let mut bytes = Bytes::new(&env);
            let mut expected = PublicInputDelta::new(&beta, &gamma, 5);
            for input in &inputs {
                bytes.extend_from_slice(&input.to_bytes());
                expected.absorb(input);
            }
            for limb in &limbs {
                expected.absorb(limb);
            }
            let inverse = host_inverse(&env, expected.denominator());
            assert_eq!(
                compute_public_input_delta(&env, &bytes, &limbs, &beta, &gamma, 5),
                Ok(expected.finish(&inverse).unwrap()),
                "{words} inputs"
            );
        }
    }

    /// An input that is not canonical is found in every read.
    #[test]
    fn a_non_canonical_input_is_rejected_after_the_first_read() {
        let env = Env::default();
        let mut vk = Harness::default(Flavour::NonZk.into()).vk();
        vk.num_public_inputs = 78;
        let inputs = [0u8; 70 * WORD];
        for i in [0, 31, 32, 63, 64, 69] {
            let bad = with_word(&inputs, i, BN254_FR_MODULUS);
            assert_eq!(
                check_public_inputs(&Bytes::from_slice(&env, &bad), &vk),
                Err(VerifyError::NonCanonicalField),
                "input {i}"
            );
        }
        assert_eq!(
            check_public_inputs(&Bytes::from_slice(&env, &inputs), &vk),
            Ok(())
        );
    }

    /// The delta needs only β and γ from the transcript. With bb's values for
    /// both it is checked on its own, so a wrong delta is told apart from a
    /// wrong challenge.
    #[test]
    fn the_delta_equals_bbs_given_bbs_beta_and_gamma() {
        let names = circuits();
        for (name, flavour) in names.iter().flat_map(|n| Flavour::all().map(|f| (n, f))) {
            let harness = Harness::of(name, flavour.into());
            let beta = Fr::from_array(&harness.fixture.bb_values.word("challenges.beta"));
            let gamma = Fr::from_array(&harness.fixture.bb_values.word("challenges.gamma"));
            let delta = harness
                .delta(&harness.fixture.public_inputs, &beta, &gamma)
                .unwrap();
            assert_eq!(
                hex::encode(delta.to_bytes()),
                hex::encode(harness.fixture.bb_values.word("publicInputsDelta")),
                "{name} {flavour:?}"
            );
        }
    }

    #[test]
    fn check_public_inputs_accepts_what_the_key_expects() {
        for name in circuits() {
            let harness = Harness::of(&name, Flavour::NonZk.into());
            assert_eq!(
                check_public_inputs(
                    &harness.bytes(&harness.fixture.public_inputs),
                    &harness.vk()
                ),
                Ok(()),
                "{name}"
            );
        }
    }

    /// `r - 1` is the largest canonical value and is accepted in every slot.
    #[test]
    fn the_largest_canonical_public_input_is_accepted() {
        let harness = Harness::of("many_pubs", Flavour::NonZk.into());
        for i in 0..harness.fixture.public_inputs.len() / WORD {
            let largest = with_word(
                &harness.fixture.public_inputs,
                i,
                BN254_FR_MODULUS - U256::ONE,
            );
            assert_eq!(
                check_public_inputs(&harness.bytes(&largest), &harness.vk()),
                Ok(()),
                "input {i}"
            );
        }
    }

    /// A circuit can have no public inputs of its own. Its key then counts only
    /// the eight limbs of the pairing-point object, and the caller passes
    /// nothing. No fixture is such a circuit, so the key here is made from one
    /// that is not.
    #[test]
    fn a_circuit_without_public_inputs_takes_an_empty_buffer() {
        let harness = Harness::default(Flavour::NonZk.into());
        let mut vk = harness.vk();
        vk.num_public_inputs = PAIRING_POINTS_SIZE as u64;

        assert_eq!(check_public_inputs(&harness.bytes(&[]), &vk), Ok(()));
        assert_eq!(
            check_public_inputs(&harness.bytes(&[0u8; WORD]), &vk),
            Err(VerifyError::PublicInputsLength)
        );
        // The delta is then a quotient over the eight limbs alone.
        let t = harness.transcript();
        assert!(harness
            .delta(&[], &t.rel_params.beta, &t.rel_params.gamma)
            .is_ok());
    }

    /// Audit 969a141: a zero denominator is an error. With β = 1 and γ = 6 the
    /// first denominator factor is `γ - β·(offset + 1) + input`, which is zero
    /// for an input of zero at offset 5.
    #[test]
    fn a_zero_denominator_is_rejected() {
        let harness = Harness::default(Flavour::NonZk.into());
        assert_eq!(harness.vk().pub_inputs_offset, 5);
        let beta = Fr::ONE;
        let gamma = Fr::from_u64(6);
        let zero_input = [0u8; WORD];

        assert_eq!(
            harness.delta(&zero_input, &beta, &gamma),
            Err(VerifyError::InvertOfZero)
        );
        // The factors after the first are `γ - 6 - k` for the eight limbs, which
        // are zero in this proof, so γ from 6 to 14 gives a zero and 5 does not.
        assert!(harness.delta(&zero_input, &beta, &Fr::from_u64(5)).is_ok());
        assert_eq!(
            harness.delta(&zero_input, &beta, &Fr::from_u64(14)),
            Err(VerifyError::InvertOfZero)
        );
        assert!(harness.delta(&zero_input, &beta, &Fr::from_u64(15)).is_ok());
    }

    #[test]
    fn public_input_counts_below_eight_are_rejected() {
        let harness = Harness::default(Flavour::NonZk.into());
        let mut vk = harness.vk();
        for count in [0, 7] {
            vk.num_public_inputs = count;
            assert_eq!(
                check_public_inputs(&harness.bytes(&[]), &vk),
                Err(VerifyError::PublicInputsLength)
            );
        }
    }
}
