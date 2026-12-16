//! The verifier's entry point and its error types.

use crate::field::Fr;
use crate::flavour::Flavour;
use crate::pairing::fold_and_check_pairing;
use crate::proof::load_proof;
use crate::public_inputs::{check_public_inputs, compute_public_input_delta};
use crate::shplemini::verify_shplemini;
use crate::sumcheck::verify_sumcheck;
use crate::transcript::generate_transcript;
use crate::types::VerificationKey;
use crate::vk;
use soroban_sdk::{Bytes, Env};

/// Why a verification key could not be loaded from bytes.
///
/// The key is public data, so the variants only need to tell the deployer
/// what kind of mistake was made.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum VkLoadError {
    /// The byte length is not that of a bb 6.1 key (1,888 bytes).
    InvalidLength,
    /// The header holds out-of-range or inconsistent values.
    InvalidParameters,
    /// A G1 commitment has a coordinate at or above the base-field modulus, or
    /// is not on the BN254 curve.
    InvalidPoint,
}

/// Why a proof was rejected.
///
/// The variants up to [`Self::PointAtInfinity`] report malformed input and
/// the ones after it report a failed check. Each of bb's Solidity errors that
/// can be reached from a proof has a counterpart here, named in its comment.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum VerifyError {
    /// The proof's byte length is not the one its flavour and the key's
    /// `log_circuit_size` give.
    // bb v6.1.0: honk_contract.hpp, Errors.ProofLengthWrongWithLogN
    ProofLength,
    /// The public inputs are not a whole number of 32-byte words, or their
    /// count differs from the key's.
    // bb v6.1.0: honk_contract.hpp, Errors.PublicInputsLengthWrong
    PublicInputsLength,
    /// A field element in the proof or the public inputs is at or above the
    /// scalar-field modulus.
    // bb v6.1.0: honk_contract.hpp, Errors.ValueGeFieldOrder
    NonCanonicalField,
    /// A limb of the pairing-point object is wider than 136 bits (low limb)
    /// or 120 bits (high limb).
    // bb v6.1.0: honk_contract.hpp, Errors.ValueGeLimbMax
    LimbOutOfRange,
    /// A G1 point in the proof has a coordinate at or above the base-field
    /// modulus, or is not on the curve.
    // bb v6.1.0: honk_contract.hpp, Errors.ValueGeGroupOrder
    InvalidPoint,
    /// The point at infinity appears where bb rejects it.
    // bb v6.1.0: honk_contract.hpp, Errors.PointAtInfinity
    PointAtInfinity,
    /// A value that has to be inverted is zero. This is the denominator of
    /// the public-input delta.
    // bb v6.1.0: honk_contract.hpp, Errors.InvertOfZero
    InvertOfZero,
    /// A sumcheck round or the final relation check failed.
    // bb v6.1.0: honk_contract.hpp, Errors.SumcheckFailed
    SumcheckFailed,
    /// ZK only: the Gemini challenge lies in the Libra subgroup.
    // bb v6.1.0: honk_zk_contract.hpp, Errors.GeminiChallengeInSubgroup
    GeminiChallengeInSubgroup,
    /// ZK only: the Libra evaluations are inconsistent.
    // bb v6.1.0: honk_zk_contract.hpp, Errors.ConsistencyCheckFailed
    ConsistencyCheckFailed,
    /// The batch opening or the final pairing check failed.
    // bb v6.1.0: honk_contract.hpp, Errors.ShpleminiFailed
    ShpleminiFailed,
}

/// Conversion from the test-utils `VerifyError`, which is a separate type
/// because the dev-dependency builds its own copy of this crate.
#[cfg(test)]
impl From<ultrahonk_test_utils::VerifyError> for VerifyError {
    fn from(error: ultrahonk_test_utils::VerifyError) -> Self {
        use ultrahonk_test_utils::VerifyError as FixtureVerifyError;
        match error {
            FixtureVerifyError::ProofLength => Self::ProofLength,
            FixtureVerifyError::PublicInputsLength => Self::PublicInputsLength,
            FixtureVerifyError::NonCanonicalField => Self::NonCanonicalField,
            FixtureVerifyError::LimbOutOfRange => Self::LimbOutOfRange,
            FixtureVerifyError::InvalidPoint => Self::InvalidPoint,
            FixtureVerifyError::PointAtInfinity => Self::PointAtInfinity,
            FixtureVerifyError::InvertOfZero => Self::InvertOfZero,
            FixtureVerifyError::SumcheckFailed => Self::SumcheckFailed,
            FixtureVerifyError::GeminiChallengeInSubgroup => Self::GeminiChallengeInSubgroup,
            FixtureVerifyError::ConsistencyCheckFailed => Self::ConsistencyCheckFailed,
            FixtureVerifyError::ShpleminiFailed => Self::ShpleminiFailed,
        }
    }
}

/// A verifier bound to a Soroban environment, a proof flavour and a validated
/// verification key.
///
/// Construct with [`Self::new`], then use [`Self::verify`] for proofs of the
/// circuit the key represents. Key validation checks its encoding and
/// structural consistency; the application must establish that it is the
/// intended circuit's key.
pub struct UltraHonkVerifier {
    env: Env,
    flavour: Flavour,
    vk: VerificationKey,
    vk_hash: Fr,
}

impl UltraHonkVerifier {
    /// Parse and validate a binary verification key written by bb 6.1's
    /// `write_vk`, and bind it to the flavour of the proofs it will check.
    ///
    /// The key does not record the flavour, since ZK and non-ZK proofs of a
    /// circuit share one key. Pass the flavour the proofs were generated
    /// with; a proof of the other flavour has a different length and is
    /// rejected.
    ///
    /// The integrator must fix the key, hardcoded or stored at deploy, and never
    /// take it from a caller: a proof only shows that the circuit behind this key
    /// accepts the public inputs.
    ///
    /// # Errors
    ///
    /// Returns [`VkLoadError::InvalidLength`] unless the key is 1,888 bytes,
    /// [`VkLoadError::InvalidParameters`] if a header word exceeds 64 bits,
    /// `log_circuit_size` is outside 1..=25, the public-input count is below 8,
    /// or the offset is not 5, and [`VkLoadError::InvalidPoint`] if a
    /// commitment has a coordinate at or above p or is off the curve.
    pub fn new(env: &Env, flavour: Flavour, vk_bytes: &Bytes) -> Result<Self, VkLoadError> {
        Ok(Self {
            env: env.clone(),
            flavour,
            vk: vk::load_vk_from_bytes(env, vk_bytes)?,
            // bb v6.1.0: flavor.hpp, NativeVerificationKey_::hash
            vk_hash: crate::hash::hash_to_fr(vk_bytes),
        })
    }

    /// The flavour of the proofs this verifier accepts.
    pub fn flavour(&self) -> Flavour {
        self.flavour
    }

    /// The parsed verification key.
    pub fn vk(&self) -> &VerificationKey {
        &self.vk
    }

    /// Returns the key's hash: keccak-256 of its bytes, reduced mod r.
    // bb v6.1.0: honk_contract.hpp, $VK_HASH
    pub fn vk_hash(&self) -> &Fr {
        &self.vk_hash
    }

    /// Verify a proof against the loaded key.
    ///
    /// `proof_bytes` is the proof as bb writes it, of
    /// [`Flavour::proof_bytes`] bytes. `public_inputs_bytes` holds the
    /// circuit's public inputs in circuit order, each a canonical big-endian
    /// 32-byte field element, without the proof's pairing-point object.
    ///
    /// # Errors
    ///
    /// Returns the error of the first check that fails, in bb's order: the
    /// errors of [`load_proof`] and `check_public_inputs`,
    /// [`VerifyError::InvertOfZero`] for the public-input delta,
    /// [`VerifyError::SumcheckFailed`], then for a ZK proof
    /// [`VerifyError::GeminiChallengeInSubgroup`] or
    /// [`VerifyError::ConsistencyCheckFailed`], and
    /// [`VerifyError::ShpleminiFailed`].
    // bb v6.1.0: honk_contract.hpp, verify; honk_zk_contract.hpp, verify
    pub fn verify(
        &self,
        proof_bytes: &Bytes,
        public_inputs_bytes: &Bytes,
    ) -> Result<(), VerifyError> {
        let env = &self.env;
        let log_n =
            usize::try_from(self.vk.log_circuit_size).map_err(|_| VerifyError::ProofLength)?;
        let proof = load_proof(env, self.flavour, log_n, proof_bytes)?;
        check_public_inputs(public_inputs_bytes, &self.vk)?;

        let mut transcript =
            generate_transcript(env, &proof, public_inputs_bytes, &self.vk_hash, log_n);
        transcript.rel_params.public_inputs_delta = compute_public_input_delta(
            env,
            public_inputs_bytes,
            &proof.pairing_point_object,
            &transcript.rel_params.beta,
            &transcript.rel_params.gamma,
            self.vk.pub_inputs_offset,
        )?;

        verify_sumcheck(env, &proof, &transcript, &self.vk)?;
        let (p0, p1) = verify_shplemini(env, &proof, &self.vk, &transcript)?;
        fold_and_check_pairing(env, &proof.pairing_point_object, &p0, &p1)
    }
}

#[cfg(test)]
mod tests {
    //! `verify` on proofs with one element changed: each is rejected with the
    //! error of the check that catches the change. Each changed proof is first
    //! read back with [`load_proof`], so the reader cannot be what rejects it.
    //!
    //! The positions of the elements are written from bb's `loadProof`
    //! (v6.1.0, `honk_contract.hpp` and `honk_zk_contract.hpp`), not taken
    //! from the parser.

    use super::*;
    use crate::test_support::HarnessExt;
    use crate::types::{G1Point, Proof};
    use ultrahonk_test_utils::{Harness, WORD};

    const FLAVOURS: [Flavour; 2] = [Flavour::NonZk, Flavour::Zk];

    /// The proof elements the tests change.
    #[derive(Clone, Copy, Debug)]
    enum Element {
        GeminiMasking,
        W1,
        FirstUnivariate,
        LastEvaluation,
        LastFold,
        FirstLibraPolyEval,
        KzgQuotient,
    }

    /// The index of an element's first word. A point is two words, `x` then `y`.
    fn word(flavour: Flavour, log_n: usize, element: Element) -> usize {
        use Element::*;
        let l = log_n;
        match (flavour, element) {
            (Flavour::NonZk, W1) => 8,
            (Flavour::NonZk, FirstUnivariate) => 24,
            (Flavour::NonZk, LastEvaluation) => 64 + 8 * l,
            (Flavour::NonZk, LastFold) => 61 + 10 * l,
            (Flavour::NonZk, KzgQuotient) => 65 + 11 * l,
            (Flavour::NonZk, GeminiMasking | FirstLibraPolyEval) => {
                panic!("a non-ZK proof has no {element:?}")
            }
            (Flavour::Zk, GeminiMasking) => 8,
            (Flavour::Zk, W1) => 10,
            (Flavour::Zk, FirstUnivariate) => 29,
            (Flavour::Zk, LastEvaluation) => 70 + 9 * l,
            (Flavour::Zk, LastFold) => 72 + 11 * l,
            (Flavour::Zk, FirstLibraPolyEval) => 74 + 12 * l,
            (Flavour::Zk, KzgQuotient) => 80 + 12 * l,
        }
    }

    fn negated(_: &Env, point: G1Point) -> G1Point {
        G1Point(-point.0)
    }

    fn plus_generator(env: &Env, point: G1Point) -> G1Point {
        G1Point(point.0 + G1Point::generator(env).0)
    }

    fn at_infinity(env: &Env, _: G1Point) -> G1Point {
        G1Point::infinity(env)
    }

    fn with_bytes(proof: &[u8], word: usize, bytes: &[u8]) -> Vec<u8> {
        let mut out = proof.to_vec();
        out[word * WORD..][..bytes.len()].copy_from_slice(bytes);
        out
    }

    /// A circuit's proof of one flavour, with a verifier built from its key.
    struct Case {
        harness: Harness,
        flavour: Flavour,
        log_n: usize,
    }

    impl Case {
        fn of(name: &str, flavour: Flavour) -> Self {
            let harness = Harness::of(name, flavour.into());
            let log_n = harness.log_n();
            Self {
                harness,
                flavour,
                log_n,
            }
        }

        fn env(&self) -> &Env {
            &self.harness.env
        }

        fn proof(&self) -> &[u8] {
            &self.harness.fixture.proof
        }

        /// `verify`'s result for `proof` with the circuit's public inputs.
        fn verify(&self, proof: &[u8]) -> Result<(), VerifyError> {
            self.harness
                .verify(proof, &self.harness.fixture.public_inputs)
                .map_err(VerifyError::from)
        }

        /// `proof` as the reader returns it, which must accept it.
        fn load(&self, proof: &[u8]) -> Proof {
            self.harness.load(proof).unwrap_or_else(|e| {
                panic!("{:?}: the reader rejects the proof: {e:?}", self.flavour)
            })
        }

        /// The proof with the scalar at `element` increased by one, and the
        /// new scalar.
        fn plus_one(&self, element: Element) -> (Vec<u8>, Fr) {
            let at = word(self.flavour, self.log_n, element);
            let old = self.proof()[at * WORD..][..WORD].try_into().unwrap();
            let new = Fr::from_array(self.env(), old) + Fr::one(self.env());
            (with_bytes(self.proof(), at, &new.to_bytes()), new)
        }

        /// The proof with the point at `element` replaced by `change` of it,
        /// and the new point.
        fn with_point(
            &self,
            element: Element,
            change: fn(&Env, G1Point) -> G1Point,
        ) -> (Vec<u8>, G1Point) {
            let at = word(self.flavour, self.log_n, element);
            let old = self.proof()[at * WORD..][..2 * WORD].try_into().unwrap();
            let new = change(
                self.env(),
                G1Point::try_from_bytes(self.env(), old).unwrap(),
            );
            (with_bytes(self.proof(), at, &new.to_bytes()), new)
        }
    }

    // bb v6.1.0: NegativeTestBase.sol and NegativeTestBaseZK.sol, testRevertSumcheckFailedRoundCheck
    #[test]
    fn a_changed_round_univariate_fails_sumcheck() {
        for name in ["simple_circuit", "coverage"] {
            for flavour in FLAVOURS {
                let case = Case::of(name, flavour);
                let (bad, value) = case.plus_one(Element::FirstUnivariate);
                assert_eq!(case.load(&bad).sumcheck_univariates[0][0], value);
                assert_eq!(
                    case.verify(&bad),
                    Err(VerifyError::SumcheckFailed),
                    "{name} {flavour:?}"
                );
            }
        }
    }

    // bb v6.1.0: NegativeTestBase.sol, testRevertSumcheckFailedFinalCheck
    #[test]
    fn a_changed_sumcheck_evaluation_fails_the_final_check() {
        for flavour in FLAVOURS {
            let case = Case::of("simple_circuit", flavour);
            let (bad, value) = case.plus_one(Element::LastEvaluation);
            assert_eq!(case.load(&bad).sumcheck_evaluations.last(), Some(&value));
            assert_eq!(
                case.verify(&bad),
                Err(VerifyError::SumcheckFailed),
                "{flavour:?}"
            );
        }
    }

    // bb v6.1.0: NegativeTestBase.sol and NegativeTestBaseZK.sol,
    // testRevertSumcheckFailedWitnessCommitment; NegativeTestBaseZK.sol, test_GeminiMaskingPoly_Negated
    #[test]
    fn a_negated_witness_commitment_fails_sumcheck() {
        for flavour in FLAVOURS {
            let case = Case::of("simple_circuit", flavour);
            let (bad, point) = case.with_point(Element::W1, negated);
            assert_eq!(case.load(&bad).w1, point);
            assert_eq!(
                case.verify(&bad),
                Err(VerifyError::SumcheckFailed),
                "{flavour:?}"
            );
        }

        let case = Case::of("simple_circuit", Flavour::Zk);
        let (bad, point) = case.with_point(Element::GeminiMasking, negated);
        assert_eq!(case.load(&bad).zk.unwrap().gemini_masking_poly, point);
        assert_eq!(case.verify(&bad), Err(VerifyError::SumcheckFailed));
    }

    // bb v6.1.0: NegativeTestBase.sol, testRevertShpleminiFailedGeminiFoldComm;
    // NegativeTestBaseZK.sol, testRevertConsistencyCheckFailedGeminiFoldComm
    #[test]
    fn a_negated_fold_commitment_fails_the_opening() {
        for (flavour, expected) in [
            (Flavour::NonZk, VerifyError::ShpleminiFailed),
            (Flavour::Zk, VerifyError::ConsistencyCheckFailed),
        ] {
            let case = Case::of("simple_circuit", flavour);
            let (bad, point) = case.with_point(Element::LastFold, negated);
            assert_eq!(case.load(&bad).gemini_fold_comms[case.log_n - 2], point);
            assert_eq!(case.verify(&bad), Err(expected), "{flavour:?}");
        }
    }

    // bb v6.1.0: NegativeTestBase.sol and NegativeTestBaseZK.sol, testRevertShpleminiFailedPairing
    #[test]
    fn a_shifted_kzg_quotient_fails_the_pairing() {
        for name in ["simple_circuit", "recursive"] {
            for flavour in FLAVOURS {
                let case = Case::of(name, flavour);
                let (bad, point) = case.with_point(Element::KzgQuotient, plus_generator);
                assert_eq!(case.load(&bad).kzg_quotient, point);
                assert_eq!(
                    case.verify(&bad),
                    Err(VerifyError::ShpleminiFailed),
                    "{name} {flavour:?}"
                );
            }
        }
    }

    // bb v6.1.0: NegativeTestBaseZK.sol, testRevertConsistencyCheckFailedFinalCheck
    #[test]
    fn a_changed_libra_evaluation_fails_the_consistency_check() {
        let case = Case::of("simple_circuit", Flavour::Zk);
        let (bad, value) = case.plus_one(Element::FirstLibraPolyEval);
        assert_eq!(case.load(&bad).zk.unwrap().libra_poly_evals[0], value);
        assert_eq!(case.verify(&bad), Err(VerifyError::ConsistencyCheckFailed));
    }

    #[test]
    fn points_at_infinity_are_rejected_without_a_trap() {
        for flavour in FLAVOURS {
            for name in ["simple_circuit", "recursive"] {
                let case = Case::of(name, flavour);
                let (bad, point) = case.with_point(Element::KzgQuotient, at_infinity);
                assert_eq!(case.load(&bad).kzg_quotient, point);
                assert_eq!(
                    case.verify(&bad),
                    Err(VerifyError::ShpleminiFailed),
                    "{name} {flavour:?}"
                );
            }

            let case = Case::of("simple_circuit", flavour);
            let (bad, point) = case.with_point(Element::W1, at_infinity);
            assert_eq!(case.load(&bad).w1, point);
            assert_eq!(
                case.verify(&bad),
                Err(VerifyError::SumcheckFailed),
                "{flavour:?}"
            );
        }
    }
}
