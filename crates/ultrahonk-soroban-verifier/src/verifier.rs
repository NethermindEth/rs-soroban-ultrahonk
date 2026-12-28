//! The verifier's entry point and its error types.

use crate::field::Fr;
use crate::flavour::Flavour;
use crate::pairing::{fold_and_check_pairing, PairingBatch};
use crate::proof::{load_proof_from_slice, MAX_PROOF_BYTES};
use crate::public_inputs::{check_public_inputs, compute_public_input_delta};
use crate::shplemini::verify_shplemini;
use crate::sumcheck::verify_sumcheck;
use crate::transcript::generate_transcript_from_slice;
use crate::types::{G1Point, VerificationKey, PAIRING_POINTS_SIZE};
use crate::vk;
use soroban_sdk::crypto::bn254::Bn254Fr;
use soroban_sdk::{
    contracterror, contracttype, Bytes, BytesN, ConversionError, Env, IntoVal, TryFromVal, Val,
};

/// Why a verification key could not be loaded from bytes.
///
/// The key is public data, so the variants only need to tell the deployer
/// what kind of mistake was made.
// Contracts expose these numbers to clients: never renumber or reuse one, here or in `VerifyError`.
// One block of 100 per enum, in a range that OpenZeppelin's Stellar contracts leave free.
#[contracterror]
#[repr(u32)]
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum VkLoadError {
    /// The byte length is not that of a bb 6.1 key (1,888 bytes).
    InvalidLength = 9101,
    /// The header holds out-of-range or inconsistent values.
    InvalidParameters = 9102,
    /// A G1 commitment has a coordinate at or above the base-field modulus, or
    /// is not on the BN254 curve, or a sigma, ID or Lagrange commitment is at
    /// infinity.
    InvalidPoint = 9103,
}

/// Why a proof or batch was rejected.
///
/// [`Self::ProofLength`] through [`Self::PointAtInfinity`] and [`Self::InvalidBatch`]
/// report malformed input. The other variants report failed checks.
/// Each of bb's Solidity errors that can be reached from a proof has a
/// counterpart here, named in its comment.
// Contracts expose these numbers to clients: never renumber or reuse one, here or in `VkLoadError`.
#[contracterror]
#[repr(u32)]
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum VerifyError {
    /// The proof's byte length is not the one its flavour and the key's
    /// `log_circuit_size` give.
    // bb v6.1.0: honk_contract.hpp, Errors.ProofLengthWrongWithLogN
    ProofLength = 9201,
    /// The public inputs are not a whole number of 32-byte words, or their
    /// count differs from the key's.
    // bb v6.1.0: honk_contract.hpp, Errors.PublicInputsLengthWrong
    PublicInputsLength = 9202,
    /// A field element in the proof or the public inputs is at or above the
    /// scalar-field modulus.
    // bb v6.1.0: honk_contract.hpp, Errors.ValueGeFieldOrder
    NonCanonicalField = 9203,
    /// A limb of the pairing-point object is wider than 136 bits (low limb)
    /// or 120 bits (high limb).
    // bb v6.1.0: honk_contract.hpp, Errors.ValueGeLimbMax
    LimbOutOfRange = 9204,
    /// A G1 point in the proof has a coordinate at or above the base-field
    /// modulus, or is not on the curve.
    // bb v6.1.0: honk_contract.hpp, Errors.ValueGeGroupOrder
    InvalidPoint = 9205,
    /// The point at infinity appears where bb rejects it.
    // bb v6.1.0: honk_contract.hpp, Errors.PointAtInfinity
    PointAtInfinity = 9206,
    /// A value that has to be inverted is zero. This is the denominator of
    /// the public-input delta.
    // bb v6.1.0: honk_contract.hpp, Errors.InvertOfZero
    InvertOfZero = 9207,
    /// A sumcheck round or the final relation check failed.
    // bb v6.1.0: honk_contract.hpp, Errors.SumcheckFailed
    SumcheckFailed = 9208,
    /// ZK only: the Gemini challenge lies in the Libra subgroup.
    // bb v6.1.0: honk_zk_contract.hpp, Errors.GeminiChallengeInSubgroup
    GeminiChallengeInSubgroup = 9209,
    /// ZK only: the Libra evaluations are inconsistent.
    // bb v6.1.0: honk_zk_contract.hpp, Errors.ConsistencyCheckFailed
    ConsistencyCheckFailed = 9210,
    /// The batch opening or the final pairing check failed.
    // bb v6.1.0: honk_contract.hpp, Errors.ShpleminiFailed
    ShpleminiFailed = 9211,
    /// The batch is empty or an element could not be decoded as a [`BatchItem`].
    InvalidBatch = 9212,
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
            FixtureVerifyError::InvalidBatch => Self::InvalidBatch,
        }
    }
}

/// A proof and its own public inputs, encoded as for [`UltraHonkVerifier::verify`].
#[contracttype]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BatchItem {
    pub proof: Bytes,
    pub public_inputs: Bytes,
}

/// A verifier bound to a Soroban environment, a proof flavour and a validated
/// verification key.
///
/// Construct with [`Self::new`], then use [`Self::verify`] for proofs of the
/// circuit the key represents. Key validation checks its encoding and
/// structural consistency; the application must establish that it is the
/// intended circuit's key.
///
/// A contract can store a verifier. One read from storage is not checked again:
/// read it only from the contract's own storage, and never take one from a caller.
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
    /// commitment has a coordinate at or above p or is off the curve, or if a
    /// sigma, ID or Lagrange commitment is at infinity.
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

    /// The verification key's bytes, as passed to [`Self::new`].
    pub fn vk_bytes(&self) -> Bytes {
        self.vk.to_bytes(&self.env)
    }

    /// The parsed verification key.
    #[cfg(test)]
    pub(crate) fn vk(&self) -> &VerificationKey {
        &self.vk
    }

    /// The key's hash, big-endian: keccak-256 of its bytes, reduced mod r.
    // bb v6.1.0: honk_contract.hpp, $VK_HASH
    pub fn vk_hash(&self) -> [u8; 32] {
        self.vk_hash.to_bytes()
    }

    /// Verify a batch of proofs against the loaded key. All of them must have
    /// this verifier's flavour. The batch succeeds only if every proof is valid
    /// for its own public inputs.
    ///
    /// Two or more proofs share one pairing check. For each distinct batch of
    /// `n` pairs containing an invalid pair, a uniform challenge bounds the
    /// chance of acceptance by `(n - 1) / r`, where `r` is the scalar-field
    /// modulus. This is an estimate for the challenge derived by reducing a
    /// Keccak-256 digest modulo `r`. A single proof gets the same checks as
    /// [`Self::verify`].
    ///
    /// # Errors
    ///
    /// Returns [`VerifyError::InvalidBatch`] for an empty batch or an element
    /// that fails to decode as a [`BatchItem`]. For an invalid proof, returns
    /// the error that [`Self::verify`] gives for that proof. The error
    /// does not say which proof it belongs to. If several proofs are invalid, do
    /// not rely on which of their errors is returned.
    pub fn verify_batch(&self, items: &soroban_sdk::Vec<BatchItem>) -> Result<(), VerifyError> {
        let mut batch = PairingBatch::new(&self.env);
        for item in items.try_iter() {
            let item = item.map_err(|_| VerifyError::InvalidBatch)?;
            let (pairing_point_object, p0, p1) =
                self.verify_to_pair(&item.proof, &item.public_inputs)?;
            batch.push(&self.env, &pairing_point_object, &p0, &p1)?;
        }
        batch.check(&self.env)
    }

    /// Verify a proof against the loaded key.
    ///
    /// `proof_bytes` is the proof as bb writes it, of the length its flavour
    /// and the key's circuit size fix. `public_inputs_bytes` holds the
    /// circuit's public inputs in circuit order, each a canonical big-endian
    /// 32-byte field element, without the proof's pairing-point object.
    ///
    /// # Errors
    ///
    /// Returns the first error encountered. The proof is parsed before the
    /// public inputs are checked. `DEVIATIONS.md` lists where the order differs
    /// from bb's.
    ///
    /// After parsing, the public-input delta can fail with
    /// [`VerifyError::InvertOfZero`] and sumcheck with [`VerifyError::SumcheckFailed`].
    /// ZK proofs can also fail with [`VerifyError::GeminiChallengeInSubgroup`]
    /// or [`VerifyError::ConsistencyCheckFailed`]. A failed opening or final
    /// pairing check returns [`VerifyError::ShpleminiFailed`].
    // bb v6.1.0: honk_contract.hpp, verify; honk_zk_contract.hpp, verify
    pub fn verify(
        &self,
        proof_bytes: &Bytes,
        public_inputs_bytes: &Bytes,
    ) -> Result<(), VerifyError> {
        let (pairing_point_object, p0, p1) =
            self.verify_to_pair(proof_bytes, public_inputs_bytes)?;
        fold_and_check_pairing(&self.env, &pairing_point_object, &p0, &p1)
    }

    /// Every check of [`Self::verify`] before the pairing. Returns the proof's
    /// pairing-point object and the pair its opening check ends with. The proof
    /// is valid only if both also pass the pairing check.
    fn verify_to_pair(
        &self,
        proof_bytes: &Bytes,
        public_inputs_bytes: &Bytes,
    ) -> Result<([Fr; PAIRING_POINTS_SIZE], G1Point, G1Point), VerifyError> {
        let env = &self.env;
        let log_n =
            usize::try_from(self.vk.log_circuit_size).map_err(|_| VerifyError::ProofLength)?;
        let (proof, mut transcript) = {
            let mut buffer = [0u8; MAX_PROOF_BYTES];
            let raw_proof = buffer
                .get_mut(..proof_bytes.len() as usize)
                .ok_or(VerifyError::ProofLength)?;
            proof_bytes.copy_into_slice(raw_proof);
            let proof = load_proof_from_slice(env, self.flavour, log_n, raw_proof)?;
            check_public_inputs(public_inputs_bytes, &self.vk)?;
            let transcript = generate_transcript_from_slice(
                env,
                self.flavour,
                raw_proof,
                public_inputs_bytes,
                &self.vk_hash,
                log_n,
            )?;
            (proof, transcript)
        };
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
        Ok((proof.pairing_point_object, p0, p1))
    }
}

/// The stored form of [`UltraHonkVerifier`].
#[contracttype]
struct StoredVerifier {
    flavour: Flavour,
    vk_bytes: BytesN<{ vk::VK_BYTES }>,
    vk_hash: BytesN<32>,
}

impl TryFromVal<Env, UltraHonkVerifier> for Val {
    type Error = ConversionError;

    fn try_from_val(env: &Env, verifier: &UltraHonkVerifier) -> Result<Self, Self::Error> {
        let stored = StoredVerifier {
            flavour: verifier.flavour,
            vk_bytes: verifier.vk.to_bytes(env).try_into()?,
            vk_hash: verifier.vk_hash.0.to_bytes(),
        };
        Ok(stored.into_val(env))
    }
}

impl TryFromVal<Env, Val> for UltraHonkVerifier {
    type Error = ConversionError;

    fn try_from_val(env: &Env, val: &Val) -> Result<Self, Self::Error> {
        let stored = StoredVerifier::try_from_val(env, val)?;
        Ok(Self {
            env: env.clone(),
            flavour: stored.flavour,
            vk: vk::load_vk_unchecked(env, stored.vk_bytes.as_bytes()),
            vk_hash: Fr(Bn254Fr::from_bytes(stored.vk_hash)),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::HarnessExt;
    use crate::types::G1Point;
    use ultrahonk_test_utils::Region;
    use ultrahonk_test_utils::{with_bytes, Harness, DEFAULT_CIRCUIT, RECURSIVE_CIRCUIT};

    /// The circuit's proof with the point of region `r` at infinity.
    fn at_infinity(harness: &Harness, r: Region) -> Vec<u8> {
        let infinity = G1Point::infinity(&harness.env).to_bytes();
        with_bytes(
            &harness.fixture.proof,
            harness.layout().offset(r, 0),
            &infinity,
        )
    }

    /// The error `verify` gives for `proof` with the circuit's public inputs.
    fn rejection(harness: &Harness, proof: &[u8]) -> VerifyError {
        harness.verify_proof(proof).into()
    }

    #[test]
    fn points_at_infinity_are_rejected_without_a_trap() {
        for flavour in Flavour::all() {
            for name in [DEFAULT_CIRCUIT, RECURSIVE_CIRCUIT] {
                let harness = Harness::of(name, flavour.into());
                let bad = at_infinity(&harness, Region::Kzg);
                let infinity = G1Point::infinity(&harness.env);
                assert_eq!(harness.load(&bad).unwrap().kzg_quotient, infinity);
                assert_eq!(
                    rejection(&harness, &bad),
                    VerifyError::ShpleminiFailed,
                    "{name} {flavour:?}"
                );
            }

            let harness = Harness::default(flavour.into());
            let bad = at_infinity(&harness, Region::W1);
            let infinity = G1Point::infinity(&harness.env);
            assert_eq!(harness.load(&bad).unwrap().w1, infinity);
            assert_eq!(
                rejection(&harness, &bad),
                VerifyError::SumcheckFailed,
                "{flavour:?}"
            );
        }
    }
}
