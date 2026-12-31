//! The verifier's entry point and its error types.

use crate::field::Fr;
use crate::flavour::Flavour;
use crate::hash::{hash32, hash_to_fr};
use crate::pairing::{check_pair, fold_and_check_pairing, PairingBatch, Schedule};
use crate::proof::{check_proof_length, load_proof};
use crate::public_inputs::{
    check_public_inputs, check_public_inputs_length, compute_public_input_delta,
};
use crate::shplemini::{verify_shplemini, OpeningBatch};
use crate::sumcheck::verify_sumcheck;
use crate::transcript::generate_transcript;
use crate::types::{
    G1Point, Proof, Transcript, VerificationKey, FIELD_ELEMENT_SIZE, PAIRING_POINTS_SIZE,
};
use crate::vk;
use soroban_sdk::crypto::bn254::Bn254Fr;
use soroban_sdk::{
    contracterror, contracttype, Bytes, BytesN, ConversionError, Env, IntoVal, TryFromVal, Val,
    Vec as HostVec,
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

impl BatchItem {
    /// The proof fills the rest of the leaf, including the KZG quotient.
    fn digest(&self) -> BytesN<32> {
        let mut leaf = Bytes::from_slice(self.proof.env(), b"UH-ITEM-1");
        leaf.extend_from_array(&self.public_inputs.len().to_be_bytes());
        leaf.append(&self.public_inputs);
        leaf.append(&self.proof);
        hash32(&leaf)
    }
}

struct BatchPlan {
    challenge: Fr,
    has_carried_pair: bool,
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
    /// A single proof goes through [`Self::verify`]. For `n >= 2`, the verifier
    /// hashes the ordered proofs and public inputs with the key hash, flavour
    /// and count to weight one shared pairing check. Each proof contributes
    /// one equation after any recursive fold, so `m = n`. Enabling Cargo
    /// features leaves this method's verification rules unchanged.
    ///
    /// For `m` fixed equations with at least one invalid equation, a uniform
    /// challenge bounds false acceptance by `(m - 1) / r`. Reducing a random
    /// 256-bit digest modulo the scalar-field order `r` gives a bound of
    /// `6 * (m - 1) / 2^256` per distinct batch hash input, assuming no
    /// collisions in the key or item hashes.
    ///
    /// # Errors
    ///
    /// Returns [`VerifyError::InvalidBatch`] for an empty batch or an element
    /// that fails to decode as a [`BatchItem`]. A failed pairing returns
    /// [`VerifyError::ShpleminiFailed`]. Errors do not identify the proof.
    /// If several proofs are invalid, the error order is unspecified.
    pub fn verify_batch(&self, items: &HostVec<BatchItem>) -> Result<(), VerifyError> {
        self.verify_batch_with_schedule(items, Schedule::Folded)
    }

    /// Verify a batch with a separate weight for each carried pairing equation.
    ///
    /// This experimental method awaits independent cryptographic review.
    /// With two or more proofs, each carried pair follows its opening in the
    /// shared MSM. For `n` proofs and `k` carried pairs, use `m = n + k` in
    /// the bounds documented on [`Self::verify_batch`]. A single proof still
    /// goes through [`Self::verify`].
    ///
    /// # Errors
    ///
    /// Returns the same error types as [`Self::verify_batch`].
    #[cfg(feature = "experimental-recursive-batch")]
    pub fn verify_batch_separate_pairs(
        &self,
        items: &HostVec<BatchItem>,
    ) -> Result<(), VerifyError> {
        self.verify_batch_with_schedule(items, Schedule::Separate)
    }

    fn verify_batch_with_schedule(
        &self,
        items: &HostVec<BatchItem>,
        schedule: Schedule,
    ) -> Result<(), VerifyError> {
        match items.len() {
            0 => Err(VerifyError::InvalidBatch),
            1 => {
                let item = items
                    .try_first_unchecked()
                    .map_err(|_| VerifyError::InvalidBatch)?;
                self.verify(&item.proof, &item.public_inputs)
            }
            _ => check_pair(&self.env, self.batch_points(items, schedule)?),
        }
    }

    /// Bind the complete ordered batch before evaluating any opening.
    fn prepare_batch(
        &self,
        items: &HostVec<BatchItem>,
        schedule: Schedule,
    ) -> Result<BatchPlan, VerifyError> {
        const PAIR_BYTES: usize = PAIRING_POINTS_SIZE * FIELD_ELEMENT_SIZE;
        let default_pair = Bytes::from_array(&self.env, &[0; PAIR_BYTES]);
        let mut has_carried_pair = false;
        let log_n =
            usize::try_from(self.vk.log_circuit_size).map_err(|_| VerifyError::ProofLength)?;
        let mut root = Bytes::from_slice(&self.env, b"UH-OPEN-BATCH-1");
        root.extend_from_array(&self.vk_hash());
        root.push_back(self.flavour as u8);
        root.extend_from_array(&items.len().to_be_bytes());
        for item in items.try_iter() {
            let item = item.map_err(|_| VerifyError::InvalidBatch)?;
            check_proof_length(self.flavour, log_n, &item.proof)?;
            if let Err(error) = check_public_inputs_length(&item.public_inputs, &self.vk) {
                // As in verify, a malformed proof takes precedence over bad inputs.
                load_proof(&self.env, self.flavour, log_n, &item.proof)?;
                return Err(error);
            }
            // Eight zero limbs are the default. This only selects a path.
            // Both paths still parse and validate every proof in full.
            if !has_carried_pair {
                has_carried_pair = item.proof.slice(..PAIR_BYTES as u32) != default_pair;
            }
            root.append(item.digest().as_ref());
        }
        if has_carried_pair && schedule != Schedule::Folded {
            root.copy_from_slice(0, b"UH-OPEN-BATCH-2");
        }
        Ok(BatchPlan {
            challenge: hash_to_fr(&root),
            has_carried_pair,
        })
    }

    fn batch_points(
        &self,
        items: &HostVec<BatchItem>,
        schedule: Schedule,
    ) -> Result<(G1Point, G1Point), VerifyError> {
        let plan = self.prepare_batch(items, schedule)?;
        if plan.has_carried_pair && schedule == Schedule::Folded {
            return self.evaluated_batch_points(items, plan.challenge);
        }

        let mut batch = OpeningBatch::new(&self.env, &self.vk, &plan.challenge, schedule);
        for item in items.try_iter() {
            let item = item.map_err(|_| VerifyError::InvalidBatch)?;
            let (proof, transcript) =
                self.verify_through_sumcheck(&item.proof, &item.public_inputs)?;
            batch.push(&proof, &transcript)?;
        }
        batch.aggregate()
    }

    // The default recursive fold needs each opening pair separately.
    // This also gives the reference result for ordinary batches in tests.
    fn evaluated_batch_points(
        &self,
        items: &HostVec<BatchItem>,
        challenge: Fr,
    ) -> Result<(G1Point, G1Point), VerifyError> {
        let mut batch = PairingBatch::new(&self.env, challenge);
        for item in items.try_iter() {
            let item = item.map_err(|_| VerifyError::InvalidBatch)?;
            let (pairing_point_object, p0, p1) =
                self.verify_to_pair(&item.proof, &item.public_inputs)?;
            batch.push(&self.env, &pairing_point_object, &p0, &p1)?;
        }
        batch.aggregate(&self.env)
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
        let (proof, transcript) = self.verify_through_sumcheck(proof_bytes, public_inputs_bytes)?;
        let (p0, p1) = verify_shplemini(&self.env, &proof, &self.vk, &transcript)?;
        Ok((proof.pairing_point_object, p0, p1))
    }

    // Inlining this large return value saves about 55k Wasm instructions
    // per proof in the direct schedule (Rust 1.100.1, release profile).
    #[cfg_attr(feature = "experimental-recursive-batch", inline(always))]
    fn verify_through_sumcheck(
        &self,
        proof_bytes: &Bytes,
        public_inputs_bytes: &Bytes,
    ) -> Result<(Proof, Transcript), VerifyError> {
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
        Ok((proof, transcript))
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
    mod corpus;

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

    fn batch_fixture(h: &Harness) -> (UltraHonkVerifier, BatchItem) {
        let verifier =
            UltraHonkVerifier::new(&h.env, h.verifier.flavour().into(), &h.bytes(&h.fixture.vk))
                .unwrap();
        let item = BatchItem {
            proof: h.bytes(&h.fixture.proof),
            public_inputs: h.bytes(&h.fixture.public_inputs),
        };
        (verifier, item)
    }

    fn flip(bytes: &mut Bytes, i: u32) {
        bytes.set(i, bytes.get(i).unwrap() ^ 1);
    }

    // OpenSSL 4.0.1 dgst -keccak-256 over the encodings in DEVIATIONS.md.
    // Each vector uses simple_circuit twice, with the last quotient byte's
    // low bit flipped in the second copy. Only the root is reduced modulo r.
    #[test]
    fn batch_challenge_matches_independent_vectors() {
        for (flavour, first, second, challenge) in [
            (
                Flavour::NonZk,
                "4513d28263b0d0178d56d011bdf4d97f0827a7e5942e8a8826361a19115e2ea1",
                "419816da75fb38bc4fbb2a0e739707916fe7b8dab7553cd4ca284177a763aaeb",
                "2bbe23d41a54879f99d2987c6f6fe4a684af57b6da5569f669acf265ac2e4026",
            ),
            (
                Flavour::Zk,
                "452038a71fa050c444b76263e8b1e1ba3a12b1d878dc258709ed8e1fcf318254",
                "9640cfa263d979c23d92c0f4ee6877f5a7a0f7696dac064ba53b43124021fa8b",
                "258811d30ae8767029b71a0027635f0c249edfae1c00a5c5c120136dce40df6c",
            ),
        ] {
            let h = Harness::default(flavour.into());
            let (v, item) = batch_fixture(&h);
            let mut other = item.clone();
            flip(&mut other.proof, item.proof.len() - 1);
            assert_eq!(hex::encode(item.digest().to_array()), first);
            assert_eq!(hex::encode(other.digest().to_array()), second);
            let items = HostVec::from_array(&h.env, [item, other]);
            for &schedule in Schedule::ALL {
                let c = v.prepare_batch(&items, schedule).unwrap().challenge;
                assert_eq!(hex::encode(c.to_bytes()), challenge, "{schedule:?}");
            }
        }
    }

    #[test]
    fn batch_challenge_binds_the_key_and_ordered_items() {
        for flavour in Flavour::all() {
            let h = Harness::default(flavour.into());
            let (v, item) = batch_fixture(&h);
            let digest = |items: &[BatchItem]| {
                v.prepare_batch(&HostVec::from_slice(&h.env, items), Schedule::Folded)
                    .unwrap()
                    .challenge
            };
            let copies = [item.clone(), item.clone(), item.clone()];
            let original = digest(&copies);
            assert_ne!(original, digest(&copies[..2]));
            let key = ultrahonk_test_utils::Fixture::load("small_circuit", flavour.into()).vk;
            let other = UltraHonkVerifier::new(&h.env, flavour, &h.bytes(&key)).unwrap();
            assert_ne!(
                original,
                other
                    .prepare_batch(&HostVec::from_slice(&h.env, &copies), Schedule::Folded)
                    .unwrap()
                    .challenge
            );

            for change in [Region::W1, Region::Kzg] {
                let mut items = copies.clone();
                flip(&mut items[0].proof, h.layout().offset(change, 0) as u32);
                let changed = digest(&items);
                assert_ne!(original, changed);
                items.swap(0, 2);
                assert_ne!(changed, digest(&items));
                assert_ne!(original, digest(&items));
            }
            let mut items = copies.clone();
            flip(&mut items[1].public_inputs, 0);
            assert_ne!(original, digest(&items));
        }
    }

    // Evaluate each opening independently, then weight the two sides.
    fn compare_batch_points(
        v: &UltraHonkVerifier,
        items: &HostVec<BatchItem>,
    ) -> (G1Point, G1Point) {
        let c = v.prepare_batch(items, Schedule::Folded).unwrap().challenge;
        let reference = v.evaluated_batch_points(items, c).unwrap();
        let actual = v.batch_points(items, Schedule::Folded).unwrap();
        assert_eq!(actual, reference);
        actual
    }

    // OpenSSL 4.0.1 Keccak-256, two copies of the recursive fixture.
    // Version 1 weights folded pairs. Version 2 weights separate equations.
    #[test]
    fn recursive_batch_challenge_matches_its_schedule() {
        for (flavour, folded, direct) in [
            (
                Flavour::NonZk,
                "043f469eecf7635441e75ce6cea4e7d70ace4d2bda1b75750d267c8b2ca9299d",
                "0759c7e00f9b325139450345792d42c4a78759c4c289932abc78f20ff2b3c608",
            ),
            (
                Flavour::Zk,
                "2116627127770b8940b8bf2a96037a05acf35e773d27ae70ddd6147fe35c6396",
                "0af381f5b6a5271d65621df8fe9d3a8318a94ef3a475d98ef048c09a392ebe7c",
            ),
        ] {
            let h = Harness::of(RECURSIVE_CIRCUIT, flavour.into());
            let (v, item) = batch_fixture(&h);
            let items = HostVec::from_array(&h.env, [item.clone(), item]);
            for &schedule in Schedule::ALL {
                let c = v.prepare_batch(&items, schedule).unwrap().challenge;
                let expected = if schedule == Schedule::Folded {
                    folded
                } else {
                    direct
                };
                assert_eq!(
                    hex::encode(c.to_bytes()),
                    expected,
                    "{flavour:?} {schedule:?}"
                );
            }
        }
    }

    #[test]
    fn batch_points_match_bbs_equations_in_order() {
        for name in [DEFAULT_CIRCUIT, RECURSIVE_CIRCUIT] {
            for flavour in Flavour::all() {
                let h = Harness::of(name, flavour.into());
                let (v, item) = batch_fixture(&h);
                let items = HostVec::from_array(&h.env, [item.clone(), item.clone(), item]);
                for &schedule in Schedule::ALL {
                    let c = v.prepare_batch(&items, schedule).unwrap().challenge;
                    let paths = if name == RECURSIVE_CIRCUIT && schedule != Schedule::Folded {
                        &[
                            ["shplemini.fold.P0BeforeFold", "shplemini.fold.P1BeforeFold"],
                            ["shplemini.fold.P0Other", "shplemini.fold.P1Other"],
                        ][..]
                    } else {
                        &[["shplemini.P0", "shplemini.P1"]][..]
                    };
                    let mut sums = [G1Point::infinity(&h.env), G1Point::infinity(&h.env)];
                    for (i, pair) in paths.iter().cycle().take(3 * paths.len()).enumerate() {
                        let weight = c.pow(i as u64);
                        for (sum, path) in sums.iter_mut().zip(pair) {
                            let point =
                                G1Point::try_from_bytes(&h.env, &h.fixture.bb_values.point(path))
                                    .unwrap();
                            sum.0 =
                                sum.0.clone() + h.env.crypto().bn254().g1_mul(&point.0, &weight.0);
                        }
                    }
                    let (a, b) = v.batch_points(&items, schedule).unwrap();
                    assert_eq!([a, b], sums, "{name} {flavour:?} {schedule:?}");
                }
            }
        }
    }

    #[test]
    fn distinct_openings_match_in_both_orders() {
        let h = Harness::of("tornado", Flavour::Zk.into());
        let (v, first) = batch_fixture(&h);
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../circuits/tornado/fixtures/e2e");
        let read = |file: &str| h.bytes(&std::fs::read(dir.join(file)).unwrap());
        let second = BatchItem {
            proof: read("zk.proof"),
            public_inputs: read("public_inputs"),
        };
        for (a, b) in [(&first, &second), (&second, &first)] {
            let mut items = HostVec::from_array(&h.env, [a.clone(), b.clone()]);
            compare_batch_points(&v, &items);
            items.push_back(a.clone());
            compare_batch_points(&v, &items);
        }

        let mut a = first;
        let mut b = second;
        let k = h.layout().offset(Region::Kzg, 0) as u32;
        let tail = a.proof.slice(k..);
        a.proof = a.proof.slice(..k);
        a.proof.append(&b.proof.slice(k..));
        b.proof = b.proof.slice(..k);
        b.proof.append(&tail);
        let swapped = HostVec::from_array(&h.env, [a, b]);
        compare_batch_points(&v, &swapped);
        assert_eq!(v.verify_batch(&swapped), Err(VerifyError::ShpleminiFailed));
    }

    #[test]
    fn a_carried_pair_anywhere_is_detected_and_validated() {
        let size = PAIRING_POINTS_SIZE * FIELD_ELEMENT_SIZE;
        for flavour in Flavour::all() {
            let h = Harness::default(flavour.into());
            let (v, ordinary) = batch_fixture(&h);
            let recursive = ultrahonk_test_utils::Fixture::load(RECURSIVE_CIRCUIT, flavour.into());
            let mut carried = ordinary.clone();
            carried.proof.copy_from_slice(0, &recursive.proof[..size]);
            let mut infinity = carried.clone();
            infinity
                .proof
                .copy_from_slice(0, &[0; PAIRING_POINTS_SIZE * FIELD_ELEMENT_SIZE / 2]);
            let mut malformed = ordinary.clone();
            malformed.proof.set(0, 0xff);
            let plain = HostVec::from_array(&h.env, [ordinary.clone(), ordinary.clone(), ordinary]);
            assert!(
                !v.prepare_batch(&plain, Schedule::Folded)
                    .unwrap()
                    .has_carried_pair
            );
            for i in 0..plain.len() {
                for (item, error) in [
                    // Splicing in a well-formed pair changes the transcript.
                    (&carried, VerifyError::SumcheckFailed),
                    (&infinity, VerifyError::PointAtInfinity),
                    (&malformed, VerifyError::LimbOutOfRange),
                ] {
                    let mut items = plain.clone();
                    items.set(i, item.clone());
                    for &schedule in Schedule::ALL {
                        assert!(v.prepare_batch(&items, schedule).unwrap().has_carried_pair);
                        assert_eq!(v.verify_batch_with_schedule(&items, schedule), Err(error));
                    }
                }
            }
        }
    }

    // The last quotient change would cancel the first under the old weights.
    // Recompute the challenge over the final proof bytes before checking.
    #[test]
    fn an_error_fitted_to_the_challenge_is_rejected() {
        let h = Harness::default(Flavour::NonZk.into());
        let (v, item) = batch_fixture(&h);
        let env = &h.env;
        let quotient = h.proof().kzg_quotient;
        let shifted = |delta: Fr| {
            let shift = env
                .crypto()
                .bn254()
                .g1_mul(&G1Point::generator(env).0, &delta.0);
            let mut changed = item.clone();
            changed.proof.copy_from_slice(
                h.layout().offset(Region::Kzg, 0) as u32,
                &(quotient.0.clone() + shift).to_array(),
            );
            changed
        };
        for (fixed, fitted) in [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)] {
            let mut items = HostVec::from_array(env, [item.clone(), item.clone(), item.clone()]);
            items.set(fixed, shifted(Fr::one(env)));
            let seen = v.prepare_batch(&items, Schedule::Folded).unwrap().challenge;
            let ratio = seen.pow(fixed.into()) * seen.pow(fitted.into()).inverse();
            items.set(fitted, shifted(-ratio));

            let stale = v.evaluated_batch_points(&items, seen.clone()).unwrap();
            assert_eq!(check_pair(env, stale), Ok(()));
            assert_ne!(
                v.prepare_batch(&items, Schedule::Folded).unwrap().challenge,
                seen
            );
            assert_eq!(v.verify_batch(&items), Err(VerifyError::ShpleminiFailed));
        }
    }
}
