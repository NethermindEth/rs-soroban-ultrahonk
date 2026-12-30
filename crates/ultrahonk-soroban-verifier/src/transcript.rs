//! The Fiat–Shamir challenges of a proof.
//!
//! The verifier derives every challenge by hashing what the prover has sent
//! up to that point with Keccak-256 and reducing the digest modulo the
//! scalar-field modulus. Each round after the first starts its input with the
//! challenge of the round before, which chains the rounds together. A proof
//! of a circuit with `log_n` sumcheck rounds takes `10 + log_n` hashes.
//!
//! A ZK proof goes through the same rounds. It has one more, for the Libra
//! challenge, and three of the others hash a few more elements: the Gemini
//! masking commitment in round 0, a ninth coefficient in every sumcheck
//! round, and the Libra elements in the rounds of ρ and ν. The caller passes
//! the flavour, the same one it passes to
//! [`load_proof_from_slice`](crate::proof::load_proof_from_slice).
//!
//! A scalar enters a hash as its 32 big-endian bytes and a point as `x`
//! followed by `y`, 64 bytes. The point at infinity is 64 zero bytes, here as
//! in bb.

use crate::field::Fr;
use crate::flavour::Flavour;
use crate::hash::hash_to_limbs;
use crate::types::{
    RelationParameters, Transcript, Word, CONST_PROOF_SIZE_LOG_N, FIELD_ELEMENT_SIZE,
    LIBRA_EVALUATIONS, NUMBER_OF_ALPHAS, NUMBER_OF_ENTITIES, NUMBER_OF_ENTITIES_ZK,
    PAIRING_POINTS_SIZE,
};
use crate::verifier::VerifyError;
use soroban_sdk::{Bytes, Env};

/// Words in the longest hash input after round 0: the previous challenge and
/// the Gemini fold commitments of the largest circuit.
const MAX_ROUND_WORDS: usize = 1 + 2 * (CONST_PROOF_SIZE_LOG_N - 1);
// The round of ρ in a ZK proof: the previous challenge, the evaluations, the
// Libra evaluation and two Libra commitments.
const _: () = assert!(MAX_ROUND_WORDS >= 1 + NUMBER_OF_ENTITIES_ZK + 1 + 2 * 2);

/// The words of the proof that are not hashed yet, and the input of the next
/// hash, which starts with the previous challenge.
struct Rounds<'a> {
    env: &'a Env,
    buffer: [u8; MAX_ROUND_WORDS * FIELD_ELEMENT_SIZE],
    unread: &'a [Word],
}

impl<'a> Rounds<'a> {
    fn elements(&mut self, words: usize) -> Result<&'a [u8], VerifyError> {
        let (elements, unread) = self
            .unread
            .split_at_checked(words)
            .ok_or(VerifyError::ProofLength)?;
        self.unread = unread;
        Ok(elements.as_flattened())
    }

    fn hash(&mut self, input: &Bytes) -> Fr {
        let limbs = hash_to_limbs(input);
        for (bytes, limb) in self.buffer.as_chunks_mut::<8>().0.iter_mut().zip(limbs) {
            *bytes = limb.to_be_bytes();
        }
        Fr::from_limbs(self.env, limbs)
    }

    fn challenge(&mut self, words: usize) -> Result<Fr, VerifyError> {
        let elements = self.elements(words)?;
        let end = FIELD_ELEMENT_SIZE + elements.len();
        self.buffer
            .get_mut(FIELD_ELEMENT_SIZE..end)
            .ok_or(VerifyError::ProofLength)?
            .copy_from_slice(elements);
        let round = self.buffer.get(..end).ok_or(VerifyError::ProofLength)?;
        let input = Bytes::from_slice(self.env, round);
        Ok(self.hash(&input))
    }
}

/// `public_inputs` goes into the hash as it is. The caller has checked its
/// length against the key and that every input is below the scalar-field
/// modulus; bb makes the second check inside this function.
// bb v6.1.0: honk_contract.hpp, generateEtaChallenge; honk_zk_contract.hpp, generateEtaChallenge
fn generate_eta_challenge(
    rounds: &mut Rounds,
    flavour: Flavour,
    public_inputs: &Bytes,
    vk_hash: &Fr,
) -> Result<(Fr, Fr), VerifyError> {
    let mut round0 = Bytes::from_array(rounds.env, &vk_hash.to_bytes());
    round0.append(public_inputs);
    let masking_poly = if flavour.is_zk() { 2 } else { 0 };
    round0.extend_from_slice(rounds.elements(PAIRING_POINTS_SIZE + masking_poly + 3 * 2)?);

    let eta = rounds.hash(&round0);
    let rom_logup_gamma = rounds.challenge(0)?;
    Ok((eta, rom_logup_gamma))
}

// bb v6.1.0: honk_contract.hpp, generateBetaGammaChallenges; honk_zk_contract.hpp, generateBetaGammaChallenges
fn generate_beta_gamma_challenges(rounds: &mut Rounds) -> Result<(Fr, Fr), VerifyError> {
    let beta = rounds.challenge(3 * 2)?;
    let gamma = rounds.challenge(0)?;
    Ok((beta, gamma))
}

/// η, the ROM gamma, β and γ. The public-input delta is left at zero;
/// `verify` computes it from β and γ and stores it afterwards, as bb does.
// bb v6.1.0: honk_contract.hpp, generateRelationParametersChallenges; honk_zk_contract.hpp, generateRelationParametersChallenges
fn generate_relation_parameters_challenges(
    rounds: &mut Rounds,
    flavour: Flavour,
    public_inputs: &Bytes,
    vk_hash: &Fr,
) -> Result<RelationParameters, VerifyError> {
    let (eta, rom_logup_gamma) = generate_eta_challenge(rounds, flavour, public_inputs, vk_hash)?;
    let (beta, gamma) = generate_beta_gamma_challenges(rounds)?;
    Ok(RelationParameters {
        eta,
        rom_logup_gamma,
        beta,
        gamma,
        public_inputs_delta: Fr::zero(rounds.env),
    })
}

// bb v6.1.0: honk_contract.hpp, generateAlphaChallenges; honk_zk_contract.hpp, generateAlphaChallenges
fn generate_alpha_challenges(rounds: &mut Rounds) -> Result<[Fr; NUMBER_OF_ALPHAS], VerifyError> {
    let alpha = rounds.challenge(2 * 2)?;

    let mut alphas = Fr::zero_array::<NUMBER_OF_ALPHAS>(rounds.env);
    alphas[0] = alpha.clone();
    for i in 1..NUMBER_OF_ALPHAS {
        alphas[i] = &alphas[i - 1] * &alpha;
    }
    Ok(alphas)
}

// bb v6.1.0: honk_contract.hpp, generateGateChallenges; honk_zk_contract.hpp, generateGateChallenges
fn generate_gate_challenges(
    rounds: &mut Rounds,
    log_n: usize,
) -> Result<[Fr; CONST_PROOF_SIZE_LOG_N], VerifyError> {
    let mut gate_challenges = Fr::zero_array::<CONST_PROOF_SIZE_LOG_N>(rounds.env);
    gate_challenges[0] = rounds.challenge(0)?;
    for i in 1..log_n {
        gate_challenges[i] = &gate_challenges[i - 1] * &gate_challenges[i - 1];
    }
    Ok(gate_challenges)
}

// bb v6.1.0: honk_zk_contract.hpp, generateLibraChallenge
fn generate_libra_challenge(rounds: &mut Rounds) -> Result<Fr, VerifyError> {
    rounds.challenge(2 + 1)
}

// bb v6.1.0: honk_contract.hpp, generateSumcheckChallenges; honk_zk_contract.hpp, generateSumcheckChallenges
fn generate_sumcheck_challenges(
    rounds: &mut Rounds,
    flavour: Flavour,
    log_n: usize,
) -> Result<[Fr; CONST_PROOF_SIZE_LOG_N], VerifyError> {
    let mut challenges = Fr::zero_array::<CONST_PROOF_SIZE_LOG_N>(rounds.env);
    for challenge in challenges.iter_mut().take(log_n) {
        *challenge = rounds.challenge(flavour.batched_relation_partial_length())?;
    }
    Ok(challenges)
}

// bb v6.1.0: honk_contract.hpp, generateRhoChallenge; honk_zk_contract.hpp, generateRhoChallenge
fn generate_rho_challenge(rounds: &mut Rounds, flavour: Flavour) -> Result<Fr, VerifyError> {
    rounds.challenge(match flavour {
        Flavour::NonZk => NUMBER_OF_ENTITIES,
        Flavour::Zk => NUMBER_OF_ENTITIES_ZK + 1 + 2 * 2,
    })
}

// bb v6.1.0: honk_contract.hpp, generateGeminiRChallenge; honk_zk_contract.hpp, generateGeminiRChallenge
fn generate_gemini_r_challenge(rounds: &mut Rounds, log_n: usize) -> Result<Fr, VerifyError> {
    rounds.challenge(2 * (log_n - 1))
}

// bb v6.1.0: honk_contract.hpp, generateShplonkNuChallenge; honk_zk_contract.hpp, generateShplonkNuChallenge
fn generate_shplonk_nu_challenge(
    rounds: &mut Rounds,
    flavour: Flavour,
    log_n: usize,
) -> Result<Fr, VerifyError> {
    rounds.challenge(match flavour {
        Flavour::NonZk => log_n,
        Flavour::Zk => log_n + LIBRA_EVALUATIONS,
    })
}

// bb v6.1.0: honk_contract.hpp, generateShplonkZChallenge; honk_zk_contract.hpp, generateShplonkZChallenge
fn generate_shplonk_z_challenge(rounds: &mut Rounds) -> Result<Fr, VerifyError> {
    rounds.challenge(2)
}

/// Derives every challenge of a proof of either flavour.
///
/// `vk_hash` is the hash of the key the proof is checked against and `log_n`
/// the key's `log_circuit_size`. `public_inputs` holds the circuit's public
/// inputs as 32-byte words, without the pairing-point object, which is taken
/// from the proof. The bytes are hashed as they are, so the caller must have
/// passed the same `proof_bytes`, `flavour` and `log_n` to
/// [`crate::proof::load_proof_from_slice`], and `public_inputs` to
/// [`crate::public_inputs::check_public_inputs`].
///
/// The public-input delta in the relation parameters is left at zero for the
/// caller to fill in.
// bb v6.1.0: honk_contract.hpp, generateTranscript; honk_zk_contract.hpp, generateTranscript
pub(crate) fn generate_transcript_from_slice(
    env: &Env,
    flavour: Flavour,
    proof_bytes: &[u8],
    public_inputs: &Bytes,
    vk_hash: &Fr,
    log_n: usize,
) -> Result<Transcript, VerifyError> {
    if !(1..=CONST_PROOF_SIZE_LOG_N).contains(&log_n) {
        return Err(VerifyError::ProofLength);
    }
    let rounds = &mut Rounds {
        env,
        buffer: [0u8; MAX_ROUND_WORDS * FIELD_ELEMENT_SIZE],
        unread: proof_bytes.as_chunks().0,
    };
    let rel_params =
        generate_relation_parameters_challenges(rounds, flavour, public_inputs, vk_hash)?;
    let alphas = generate_alpha_challenges(rounds)?;
    let gate_challenges = generate_gate_challenges(rounds, log_n)?;
    let libra_challenge = match flavour {
        Flavour::NonZk => None,
        Flavour::Zk => Some(generate_libra_challenge(rounds)?),
    };
    let sumcheck_u_challenges = generate_sumcheck_challenges(rounds, flavour, log_n)?;
    let rho = generate_rho_challenge(rounds, flavour)?;
    let gemini_r = generate_gemini_r_challenge(rounds, log_n)?;
    let shplonk_nu = generate_shplonk_nu_challenge(rounds, flavour, log_n)?;
    let shplonk_z = generate_shplonk_z_challenge(rounds)?;

    Ok(Transcript {
        rel_params,
        alphas,
        gate_challenges,
        libra_challenge,
        sumcheck_u_challenges,
        rho,
        gemini_r,
        shplonk_nu,
        shplonk_z,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::hash_to_fr;
    use crate::proof::load_proof_from_slice;
    use crate::test_support::{split_limbs, HarnessExt};
    use crate::types::{
        G1Point, Proof, ZkProof, BATCHED_RELATION_PARTIAL_LENGTH,
        ZK_BATCHED_RELATION_PARTIAL_LENGTH,
    };
    use ruint::aliases::U256;
    use std::collections::VecDeque;
    use ultrahonk_test_utils::{
        circuits, test_env, word_at, BbValues, Harness, Layout, Slot, WORD,
    };

    /// Challenges with the names they have in bb's reference file.
    type Challenges = Vec<(String, Word)>;

    /// Every challenge in the order it is derived.
    fn challenges(t: &Transcript, log_n: usize) -> Challenges {
        let mut out = Vec::new();
        let mut one = |name: &str, value: &Fr| out.push((name.to_owned(), value.to_bytes()));
        one("challenges.eta", &t.rel_params.eta);
        one("challenges.romLogupGamma", &t.rel_params.rom_logup_gamma);
        one("challenges.beta", &t.rel_params.beta);
        one("challenges.gamma", &t.rel_params.gamma);
        for (i, alpha) in t.alphas.iter().enumerate() {
            one(&format!("challenges.alphas[{i}]"), alpha);
        }
        for (i, challenge) in t.gate_challenges[..log_n].iter().enumerate() {
            one(&format!("challenges.gateChallenges[{i}]"), challenge);
        }
        if let Some(libra_challenge) = &t.libra_challenge {
            one("challenges.libraChallenge", libra_challenge);
        }
        for (i, challenge) in t.sumcheck_u_challenges[..log_n].iter().enumerate() {
            one(&format!("challenges.sumCheckUChallenges[{i}]"), challenge);
        }
        one("challenges.rho", &t.rho);
        one("challenges.geminiR", &t.gemini_r);
        one("challenges.shplonkNu", &t.shplonk_nu);
        one("challenges.shplonkZ", &t.shplonk_z);
        out
    }

    /// bb's value for a name [`challenges`] gives.
    fn expected(bb_values: &BbValues, name: &str) -> Word {
        match name.split_once('[') {
            Some((array, index)) => {
                let index: usize = index.trim_end_matches(']').parse().unwrap();
                bb_values.words(array)[index]
            }
            None => bb_values.word(name),
        }
    }

    /// Compares two challenge lists entry by entry and names the first that differs.
    fn assert_same_challenges(context: &str, ours: &Challenges, rederived: &Challenges) {
        assert_eq!(ours.len(), rederived.len(), "{context}: challenge count");
        for ((name, value), (rederived_name, rederived_value)) in ours.iter().zip(rederived) {
            assert_eq!(name, rederived_name, "{context}");
            assert!(
                value == rederived_value,
                "{context}: {name} differs\n  ours: 0x{}\n  re-derived: 0x{}",
                hex::encode(value),
                hex::encode(rederived_value)
            );
        }
    }

    /// A G1 point's `x` and `y`.
    fn coordinates(point: &[u8; 64]) -> [U256; 2] {
        [word_at(point, 0), word_at(point, 1)]
    }

    /// Builds a proof of either flavour whose every word is non-zero and
    /// distinct, for any supported circuit size.
    struct SyntheticProof<'a> {
        env: &'a Env,
        next_point: u64,
        next_scalar: u64,
        /// Words of the last point that later slots take.
        pending: VecDeque<Word>,
        bytes: Vec<u8>,
    }

    impl<'a> SyntheticProof<'a> {
        fn new(env: &'a Env) -> Self {
            Self {
                env,
                next_point: 0,
                next_scalar: 0,
                pending: VecDeque::new(),
                bytes: Vec::new(),
            }
        }

        fn next_point_bytes(&mut self) -> [u8; 64] {
            let generator = G1Point::generator(self.env);
            loop {
                self.next_point += 1;
                let scalar = Fr::from_u64(self.env, self.next_point);
                let point = self
                    .env
                    .crypto()
                    .bn254()
                    .g1_mul(generator.as_bn254(), &scalar.0)
                    .to_array();
                if coordinates(&point).iter().all(|&coordinate| {
                    let (lo, hi) = split_limbs(coordinate);
                    lo != U256::ZERO && hi != U256::ZERO
                }) {
                    return point;
                }
            }
        }

        /// Appends the next word of kind `slot`.
        fn push(&mut self, slot: Slot) {
            let word = match slot {
                Slot::Scalar => {
                    self.next_scalar += 1;
                    Fr::from_u64(self.env, self.next_scalar).to_bytes()
                }
                Slot::PointX => {
                    let [x, y] = coordinates(&self.next_point_bytes());
                    self.pending.push_back(y.to_be_bytes());
                    x.to_be_bytes()
                }
                Slot::LowLimb if self.pending.is_empty() => {
                    for coordinate in coordinates(&self.next_point_bytes()) {
                        let (lo, hi) = split_limbs(coordinate);
                        self.pending.extend([lo.to_be_bytes(), hi.to_be_bytes()]);
                    }
                    self.pending.pop_front().unwrap()
                }
                Slot::LowLimb | Slot::HighLimb | Slot::PointY => self.pending.pop_front().unwrap(),
            };
            self.bytes.extend_from_slice(&word);
        }
    }

    /// The words are written in the order of [`Layout::slots`].
    fn synthetic_proof(env: &Env, flavour: Flavour, log_n: usize) -> Vec<u8> {
        let mut proof = SyntheticProof::new(env);
        for slot in Layout::new(flavour.into(), log_n).slots() {
            proof.push(slot);
        }
        assert!(proof.pending.is_empty());

        assert_eq!(proof.bytes.len(), flavour.proof_bytes(log_n));
        let (words, rest) = proof.bytes.as_chunks::<WORD>();
        assert!(rest.is_empty());
        assert!(
            words.iter().all(|word| word.iter().any(|&b| b != 0)),
            "zero word at log_n {log_n}"
        );
        let mut unique = words.to_vec();
        unique.sort();
        unique.dedup();
        assert_eq!(unique.len(), words.len(), "duplicate word at log_n {log_n}");
        proof.bytes
    }

    fn hash(env: &Env, input: &[u8]) -> Fr {
        hash_to_fr(&Bytes::from_slice(env, input))
    }

    fn append_fr(out: &mut Vec<u8>, value: &Fr) {
        out.extend_from_slice(&value.to_bytes());
    }

    fn append_point(out: &mut Vec<u8>, point: &G1Point) {
        out.extend_from_slice(&point.to_bytes());
    }

    /// Derives the challenges directly from bb's transcript format, without
    /// using the verifier's transcript code, so synthetic proofs at sizes without
    /// reference values can be checked. A proof with ZK elements is re-derived as
    /// a ZK proof.
    fn rederive_challenges(
        env: &Env,
        proof: &Proof,
        public_inputs: &[u8],
        vk_hash: &Fr,
        log_n: usize,
    ) -> Challenges {
        let zk: Option<&ZkProof> = proof.zk.as_ref();
        let flavour = if zk.is_some() {
            Flavour::Zk
        } else {
            Flavour::NonZk
        };

        let mut input = Vec::new();
        append_fr(&mut input, vk_hash);
        input.extend_from_slice(public_inputs);
        for limb in &proof.pairing_point_object {
            append_fr(&mut input, limb);
        }
        if let Some(zk) = zk {
            append_point(&mut input, &zk.gemini_masking_poly);
        }
        for point in [&proof.w1, &proof.w2, &proof.w3] {
            append_point(&mut input, point);
        }
        let eta = hash(env, &input);
        let rom_logup_gamma = hash(env, &eta.to_bytes());

        let mut input = Vec::new();
        append_fr(&mut input, &rom_logup_gamma);
        for point in [
            &proof.lookup_read_counts,
            &proof.lookup_read_tags,
            &proof.w4,
        ] {
            append_point(&mut input, point);
        }
        let beta = hash(env, &input);
        let gamma = hash(env, &beta.to_bytes());

        let mut input = Vec::new();
        append_fr(&mut input, &gamma);
        for point in [&proof.lookup_inverses, &proof.z_perm] {
            append_point(&mut input, point);
        }
        let alpha = hash(env, &input);
        let mut alphas = Vec::with_capacity(NUMBER_OF_ALPHAS);
        alphas.push(alpha.clone());
        for i in 1..NUMBER_OF_ALPHAS {
            let next = &alphas[i - 1] * &alpha;
            alphas.push(next);
        }

        let mut gate_challenges = Vec::with_capacity(log_n);
        gate_challenges.push(hash(env, &alphas[0].to_bytes()));
        for i in 1..log_n {
            let next = &gate_challenges[i - 1] * &gate_challenges[i - 1];
            gate_challenges.push(next);
        }

        let libra_challenge = zk.map(|zk| {
            let mut input = Vec::new();
            append_fr(&mut input, &gate_challenges[0]);
            append_point(&mut input, &zk.libra_commitments[0]);
            append_fr(&mut input, &zk.libra_sum);
            hash(env, &input)
        });

        let mut sumcheck_u_challenges = Vec::with_capacity(log_n);
        let mut previous_challenge = libra_challenge
            .clone()
            .unwrap_or_else(|| gate_challenges[0].clone());
        for round in &proof.sumcheck_univariates[..log_n] {
            let mut input = Vec::new();
            append_fr(&mut input, &previous_challenge);
            for coefficient in &round[..flavour.batched_relation_partial_length()] {
                append_fr(&mut input, coefficient);
            }
            previous_challenge = hash(env, &input);
            sumcheck_u_challenges.push(previous_challenge.clone());
        }

        let mut input = Vec::new();
        append_fr(&mut input, &previous_challenge);
        if let Some(zk) = zk {
            append_fr(&mut input, &zk.gemini_masking_eval);
        }
        for evaluation in &proof.sumcheck_evaluations {
            append_fr(&mut input, evaluation);
        }
        if let Some(zk) = zk {
            append_fr(&mut input, &zk.libra_evaluation);
            append_point(&mut input, &zk.libra_commitments[1]);
            append_point(&mut input, &zk.libra_commitments[2]);
        }
        let rho = hash(env, &input);

        let mut input = Vec::new();
        append_fr(&mut input, &rho);
        for commitment in &proof.gemini_fold_comms[..log_n - 1] {
            append_point(&mut input, commitment);
        }
        let gemini_r = hash(env, &input);

        let mut input = Vec::new();
        append_fr(&mut input, &gemini_r);
        for evaluation in &proof.gemini_a_evaluations[..log_n] {
            append_fr(&mut input, evaluation);
        }
        if let Some(zk) = zk {
            for evaluation in &zk.libra_poly_evals {
                append_fr(&mut input, evaluation);
            }
        }
        let shplonk_nu = hash(env, &input);

        let mut input = Vec::new();
        append_fr(&mut input, &shplonk_nu);
        append_point(&mut input, &proof.shplonk_q);
        let shplonk_z = hash(env, &input);

        let mut out = vec![
            ("challenges.eta".to_owned(), eta.to_bytes()),
            (
                "challenges.romLogupGamma".to_owned(),
                rom_logup_gamma.to_bytes(),
            ),
            ("challenges.beta".to_owned(), beta.to_bytes()),
            ("challenges.gamma".to_owned(), gamma.to_bytes()),
        ];
        for (i, alpha) in alphas.iter().enumerate() {
            out.push((format!("challenges.alphas[{i}]"), alpha.to_bytes()));
        }
        for (i, challenge) in gate_challenges.iter().enumerate() {
            out.push((
                format!("challenges.gateChallenges[{i}]"),
                challenge.to_bytes(),
            ));
        }
        if let Some(libra_challenge) = &libra_challenge {
            out.push((
                "challenges.libraChallenge".to_owned(),
                libra_challenge.to_bytes(),
            ));
        }
        for (i, challenge) in sumcheck_u_challenges.iter().enumerate() {
            out.push((
                format!("challenges.sumCheckUChallenges[{i}]"),
                challenge.to_bytes(),
            ));
        }
        out.push(("challenges.rho".to_owned(), rho.to_bytes()));
        out.push(("challenges.geminiR".to_owned(), gemini_r.to_bytes()));
        out.push(("challenges.shplonkNu".to_owned(), shplonk_nu.to_bytes()));
        out.push(("challenges.shplonkZ".to_owned(), shplonk_z.to_bytes()));
        out
    }

    /// A wrong challenge shows only as a failed pairing check, so this names the first
    /// value that differs from bb's, in the order the values are derived.
    #[test]
    fn every_challenge_and_the_delta_equal_bbs() {
        let names = circuits();
        for (circuit, flavour) in names.iter().flat_map(|n| Flavour::all().map(|f| (n, f))) {
            let name = &format!("{circuit} {flavour:?}");
            let harness = Harness::of(circuit, flavour.into());
            let zk = flavour == Flavour::Zk;
            let log_n = harness.log_n();
            let t = harness.transcript();

            let ours = challenges(&t, log_n);
            assert_eq!(
                ours.len(),
                4 + NUMBER_OF_ALPHAS + 2 * log_n + 4 + usize::from(zk)
            );
            assert_eq!(t.libra_challenge.is_some(), zk);
            if let Some((challenge, value)) = ours.iter().find(|(challenge, value)| {
                *value != expected(&harness.fixture.bb_values, challenge)
            }) {
                panic!(
                    concat!(
                        "{}: {} is the first value that differs\n",
                        "  ours: 0x{}\n  bb's: 0x{}",
                    ),
                    name,
                    challenge,
                    hex::encode(value),
                    hex::encode(expected(&harness.fixture.bb_values, challenge))
                );
            }
            let rederived = rederive_challenges(
                &harness.env,
                &harness.proof(),
                &harness.fixture.public_inputs,
                &harness.vk_hash(),
                log_n,
            );
            assert_same_challenges(name, &ours, &rederived);

            let delta = harness
                .delta(
                    &harness.fixture.public_inputs,
                    &t.rel_params.beta,
                    &t.rel_params.gamma,
                )
                .unwrap();
            assert_eq!(
                hex::encode(delta.to_bytes()),
                hex::encode(harness.fixture.bb_values.word("publicInputsDelta")),
                "{name}: publicInputsDelta"
            );

            // The rounds a proof does not have leave their challenges at zero.
            let zero = Fr::zero(&harness.env);
            assert!(t.gate_challenges[log_n..].iter().all(|c| *c == zero));
            assert!(t.sumcheck_u_challenges[log_n..].iter().all(|c| *c == zero));
            assert_eq!(t.rel_params.public_inputs_delta, zero);
        }
    }

    /// Each element is hashed in the round bb hashes it in: a change to it moves
    /// that round's challenge and every later one, and leaves the earlier ones.
    #[test]
    fn a_changed_element_moves_the_challenges_from_its_round_on() {
        let harness = Harness::default(Flavour::NonZk.into());
        let log_n = harness.log_n();
        let env = &harness.env;
        let original = challenges(&harness.transcript(), log_n);
        let position = |name: &str| original.iter().position(|(n, _)| n == name).unwrap();
        let one = Fr::one(env);

        let mut changes: Vec<(&str, String, Challenges)> = Vec::new();
        let mut change = |what: &'static str, first: &str, t: Transcript| {
            changes.push((what, first.to_owned(), challenges(&t, log_n)));
        };

        let other_hash = harness.vk_hash() + &one;
        change(
            "the key's hash",
            "challenges.eta",
            harness.transcript_of(
                &harness.proof(),
                &harness.fixture.public_inputs,
                &other_hash,
            ),
        );
        let mut inputs = harness.fixture.public_inputs.clone();
        *inputs.last_mut().unwrap() ^= 1;
        change(
            "a public input",
            "challenges.eta",
            harness.transcript_of(&harness.proof(), &inputs, &harness.vk_hash()),
        );

        let with = |edit: &dyn Fn(&mut Proof)| {
            let mut proof = harness.proof();
            edit(&mut proof);
            harness.transcript_of(&proof, &harness.fixture.public_inputs, &harness.vk_hash())
        };
        let last = log_n - 1;
        change(
            "a pairing-point limb",
            "challenges.eta",
            with(&|p| {
                p.pairing_point_object[PAIRING_POINTS_SIZE - 1] =
                    &p.pairing_point_object[PAIRING_POINTS_SIZE - 1] + &one
            }),
        );
        change("w3", "challenges.eta", with(&|p| p.w3 = p.z_perm.clone()));
        change("w4", "challenges.beta", with(&|p| p.w4 = p.z_perm.clone()));
        change(
            "the lookup read tags",
            "challenges.beta",
            with(&|p| p.lookup_read_tags = p.z_perm.clone()),
        );
        change(
            "z_perm",
            "challenges.alphas[0]",
            with(&|p| p.z_perm = p.w1.clone()),
        );
        change(
            "the first coefficient of the first round",
            "challenges.sumCheckUChallenges[0]",
            with(&|p| p.sumcheck_univariates[0][0] = &p.sumcheck_univariates[0][0] + &one),
        );
        change(
            "the last coefficient of the last round",
            &format!("challenges.sumCheckUChallenges[{last}]"),
            with(&|p| {
                p.sumcheck_univariates[last][BATCHED_RELATION_PARTIAL_LENGTH - 1] =
                    &p.sumcheck_univariates[last][BATCHED_RELATION_PARTIAL_LENGTH - 1] + &one
            }),
        );
        change(
            "the last sumcheck evaluation",
            "challenges.rho",
            with(&|p| {
                p.sumcheck_evaluations[NUMBER_OF_ENTITIES - 1] =
                    &p.sumcheck_evaluations[NUMBER_OF_ENTITIES - 1] + &one
            }),
        );
        change(
            "the last fold commitment",
            "challenges.geminiR",
            with(&|p| p.gemini_fold_comms[last - 1] = p.w1.clone()),
        );
        change(
            "the last Gemini evaluation",
            "challenges.shplonkNu",
            with(&|p| p.gemini_a_evaluations[last] = &p.gemini_a_evaluations[last] + &one),
        );
        change(
            "the Shplonk quotient",
            "challenges.shplonkZ",
            with(&|p| p.shplonk_q = p.w1.clone()),
        );

        for (what, first, changed) in &changes {
            let first = position(first);
            for (i, ((name, before), (_, after))) in original.iter().zip(changed).enumerate() {
                assert_eq!(before != after, i >= first, "{what}: {name}");
            }
        }

        // The KZG quotient comes after the last challenge, so it is not hashed.
        let t = with(&|p| p.kzg_quotient = p.w1.clone());
        assert!(challenges(&t, log_n) == original, "the KZG quotient");
    }

    /// The elements only a ZK proof has are hashed in the rounds bb hashes them
    /// in. The rounds it shares with a non-ZK proof are covered by the test for
    /// that flavour.
    #[test]
    fn a_changed_zk_element_moves_the_challenges_from_its_round_on() {
        let harness = Harness::default(Flavour::Zk.into());
        let log_n = harness.log_n();
        let last = log_n - 1;
        let one = Fr::one(&harness.env);
        let original = challenges(&harness.transcript(), log_n);
        let position = |name: &str| original.iter().position(|(n, _)| n == name).unwrap();
        assert_eq!(
            position("challenges.libraChallenge") + 1,
            position("challenges.sumCheckUChallenges[0]")
        );

        let with = |edit: &dyn Fn(&mut Proof, &mut ZkProof)| {
            let mut proof = harness.proof();
            let mut zk = proof.zk.take().unwrap();
            edit(&mut proof, &mut zk);
            proof.zk = Some(zk);
            let t =
                harness.transcript_of(&proof, &harness.fixture.public_inputs, &harness.vk_hash());
            challenges(&t, log_n)
        };
        let last_u = format!("challenges.sumCheckUChallenges[{last}]");
        let changes: [(&str, &str, Challenges); 10] = [
            (
                "the Gemini masking commitment",
                "challenges.eta",
                with(&|p, zk| zk.gemini_masking_poly = p.w1.clone()),
            ),
            (
                "the first Libra commitment",
                "challenges.libraChallenge",
                with(&|p, zk| zk.libra_commitments[0] = p.w1.clone()),
            ),
            (
                "the Libra sum",
                "challenges.libraChallenge",
                with(&|_, zk| zk.libra_sum = &zk.libra_sum + &one),
            ),
            (
                "the ninth coefficient of the first round",
                "challenges.sumCheckUChallenges[0]",
                with(&|p, _| {
                    p.sumcheck_univariates[0][ZK_BATCHED_RELATION_PARTIAL_LENGTH - 1] =
                        &p.sumcheck_univariates[0][ZK_BATCHED_RELATION_PARTIAL_LENGTH - 1] + &one
                }),
            ),
            (
                "the ninth coefficient of the last round",
                &last_u,
                with(&|p, _| {
                    p.sumcheck_univariates[last][ZK_BATCHED_RELATION_PARTIAL_LENGTH - 1] =
                        &p.sumcheck_univariates[last][ZK_BATCHED_RELATION_PARTIAL_LENGTH - 1] + &one
                }),
            ),
            (
                "the Gemini masking evaluation",
                "challenges.rho",
                with(&|_, zk| zk.gemini_masking_eval = &zk.gemini_masking_eval + &one),
            ),
            (
                "the Libra evaluation",
                "challenges.rho",
                with(&|_, zk| zk.libra_evaluation = &zk.libra_evaluation + &one),
            ),
            (
                "the second Libra commitment",
                "challenges.rho",
                with(&|p, zk| zk.libra_commitments[1] = p.w1.clone()),
            ),
            (
                "the third Libra commitment",
                "challenges.rho",
                with(&|p, zk| zk.libra_commitments[2] = p.w1.clone()),
            ),
            (
                "the last Libra polynomial evaluation",
                "challenges.shplonkNu",
                with(&|_, zk| {
                    zk.libra_poly_evals[LIBRA_EVALUATIONS - 1] =
                        &zk.libra_poly_evals[LIBRA_EVALUATIONS - 1] + &one
                }),
            ),
        ];
        for (what, first, changed) in &changes {
            let first = position(first);
            for (i, ((name, before), (_, after))) in original.iter().zip(changed).enumerate() {
                assert_eq!(before != after, i >= first, "{what}: {name}");
            }
        }
    }

    /// The error for a proof slice, a zero key hash and no public inputs.
    fn rejection(flavour: Flavour, proof_bytes: &[u8], log_n: usize) -> Option<VerifyError> {
        let env = test_env();
        generate_transcript_from_slice(
            &env,
            flavour,
            proof_bytes,
            &Bytes::new(&env),
            &Fr::zero(&env),
            log_n,
        )
        .err()
    }

    #[test]
    fn a_log_n_outside_1_to_25_is_rejected() {
        for flavour in Flavour::all() {
            // Long enough that no size runs out of words.
            let proof = vec![0; flavour.proof_bytes(CONST_PROOF_SIZE_LOG_N + 1)];
            for log_n in [0, CONST_PROOF_SIZE_LOG_N + 1, usize::MAX] {
                assert_eq!(
                    rejection(flavour, &proof, log_n),
                    Some(VerifyError::ProofLength),
                    "{flavour:?}, log_n {log_n}"
                );
            }
        }
    }

    #[test]
    fn a_short_proof_slice_is_rejected() {
        for flavour in Flavour::all() {
            // All words but the KZG quotient.
            let hashed = flavour.proof_bytes(5) - 2 * WORD;
            for (len, expected) in [
                (hashed - WORD, Some(VerifyError::ProofLength)),
                (hashed - 1, Some(VerifyError::ProofLength)),
                (hashed, None),
                (hashed + 1, None),
            ] {
                assert_eq!(
                    rejection(flavour, &vec![0; len], 5),
                    expected,
                    "{flavour:?}, {len} bytes"
                );
            }
        }
    }

    #[test]
    fn a_transcript_is_derived_for_every_supported_size() {
        for flavour in Flavour::all() {
            for log_n in 1..=CONST_PROOF_SIZE_LOG_N {
                let env = test_env();
                let proof_bytes = synthetic_proof(&env, flavour, log_n);
                let proof = load_proof_from_slice(&env, flavour, log_n, &proof_bytes).unwrap();
                let mut public_inputs = Vec::new();
                for value in [17u64, 39, 71] {
                    public_inputs.extend_from_slice(&Fr::from_u64(&env, value).to_bytes());
                }
                let vk_hash = Fr::from_u64(&env, 0xbadc0de);
                let transcript = generate_transcript_from_slice(
                    &env,
                    flavour,
                    &proof_bytes,
                    &Bytes::from_slice(&env, &public_inputs),
                    &vk_hash,
                    log_n,
                )
                .unwrap();
                assert_eq!(transcript.libra_challenge.is_some(), flavour.is_zk());
                let ours = challenges(&transcript, log_n);
                let rederived = rederive_challenges(&env, &proof, &public_inputs, &vk_hash, log_n);
                assert_same_challenges(&format!("{flavour:?} log_n {log_n}"), &ours, &rederived);
                let zero = Fr::zero(&env);
                assert!(transcript.gate_challenges[log_n..]
                    .iter()
                    .all(|c| c == &zero));
                assert!(transcript.sumcheck_u_challenges[log_n..]
                    .iter()
                    .all(|c| c == &zero));
            }
        }
    }
}
