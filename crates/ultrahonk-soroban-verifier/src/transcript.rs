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
//! round, and the Libra elements in the rounds of ρ and ν. Whether a proof
//! is a ZK one is read from [`Proof::zk`].
//!
//! A scalar enters a hash as its 32 big-endian bytes and a point as `x`
//! followed by `y`, 64 bytes. The point at infinity is 64 zero bytes, here as
//! in bb.

use crate::field::Fr;
use crate::flavour::Flavour;
use crate::hash::hash_to_fr;
use crate::trace;
use crate::types::{
    G1Point, Proof, RelationParameters, Transcript, CONST_PROOF_SIZE_LOG_N, FIELD_ELEMENT_SIZE,
    GROUP_ELEMENT_SIZE, NUMBER_OF_ALPHAS, NUMBER_OF_ENTITIES_ZK,
};
use soroban_sdk::{Bytes, Env};

/// Words in the longest hash input after round 0: the previous challenge and
/// the Gemini fold commitments of the largest circuit.
const MAX_ROUND_WORDS: usize = 1 + 2 * (CONST_PROOF_SIZE_LOG_N - 1);
// The round of ρ in a ZK proof: the previous challenge, the evaluations, the
// Libra evaluation and two Libra commitments.
const _: () = assert!(MAX_ROUND_WORDS >= 1 + NUMBER_OF_ENTITIES_ZK + 1 + 2 * 2);

/// The input of one hash, collected in guest memory so that the host is
/// called once to hash it and not once per element.
struct Round {
    bytes: [u8; MAX_ROUND_WORDS * FIELD_ELEMENT_SIZE],
    len: usize,
}

impl Round {
    fn new() -> Self {
        Self {
            bytes: [0u8; MAX_ROUND_WORDS * FIELD_ELEMENT_SIZE],
            len: 0,
        }
    }

    fn after(previous_challenge: &Fr) -> Self {
        let mut round = Self::new();
        round.fr(previous_challenge);
        round
    }

    // `fr`, `point` and `challenge` are inlined by force. Left to the compiler
    // they become calls once the ZK branches are added, which costs a non-ZK
    // proof about 0.7M wasm instructions.
    #[inline(always)]
    fn fr(&mut self, value: &Fr) {
        let end = self.len + FIELD_ELEMENT_SIZE;
        self.bytes[self.len..end].copy_from_slice(&value.to_bytes());
        self.len = end;
    }

    #[inline(always)]
    fn point(&mut self, point: &G1Point) {
        let end = self.len + GROUP_ELEMENT_SIZE;
        self.bytes[self.len..end].copy_from_slice(&point.to_bytes());
        self.len = end;
    }

    #[inline(always)]
    fn challenge(&self, env: &Env) -> Fr {
        hash_to_fr(&Bytes::from_slice(env, &self.bytes[..self.len]))
    }
}

/// `public_inputs` goes into the hash as it is. The caller has checked its
/// length against the key and that every input is below the scalar-field
/// modulus; bb makes the second check inside this function.
// bb v6.1.0: honk_contract.hpp, generateEtaChallenge; honk_zk_contract.hpp, generateEtaChallenge
fn generate_eta_challenge(
    env: &Env,
    proof: &Proof,
    public_inputs: &Bytes,
    vk_hash: &Fr,
) -> (Fr, Fr) {
    let mut tail = Round::new();
    for limb in &proof.pairing_point_object {
        tail.fr(limb);
    }
    if let Some(zk) = &proof.zk {
        tail.point(&zk.gemini_masking_poly);
    }
    for wire in [&proof.w1, &proof.w2, &proof.w3] {
        tail.point(wire);
    }

    let mut round0 = Bytes::from_array(env, &vk_hash.to_bytes());
    round0.append(public_inputs);
    round0.extend_from_slice(&tail.bytes[..tail.len]);

    let eta = hash_to_fr(&round0);
    let rom_logup_gamma = hash_to_fr(&Bytes::from_array(env, &eta.to_bytes()));
    (eta, rom_logup_gamma)
}

// bb v6.1.0: honk_contract.hpp, generateBetaGammaChallenges; honk_zk_contract.hpp, generateBetaGammaChallenges
fn generate_beta_gamma_challenges(env: &Env, previous_challenge: &Fr, proof: &Proof) -> (Fr, Fr) {
    let mut round = Round::after(previous_challenge);
    round.point(&proof.lookup_read_counts);
    round.point(&proof.lookup_read_tags);
    round.point(&proof.w4);
    let beta = round.challenge(env);
    let gamma = hash_to_fr(&Bytes::from_array(env, &beta.to_bytes()));
    (beta, gamma)
}

/// η, the ROM gamma, β and γ. The public-input delta is left at zero;
/// `verify` computes it from β and γ and stores it afterwards, as bb does.
// bb v6.1.0: honk_contract.hpp, generateRelationParametersChallenges; honk_zk_contract.hpp, generateRelationParametersChallenges
fn generate_relation_parameters_challenges(
    env: &Env,
    proof: &Proof,
    public_inputs: &Bytes,
    vk_hash: &Fr,
) -> RelationParameters {
    let (eta, rom_logup_gamma) = generate_eta_challenge(env, proof, public_inputs, vk_hash);
    let (beta, gamma) = generate_beta_gamma_challenges(env, &rom_logup_gamma, proof);
    RelationParameters {
        eta,
        rom_logup_gamma,
        beta,
        gamma,
        public_inputs_delta: Fr::zero(env),
    }
}

// bb v6.1.0: honk_contract.hpp, generateAlphaChallenges; honk_zk_contract.hpp, generateAlphaChallenges
fn generate_alpha_challenges(
    env: &Env,
    previous_challenge: &Fr,
    proof: &Proof,
) -> [Fr; NUMBER_OF_ALPHAS] {
    let mut round = Round::after(previous_challenge);
    round.point(&proof.lookup_inverses);
    round.point(&proof.z_perm);
    let alpha = round.challenge(env);

    let mut alphas = Fr::zero_array::<NUMBER_OF_ALPHAS>(env);
    alphas[0] = alpha.clone();
    for i in 1..NUMBER_OF_ALPHAS {
        alphas[i] = &alphas[i - 1] * &alpha;
    }
    alphas
}

/// The first gate challenge seeds the next sumcheck round.
// bb v6.1.0: honk_contract.hpp, generateGateChallenges; honk_zk_contract.hpp, generateGateChallenges
fn generate_gate_challenges(
    env: &Env,
    previous_challenge: &Fr,
    log_n: usize,
) -> [Fr; CONST_PROOF_SIZE_LOG_N] {
    let mut gate_challenges = Fr::zero_array::<CONST_PROOF_SIZE_LOG_N>(env);
    gate_challenges[0] = hash_to_fr(&Bytes::from_array(env, &previous_challenge.to_bytes()));
    for i in 1..log_n.min(CONST_PROOF_SIZE_LOG_N) {
        gate_challenges[i] = &gate_challenges[i - 1] * &gate_challenges[i - 1];
    }
    gate_challenges
}

// bb v6.1.0: honk_zk_contract.hpp, generateLibraChallenge
fn generate_libra_challenge(
    env: &Env,
    previous_challenge: &Fr,
    libra_commitment: &G1Point,
    libra_sum: &Fr,
) -> Fr {
    let mut round = Round::after(previous_challenge);
    round.point(libra_commitment);
    round.fr(libra_sum);
    round.challenge(env)
}

// bb v6.1.0: honk_contract.hpp, generateSumcheckChallenges; honk_zk_contract.hpp, generateSumcheckChallenges
fn generate_sumcheck_challenges(
    env: &Env,
    proof: &Proof,
    mut previous_challenge: Fr,
    log_n: usize,
) -> ([Fr; CONST_PROOF_SIZE_LOG_N], Fr) {
    let flavour = if proof.zk.is_some() {
        Flavour::Zk
    } else {
        Flavour::NonZk
    };
    let mut challenges = Fr::zero_array::<CONST_PROOF_SIZE_LOG_N>(env);
    for (challenge, univariate) in challenges
        .iter_mut()
        .zip(&proof.sumcheck_univariates)
        .take(log_n)
    {
        let mut round = Round::after(&previous_challenge);
        for value in univariate
            .iter()
            .take(flavour.batched_relation_partial_length())
        {
            round.fr(value);
        }
        previous_challenge = round.challenge(env);
        *challenge = previous_challenge.clone();
    }
    (challenges, previous_challenge)
}

// bb v6.1.0: honk_contract.hpp, generateRhoChallenge; honk_zk_contract.hpp, generateRhoChallenge
fn generate_rho_challenge(env: &Env, proof: &Proof, previous_challenge: &Fr) -> Fr {
    let mut round = Round::after(previous_challenge);
    if let Some(zk) = &proof.zk {
        round.fr(&zk.gemini_masking_eval);
    }
    for evaluation in &proof.sumcheck_evaluations {
        round.fr(evaluation);
    }
    if let Some(zk) = &proof.zk {
        round.fr(&zk.libra_evaluation);
        round.point(&zk.libra_commitments[1]);
        round.point(&zk.libra_commitments[2]);
    }
    round.challenge(env)
}

// bb v6.1.0: honk_contract.hpp, generateGeminiRChallenge; honk_zk_contract.hpp, generateGeminiRChallenge
fn generate_gemini_r_challenge(
    env: &Env,
    proof: &Proof,
    previous_challenge: &Fr,
    log_n: usize,
) -> Fr {
    let mut round = Round::after(previous_challenge);
    for commitment in proof.gemini_fold_comms.iter().take(log_n.saturating_sub(1)) {
        round.point(commitment);
    }
    round.challenge(env)
}

// bb v6.1.0: honk_contract.hpp, generateShplonkNuChallenge; honk_zk_contract.hpp, generateShplonkNuChallenge
fn generate_shplonk_nu_challenge(
    env: &Env,
    proof: &Proof,
    previous_challenge: &Fr,
    log_n: usize,
) -> Fr {
    let mut round = Round::after(previous_challenge);
    for evaluation in proof.gemini_a_evaluations.iter().take(log_n) {
        round.fr(evaluation);
    }
    if let Some(zk) = &proof.zk {
        for evaluation in &zk.libra_poly_evals {
            round.fr(evaluation);
        }
    }
    round.challenge(env)
}

// bb v6.1.0: honk_contract.hpp, generateShplonkZChallenge; honk_zk_contract.hpp, generateShplonkZChallenge
fn generate_shplonk_z_challenge(env: &Env, proof: &Proof, previous_challenge: &Fr) -> Fr {
    let mut round = Round::after(previous_challenge);
    round.point(&proof.shplonk_q);
    round.challenge(env)
}

/// Derives every challenge of a proof of either flavour.
///
/// `vk_hash` is the hash of the key the proof is checked against and `log_n`
/// the key's `log_circuit_size`. `public_inputs` holds the circuit's public
/// inputs as 32-byte words, without the pairing-point object, which is taken
/// from the proof. The caller must have checked that there are as many
/// inputs as the key says and that each is below the scalar-field modulus;
/// [`crate::public_inputs::check_public_inputs`] does both.
///
/// The public-input delta in the relation parameters is left at zero for the
/// caller to fill in.
// bb v6.1.0: honk_contract.hpp, generateTranscript; honk_zk_contract.hpp, generateTranscript
pub(crate) fn generate_transcript(
    env: &Env,
    proof: &Proof,
    public_inputs: &Bytes,
    vk_hash: &Fr,
    log_n: usize,
) -> Transcript {
    let rel_params = generate_relation_parameters_challenges(env, proof, public_inputs, vk_hash);
    let alphas = generate_alpha_challenges(env, &rel_params.gamma, proof);
    let gate_challenges = generate_gate_challenges(env, &alphas[0], log_n);
    let libra_challenge = proof.zk.as_ref().map(|zk| {
        generate_libra_challenge(
            env,
            &gate_challenges[0],
            &zk.libra_commitments[0],
            &zk.libra_sum,
        )
    });
    let before_sumcheck = libra_challenge.as_ref().unwrap_or(&gate_challenges[0]);
    let (sumcheck_u_challenges, previous_challenge) =
        generate_sumcheck_challenges(env, proof, before_sumcheck.clone(), log_n);
    let rho = generate_rho_challenge(env, proof, &previous_challenge);
    let gemini_r = generate_gemini_r_challenge(env, proof, &rho, log_n);
    let shplonk_nu = generate_shplonk_nu_challenge(env, proof, &gemini_r, log_n);
    let shplonk_z = generate_shplonk_z_challenge(env, proof, &shplonk_nu);

    trace!("===== TRANSCRIPT PARAMETERS =====");
    trace!("vk_hash = 0x{}", crate::debug::Hex(&vk_hash.to_bytes()));
    trace!("eta = 0x{}", crate::debug::Hex(&rel_params.eta.to_bytes()));
    trace!(
        "rom_logup_gamma = 0x{}",
        crate::debug::Hex(&rel_params.rom_logup_gamma.to_bytes())
    );
    trace!(
        "beta = 0x{}",
        crate::debug::Hex(&rel_params.beta.to_bytes())
    );
    trace!(
        "gamma = 0x{}",
        crate::debug::Hex(&rel_params.gamma.to_bytes())
    );
    #[cfg(all(feature = "trace", feature = "std"))]
    if let Some(libra_challenge) = &libra_challenge {
        trace!(
            "libra_challenge = 0x{}",
            crate::debug::Hex(&libra_challenge.to_bytes())
        );
    }
    trace!("rho = 0x{}", crate::debug::Hex(&rho.to_bytes()));
    trace!("gemini_r = 0x{}", crate::debug::Hex(&gemini_r.to_bytes()));
    trace!(
        "shplonk_nu = 0x{}",
        crate::debug::Hex(&shplonk_nu.to_bytes())
    );
    trace!("shplonk_z = 0x{}", crate::debug::Hex(&shplonk_z.to_bytes()));
    trace!("=================================");

    Transcript {
        rel_params,
        alphas,
        gate_challenges,
        libra_challenge,
        sumcheck_u_challenges,
        rho,
        gemini_r,
        shplonk_nu,
        shplonk_z,
    }
}

#[cfg(test)]
pub(crate) mod tests {
    extern crate std;

    use super::*;
    use crate::proof::load_proof;
    use crate::public_inputs::compute_public_input_delta;
    use crate::types::{
        ZkProof, BATCHED_RELATION_PARTIAL_LENGTH, LIBRA_EVALUATIONS, NUMBER_OF_ENTITIES,
        PAIRING_POINTS_SIZE,
    };
    use crate::{UltraHonkVerifier, VerifyError};
    use ruint::aliases::U256;
    use std::{borrow::ToOwned, format, string::String, vec, vec::Vec};
    use ultrahonk_test_utils::{circuits, test_env, word_at, Fixture, Reference, WORD};

    pub(crate) const FLAVOURS: [Flavour; 2] = [Flavour::NonZk, Flavour::Zk];

    /// A circuit's proof of one flavour with a verifier built from its key.
    pub(crate) struct Case {
        pub(crate) env: Env,
        pub(crate) public_inputs: Vec<u8>,
        pub(crate) reference: Reference,
        pub(crate) verifier: UltraHonkVerifier,
        log_n: usize,
        proof: Proof,
    }

    impl Case {
        pub(crate) fn of(name: &str, flavour: Flavour) -> Self {
            let env = test_env();
            let fixture = Fixture::load(name, flavour.into());
            let verifier =
                UltraHonkVerifier::new(&env, flavour, &Bytes::from_slice(&env, &fixture.vk))
                    .unwrap();
            let log_n = verifier.vk().log_circuit_size as usize;
            let proof = load_proof(
                &env,
                flavour,
                log_n,
                &Bytes::from_slice(&env, &fixture.proof),
            )
            .unwrap();
            Self {
                env,
                public_inputs: fixture.public_inputs,
                reference: fixture.reference,
                verifier,
                log_n,
                proof,
            }
        }

        pub(crate) fn simple_circuit() -> Self {
            Self::of("simple_circuit", Flavour::NonZk)
        }

        pub(crate) fn bytes(&self, bytes: &[u8]) -> Bytes {
            Bytes::from_slice(&self.env, bytes)
        }

        fn transcript_of(&self, proof: &Proof, public_inputs: &[u8], vk_hash: &Fr) -> Transcript {
            generate_transcript(
                &self.env,
                proof,
                &self.bytes(public_inputs),
                vk_hash,
                self.log_n,
            )
        }

        pub(crate) fn transcript(&self) -> Transcript {
            self.transcript_of(&self.proof, &self.public_inputs, self.verifier.vk_hash())
        }

        pub(crate) fn delta(
            &self,
            public_inputs: &[u8],
            beta: &Fr,
            gamma: &Fr,
        ) -> Result<Fr, VerifyError> {
            compute_public_input_delta(
                &self.env,
                &self.bytes(public_inputs),
                &self.proof.pairing_point_object,
                beta,
                gamma,
                self.verifier.vk().pub_inputs_offset,
            )
        }
    }

    /// Challenges with the names they have in bb's reference file.
    type Challenges = Vec<(String, [u8; 32])>;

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
    fn expected(reference: &Reference, name: &str) -> [u8; 32] {
        match name.split_once('[') {
            Some((array, index)) => {
                let index: usize = index.trim_end_matches(']').parse().unwrap();
                reference.words(array)[index]
            }
            None => reference.word(name),
        }
    }

    pub(crate) fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    /// Compares two challenge lists entry by entry and names the first that differs.
    fn assert_same_challenges(context: &str, ours: &Challenges, rederived: &Challenges) {
        assert_eq!(ours.len(), rederived.len(), "{context}: challenge count");
        for ((name, value), (rederived_name, rederived_value)) in ours.iter().zip(rederived) {
            assert_eq!(name, rederived_name, "{context}");
            assert!(
                value == rederived_value,
                "{context}: {name} differs\n  ours: 0x{}\n  re-derived: 0x{}",
                hex(value),
                hex(rederived_value)
            );
        }
    }

    /// A G1 point's `x` and `y`.
    fn coordinates(point: &[u8; 64]) -> [U256; 2] {
        [word_at(point, 0), word_at(point, 1)]
    }

    /// A coordinate's low 136-bit limb and high limb, as bb's pairing-point object holds it.
    fn split_limbs(coordinate: U256) -> (U256, U256) {
        (
            coordinate & ((U256::ONE << 136) - U256::ONE),
            coordinate >> 136,
        )
    }

    /// Builds a proof of either flavour whose every word is non-zero and
    /// distinct, for any supported circuit size.
    struct SyntheticProof<'a> {
        env: &'a Env,
        next_point: u64,
        next_scalar: u64,
        bytes: Vec<u8>,
    }

    impl<'a> SyntheticProof<'a> {
        fn new(env: &'a Env) -> Self {
            Self {
                env,
                next_point: 0,
                next_scalar: 0,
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

        fn pairing_point(&mut self) {
            let point = self.next_point_bytes();
            for coordinate in coordinates(&point) {
                let (lo, hi) = split_limbs(coordinate);
                self.bytes.extend(lo.to_be_bytes::<WORD>());
                self.bytes.extend(hi.to_be_bytes::<WORD>());
            }
        }

        fn point(&mut self) {
            let point = self.next_point_bytes();
            self.bytes.extend_from_slice(&point);
        }

        fn scalar(&mut self) {
            self.next_scalar += 1;
            let scalar = Fr::from_u64(self.env, self.next_scalar);
            self.bytes.extend_from_slice(&scalar.to_bytes());
        }
    }

    /// The elements are written in the order `load_proof` reads them.
    fn synthetic_proof(env: &Env, flavour: Flavour, log_n: usize) -> Vec<u8> {
        let zk = flavour.is_zk();
        let mut proof = SyntheticProof::new(env);
        proof.pairing_point();
        proof.pairing_point();
        if zk {
            // The Gemini masking commitment.
            proof.point();
        }
        for _ in 0..8 {
            proof.point();
        }
        if zk {
            // The first Libra commitment and the Libra sum.
            proof.point();
            proof.scalar();
        }
        for _ in 0..log_n * flavour.batched_relation_partial_length() {
            proof.scalar();
        }
        if zk {
            // The Gemini masking evaluation.
            proof.scalar();
        }
        for _ in 0..NUMBER_OF_ENTITIES {
            proof.scalar();
        }
        if zk {
            // The Libra evaluation and the second and third Libra commitments.
            proof.scalar();
            proof.point();
            proof.point();
        }
        for _ in 0..log_n - 1 {
            proof.point();
        }
        for _ in 0..log_n {
            proof.scalar();
        }
        if zk {
            for _ in 0..LIBRA_EVALUATIONS {
                proof.scalar();
            }
        }
        proof.point();
        proof.point();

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

    fn hash_to_fr_for_test(env: &Env, input: &[u8]) -> Fr {
        let digest = env
            .crypto()
            .keccak256(&Bytes::from_slice(env, input))
            .to_bytes()
            .to_array();
        Fr::from_array(env, &digest)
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
        let eta = hash_to_fr_for_test(env, &input);
        let rom_logup_gamma = hash_to_fr_for_test(env, &eta.to_bytes());

        let mut input = Vec::new();
        append_fr(&mut input, &rom_logup_gamma);
        for point in [
            &proof.lookup_read_counts,
            &proof.lookup_read_tags,
            &proof.w4,
        ] {
            append_point(&mut input, point);
        }
        let beta = hash_to_fr_for_test(env, &input);
        let gamma = hash_to_fr_for_test(env, &beta.to_bytes());

        let mut input = Vec::new();
        append_fr(&mut input, &gamma);
        for point in [&proof.lookup_inverses, &proof.z_perm] {
            append_point(&mut input, point);
        }
        let alpha = hash_to_fr_for_test(env, &input);
        let mut alphas = Vec::with_capacity(NUMBER_OF_ALPHAS);
        alphas.push(alpha.clone());
        for i in 1..NUMBER_OF_ALPHAS {
            let next = &alphas[i - 1] * &alpha;
            alphas.push(next);
        }

        let mut gate_challenges = Vec::with_capacity(log_n);
        gate_challenges.push(hash_to_fr_for_test(env, &alphas[0].to_bytes()));
        for i in 1..log_n {
            let next = &gate_challenges[i - 1] * &gate_challenges[i - 1];
            gate_challenges.push(next);
        }

        let libra_challenge = zk.map(|zk| {
            let mut input = Vec::new();
            append_fr(&mut input, &gate_challenges[0]);
            append_point(&mut input, &zk.libra_commitments[0]);
            append_fr(&mut input, &zk.libra_sum);
            hash_to_fr_for_test(env, &input)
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
            previous_challenge = hash_to_fr_for_test(env, &input);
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
        let rho = hash_to_fr_for_test(env, &input);

        let mut input = Vec::new();
        append_fr(&mut input, &rho);
        for commitment in &proof.gemini_fold_comms[..log_n - 1] {
            append_point(&mut input, commitment);
        }
        let gemini_r = hash_to_fr_for_test(env, &input);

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
        let shplonk_nu = hash_to_fr_for_test(env, &input);

        let mut input = Vec::new();
        append_fr(&mut input, &shplonk_nu);
        append_point(&mut input, &proof.shplonk_q);
        let shplonk_z = hash_to_fr_for_test(env, &input);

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
        assert!(names.len() >= 9);
        for (circuit, flavour) in names.iter().flat_map(|n| FLAVOURS.map(|f| (n, f))) {
            let name = &format!("{circuit} {flavour:?}");
            let case = Case::of(circuit, flavour);
            let zk = flavour == Flavour::Zk;
            let log_n = case.log_n;
            let t = case.transcript();

            let ours = challenges(&t, log_n);
            assert_eq!(
                ours.len(),
                4 + NUMBER_OF_ALPHAS + 2 * log_n + 4 + usize::from(zk)
            );
            assert_eq!(t.libra_challenge.is_some(), zk);
            assert_eq!(case.reference.has("challenges.libraChallenge"), zk);
            for array in ["gateChallenges", "sumCheckUChallenges"] {
                let length = case.reference.words(&format!("challenges.{array}")).len();
                assert_eq!(length, log_n, "{name}: {array}");
            }
            if let Some((challenge, value)) = ours
                .iter()
                .find(|(challenge, value)| *value != expected(&case.reference, challenge))
            {
                panic!(
                    concat!(
                        "{}: {} is the first value that differs\n",
                        "  ours: 0x{}\n  bb's: 0x{}",
                    ),
                    name,
                    challenge,
                    hex(value),
                    hex(&expected(&case.reference, challenge))
                );
            }
            let rederived = rederive_challenges(
                &case.env,
                &case.proof,
                &case.public_inputs,
                case.verifier.vk_hash(),
                log_n,
            );
            assert_same_challenges(name, &ours, &rederived);

            let delta = case
                .delta(&case.public_inputs, &t.rel_params.beta, &t.rel_params.gamma)
                .unwrap();
            assert_eq!(
                hex(&delta.to_bytes()),
                hex(&case.reference.word("publicInputsDelta")),
                "{name}: publicInputsDelta"
            );

            // The rounds a proof does not have leave their challenges at zero.
            let zero = Fr::zero(&case.env);
            assert!(t.gate_challenges[log_n..].iter().all(|c| *c == zero));
            assert!(t.sumcheck_u_challenges[log_n..].iter().all(|c| *c == zero));
            assert_eq!(t.rel_params.public_inputs_delta, zero);
        }
    }

    /// Each element is hashed in the round bb hashes it in: a change to it moves
    /// that round's challenge and every later one, and leaves the earlier ones.
    #[test]
    fn a_changed_element_moves_the_challenges_from_its_round_on() {
        let case = Case::simple_circuit();
        let log_n = case.log_n;
        let env = &case.env;
        let original = challenges(&case.transcript(), log_n);
        let position = |name: &str| original.iter().position(|(n, _)| n == name).unwrap();
        let one = Fr::one(env);

        let mut changes: Vec<(&str, String, Challenges)> = Vec::new();
        let mut change = |what: &'static str, first: &str, t: Transcript| {
            changes.push((what, first.to_owned(), challenges(&t, log_n)));
        };

        let other_hash = case.verifier.vk_hash() + &one;
        change(
            "the key's hash",
            "challenges.eta",
            case.transcript_of(&case.proof, &case.public_inputs, &other_hash),
        );
        let mut inputs = case.public_inputs.clone();
        *inputs.last_mut().unwrap() ^= 1;
        change(
            "a public input",
            "challenges.eta",
            case.transcript_of(&case.proof, &inputs, case.verifier.vk_hash()),
        );

        let with = |edit: &dyn Fn(&mut Proof)| {
            let mut proof = case.proof.clone();
            edit(&mut proof);
            case.transcript_of(&proof, &case.public_inputs, case.verifier.vk_hash())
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

        // What a proof does not use is not hashed: the ninth coefficient of a
        // round, the rounds and folds past `log_n`, and the KZG quotient, which
        // comes after the last challenge.
        for (what, t) in [
            (
                "a ninth coefficient",
                with(&|p| p.sumcheck_univariates[0][BATCHED_RELATION_PARTIAL_LENGTH] = one.clone()),
            ),
            (
                "a round past log_n",
                with(&|p| p.sumcheck_univariates[log_n][0] = one.clone()),
            ),
            (
                "a fold past log_n",
                with(&|p| p.gemini_fold_comms[log_n - 1] = p.w1.clone()),
            ),
            (
                "a Gemini evaluation past log_n",
                with(&|p| p.gemini_a_evaluations[log_n] = one.clone()),
            ),
            ("the KZG quotient", with(&|p| p.kzg_quotient = p.w1.clone())),
        ] {
            assert!(challenges(&t, log_n) == original, "{what}");
        }
    }

    /// The elements only a ZK proof has are hashed in the rounds bb hashes them
    /// in. The rounds it shares with a non-ZK proof are covered by the test for
    /// that flavour.
    #[test]
    fn a_changed_zk_element_moves_the_challenges_from_its_round_on() {
        let case = Case::of("simple_circuit", Flavour::Zk);
        let log_n = case.log_n;
        let last = log_n - 1;
        let one = Fr::one(&case.env);
        let original = challenges(&case.transcript(), log_n);
        let position = |name: &str| original.iter().position(|(n, _)| n == name).unwrap();
        assert_eq!(
            position("challenges.libraChallenge") + 1,
            position("challenges.sumCheckUChallenges[0]")
        );

        let with = |edit: &dyn Fn(&mut Proof, &mut ZkProof)| {
            let mut proof = case.proof.clone();
            let mut zk = proof.zk.take().unwrap();
            edit(&mut proof, &mut zk);
            proof.zk = Some(zk);
            let t = case.transcript_of(&proof, &case.public_inputs, case.verifier.vk_hash());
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
                with(&|p, _| p.sumcheck_univariates[0][8] = &p.sumcheck_univariates[0][8] + &one),
            ),
            (
                "the ninth coefficient of the last round",
                &last_u,
                with(&|p, _| {
                    p.sumcheck_univariates[last][8] = &p.sumcheck_univariates[last][8] + &one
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
                with(&|_, zk| zk.libra_poly_evals[3] = &zk.libra_poly_evals[3] + &one),
            ),
        ];
        for (what, first, changed) in &changes {
            let first = position(first);
            for (i, ((name, before), (_, after))) in original.iter().zip(changed).enumerate() {
                assert_eq!(before != after, i >= first, "{what}: {name}");
            }
        }
    }

    #[test]
    fn a_transcript_is_derived_for_every_supported_size() {
        for flavour in FLAVOURS {
            for log_n in 1..=CONST_PROOF_SIZE_LOG_N {
                let env = test_env();
                let proof_bytes = synthetic_proof(&env, flavour, log_n);
                let proof =
                    load_proof(&env, flavour, log_n, &Bytes::from_slice(&env, &proof_bytes))
                        .unwrap();
                let mut public_inputs = Vec::new();
                for value in [17u64, 39, 71] {
                    public_inputs.extend_from_slice(&Fr::from_u64(&env, value).to_bytes());
                }
                let vk_hash = Fr::from_u64(&env, 0xbadc0de);
                let transcript = generate_transcript(
                    &env,
                    &proof,
                    &Bytes::from_slice(&env, &public_inputs),
                    &vk_hash,
                    log_n,
                );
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
