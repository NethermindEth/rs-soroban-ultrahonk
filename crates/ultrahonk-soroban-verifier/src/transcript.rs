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
pub fn generate_transcript(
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

    trace!("meta.vkHash = 0x{}", crate::debug::Hex(&vk_hash.to_bytes()));
    trace!(
        "challenges.eta = 0x{}",
        crate::debug::Hex(&rel_params.eta.to_bytes())
    );
    trace!(
        "challenges.romLogupGamma = 0x{}",
        crate::debug::Hex(&rel_params.rom_logup_gamma.to_bytes())
    );
    trace!(
        "challenges.beta = 0x{}",
        crate::debug::Hex(&rel_params.beta.to_bytes())
    );
    trace!(
        "challenges.gamma = 0x{}",
        crate::debug::Hex(&rel_params.gamma.to_bytes())
    );
    #[cfg(all(feature = "trace", feature = "std"))]
    {
        for (i, alpha) in alphas.iter().enumerate() {
            trace!(
                "challenges.alphas[{i}] = 0x{}",
                crate::debug::Hex(&alpha.to_bytes())
            );
        }
        for (i, gate) in gate_challenges.iter().take(log_n).enumerate() {
            trace!(
                "challenges.gateChallenges[{i}] = 0x{}",
                crate::debug::Hex(&gate.to_bytes())
            );
        }
        if let Some(libra_challenge) = &libra_challenge {
            trace!(
                "challenges.libraChallenge = 0x{}",
                crate::debug::Hex(&libra_challenge.to_bytes())
            );
        }
        for (i, u) in sumcheck_u_challenges.iter().take(log_n).enumerate() {
            trace!(
                "challenges.sumCheckUChallenges[{i}] = 0x{}",
                crate::debug::Hex(&u.to_bytes())
            );
        }
    }
    trace!("challenges.rho = 0x{}", crate::debug::Hex(&rho.to_bytes()));
    trace!(
        "challenges.geminiR = 0x{}",
        crate::debug::Hex(&gemini_r.to_bytes())
    );
    trace!(
        "challenges.shplonkNu = 0x{}",
        crate::debug::Hex(&shplonk_nu.to_bytes())
    );
    trace!(
        "challenges.shplonkZ = 0x{}",
        crate::debug::Hex(&shplonk_z.to_bytes())
    );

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
