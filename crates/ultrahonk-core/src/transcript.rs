//! The Fiat–Shamir challenges of a proof, with Keccak-256 left to the caller.
//!
//! The verifier derives every challenge by hashing what the prover has sent up to that point
//! and reducing the digest modulo the scalar-field modulus. Each round after the first starts
//! its input with the challenge of the round before, which chains the rounds together. A proof
//! of a circuit with `log_n` sumcheck rounds takes `10 + log_n` hashes.
//!
//! A ZK proof goes through the same rounds. It has one more, for the Libra challenge, and three
//! of the others hash a few more elements: the Gemini masking commitment in round 0, a ninth
//! coefficient in every sumcheck round, and the Libra elements in the rounds of ρ and ν.
//!
//! The proof's elements enter the hashes in the order the proof holds them, so each round
//! hashes the previous challenge and the next run of the proof's own bytes. A scalar is 32
//! big-endian bytes and a point `x` followed by `y`, 64 bytes; the point at infinity is 64 zero
//! bytes, here as in bb.
//!
//! This module computes every byte that is hashed and every challenge; a [`Keccak`] that the
//! caller gives computes the digests.

use crate::field::Fr;
use crate::types::{
    RelationParameters, Transcript, BATCHED_RELATION_PARTIAL_LENGTH, CONST_PROOF_SIZE_LOG_N,
    FIELD_ELEMENT_SIZE, GROUP_ELEMENT_SIZE, LIBRA_EVALUATIONS, NUMBER_OF_ALPHAS,
    NUMBER_OF_ENTITIES, NUMBER_OF_ENTITIES_ZK, PAIRING_POINTS_SIZE,
    ZK_BATCHED_RELATION_PARTIAL_LENGTH,
};

/// Keccak-256, as the transcript calls it.
pub trait Keccak {
    /// The digest of `vk_hash`, then the circuit's public inputs as 32-byte words, then
    /// `tail`. The implementer holds the public inputs.
    fn hash_first(&mut self, vk_hash: &[u8; FIELD_ELEMENT_SIZE], tail: &[u8]) -> [u8; 32];

    /// The digest of `data`.
    fn hash(&mut self, data: &[u8]) -> [u8; 32];
}

/// Words in one point.
const POINT: usize = GROUP_ELEMENT_SIZE / FIELD_ELEMENT_SIZE;
/// Words in the longest hash input after round 0: the previous challenge and the Gemini fold
/// commitments of the largest circuit.
const MAX_ROUND_WORDS: usize = 1 + POINT * (CONST_PROOF_SIZE_LOG_N - 1);
/// Bytes of the round buffer. A named constant, so that Aeneas sees no array length
/// expression.
const ROUND_BYTES: usize = MAX_ROUND_WORDS * FIELD_ELEMENT_SIZE;
// The round of ρ in a ZK proof: the previous challenge, the evaluations, the Libra evaluation
// and two Libra commitments.
const _: () = assert!(MAX_ROUND_WORDS >= 1 + NUMBER_OF_ENTITIES_ZK + 1 + 2 * POINT);

/// The challenge a digest gives: the digest reduced modulo `r`.
fn to_challenge(digest: &[u8; 32]) -> Fr {
    Fr::from_array(digest)
}

/// The challenge of hashing the 32 bytes of `previous` alone.
fn rehash<K: Keccak>(keccak: &mut K, previous: &Fr) -> Fr {
    to_challenge(&keccak.hash(&previous.to_bytes()))
}

/// The proof's words not yet hashed. Every round hashes the next run of words, so the rounds
/// consume the proof front to back.
struct Words<'a>(&'a [u8]);

impl<'a> Words<'a> {
    /// The next `count` words. The caller must not read past the proof's end.
    #[inline(always)]
    fn take(&mut self, count: usize) -> &'a [u8] {
        let (head, tail) = self.0.split_at(count * FIELD_ELEMENT_SIZE);
        self.0 = tail;
        head
    }
}

/// The challenge of `previous_challenge` followed by `words`. The input is collected in one
/// buffer so that the caller hashes it once and not once per element.
#[inline(always)]
fn round_challenge<K: Keccak>(keccak: &mut K, previous_challenge: &Fr, words: &[u8]) -> Fr {
    let mut bytes = [0u8; ROUND_BYTES];
    let len = FIELD_ELEMENT_SIZE + words.len();
    bytes[..FIELD_ELEMENT_SIZE].copy_from_slice(&previous_challenge.to_bytes());
    bytes[FIELD_ELEMENT_SIZE..len].copy_from_slice(words);
    to_challenge(&keccak.hash(&bytes[..len]))
}

/// η and the ROM gamma, from the key hash, the public inputs, the pairing-point object, the
/// Gemini masking commitment of a ZK proof, w1, w2 and w3.
// bb v6.1.0: honk_contract.hpp, generateEtaChallenge; honk_zk_contract.hpp, generateEtaChallenge
fn generate_eta_challenge<K: Keccak>(
    keccak: &mut K,
    zk: bool,
    words: &mut Words,
    vk_hash: &Fr,
) -> (Fr, Fr) {
    let masking = if zk { POINT } else { 0 };
    let tail = words.take(PAIRING_POINTS_SIZE + masking + 3 * POINT);
    let eta = to_challenge(&keccak.hash_first(&vk_hash.to_bytes(), tail));
    let rom_logup_gamma = rehash(keccak, &eta);
    (eta, rom_logup_gamma)
}

/// The lookup read counts, the lookup read tags and w4.
// bb v6.1.0: honk_contract.hpp, generateBetaGammaChallenges; honk_zk_contract.hpp, generateBetaGammaChallenges
fn generate_beta_gamma_challenges<K: Keccak>(
    keccak: &mut K,
    words: &mut Words,
    previous: &Fr,
) -> (Fr, Fr) {
    let beta = round_challenge(keccak, previous, words.take(3 * POINT));
    let gamma = rehash(keccak, &beta);
    (beta, gamma)
}

/// η, the ROM gamma, β and γ. The public-input delta is left at zero; the caller computes it
/// from β and γ and stores it afterwards, as bb does.
// bb v6.1.0: honk_contract.hpp, generateRelationParametersChallenges; honk_zk_contract.hpp, generateRelationParametersChallenges
fn generate_relation_parameters_challenges<K: Keccak>(
    keccak: &mut K,
    zk: bool,
    words: &mut Words,
    vk_hash: &Fr,
) -> RelationParameters {
    let (eta, rom_logup_gamma) = generate_eta_challenge(keccak, zk, words, vk_hash);
    let (beta, gamma) = generate_beta_gamma_challenges(keccak, words, &rom_logup_gamma);
    RelationParameters {
        eta,
        rom_logup_gamma,
        beta,
        gamma,
        public_inputs_delta: Fr::ZERO,
    }
}

/// The lookup inverses and z_perm.
// bb v6.1.0: honk_contract.hpp, generateAlphaChallenges; honk_zk_contract.hpp, generateAlphaChallenges
fn generate_alpha_challenges<K: Keccak>(
    keccak: &mut K,
    words: &mut Words,
    previous_challenge: &Fr,
) -> [Fr; NUMBER_OF_ALPHAS] {
    let alpha = round_challenge(keccak, previous_challenge, words.take(2 * POINT));

    let mut alphas = Fr::zero_array::<NUMBER_OF_ALPHAS>();
    alphas[0] = alpha.clone();
    let mut i = 1;
    while i < NUMBER_OF_ALPHAS {
        alphas[i] = &alphas[i - 1] * &alpha;
        i += 1;
    }
    alphas
}

/// The first gate challenge seeds the next round; challenge `i` is its `2^i`-th power below
/// `log_n` and zero from there on.
// bb v6.1.0: honk_contract.hpp, generateGateChallenges; honk_zk_contract.hpp, generateGateChallenges
fn generate_gate_challenges<K: Keccak>(
    keccak: &mut K,
    previous_challenge: &Fr,
    log_n: usize,
) -> [Fr; CONST_PROOF_SIZE_LOG_N] {
    let mut gate_challenges = Fr::zero_array::<CONST_PROOF_SIZE_LOG_N>();
    gate_challenges[0] = rehash(keccak, previous_challenge);
    let mut i = 1;
    while i < log_n && i < CONST_PROOF_SIZE_LOG_N {
        gate_challenges[i] = &gate_challenges[i - 1] * &gate_challenges[i - 1];
        i += 1;
    }
    gate_challenges
}

/// The first Libra commitment and the Libra sum.
// bb v6.1.0: honk_zk_contract.hpp, generateLibraChallenge
fn generate_libra_challenge<K: Keccak>(
    keccak: &mut K,
    words: &mut Words,
    previous_challenge: &Fr,
) -> Fr {
    round_challenge(keccak, previous_challenge, words.take(POINT + 1))
}

/// One univariate of the flavour's batched relation length per round, for `log_n` rounds.
/// Also returns the last challenge, which seeds the round of ρ.
// bb v6.1.0: honk_contract.hpp, generateSumcheckChallenges; honk_zk_contract.hpp, generateSumcheckChallenges
fn generate_sumcheck_challenges<K: Keccak>(
    keccak: &mut K,
    zk: bool,
    words: &mut Words,
    mut previous_challenge: Fr,
    log_n: usize,
) -> ([Fr; CONST_PROOF_SIZE_LOG_N], Fr) {
    let length = if zk {
        ZK_BATCHED_RELATION_PARTIAL_LENGTH
    } else {
        BATCHED_RELATION_PARTIAL_LENGTH
    };
    let mut challenges = Fr::zero_array::<CONST_PROOF_SIZE_LOG_N>();
    let mut i = 0;
    while i < log_n && i < CONST_PROOF_SIZE_LOG_N {
        let univariate = words.take(length);
        previous_challenge = round_challenge(keccak, &previous_challenge, univariate);
        challenges[i] = previous_challenge.clone();
        i += 1;
    }
    (challenges, previous_challenge)
}

/// The evaluations, with the Gemini masking evaluation in front for a ZK proof, then the
/// Libra evaluation and the second and third Libra commitments.
// bb v6.1.0: honk_contract.hpp, generateRhoChallenge; honk_zk_contract.hpp, generateRhoChallenge
fn generate_rho_challenge<K: Keccak>(
    keccak: &mut K,
    zk: bool,
    words: &mut Words,
    previous_challenge: &Fr,
) -> Fr {
    let count = if zk {
        NUMBER_OF_ENTITIES_ZK + 1 + 2 * POINT
    } else {
        NUMBER_OF_ENTITIES
    };
    round_challenge(keccak, previous_challenge, words.take(count))
}

/// The `log_n - 1` fold commitments.
// bb v6.1.0: honk_contract.hpp, generateGeminiRChallenge; honk_zk_contract.hpp, generateGeminiRChallenge
fn generate_gemini_r_challenge<K: Keccak>(
    keccak: &mut K,
    words: &mut Words,
    previous_challenge: &Fr,
    log_n: usize,
) -> Fr {
    let round = words.take(POINT * log_n.saturating_sub(1));
    round_challenge(keccak, previous_challenge, round)
}

/// The `log_n` Gemini evaluations, then the Libra polynomial evaluations.
// bb v6.1.0: honk_contract.hpp, generateShplonkNuChallenge; honk_zk_contract.hpp, generateShplonkNuChallenge
fn generate_shplonk_nu_challenge<K: Keccak>(
    keccak: &mut K,
    zk: bool,
    words: &mut Words,
    previous_challenge: &Fr,
    log_n: usize,
) -> Fr {
    let libra = if zk { LIBRA_EVALUATIONS } else { 0 };
    round_challenge(keccak, previous_challenge, words.take(log_n + libra))
}

/// The Shplonk quotient.
// bb v6.1.0: honk_contract.hpp, generateShplonkZChallenge; honk_zk_contract.hpp, generateShplonkZChallenge
fn generate_shplonk_z_challenge<K: Keccak>(
    keccak: &mut K,
    words: &mut Words,
    previous_challenge: &Fr,
) -> Fr {
    round_challenge(keccak, previous_challenge, words.take(POINT))
}

/// Derives every challenge of a proof; `zk` is the flavour.
///
/// `proof` is the proof's bytes, of the length the flavour and `log_n` fix, with every scalar
/// below `r` and every point in the encoding the caller accepted; a round hashes these bytes as
/// they are. `log_n` is the key's `log_circuit_size`, in `1..=CONST_PROOF_SIZE_LOG_N`.
/// `vk_hash` is the hash of the key the proof is checked against.
///
/// The public-input delta in the relation parameters is left at zero for the caller to fill
/// in.
///
/// # Panics
///
/// When `proof` is shorter than the flavour and `log_n` fix.
// bb v6.1.0: honk_contract.hpp, generateTranscript; honk_zk_contract.hpp, generateTranscript
pub fn generate_transcript<K: Keccak>(
    keccak: &mut K,
    zk: bool,
    proof: &[u8],
    vk_hash: &Fr,
    log_n: usize,
) -> Transcript {
    let words = &mut Words(proof);
    let rel_params = generate_relation_parameters_challenges(keccak, zk, words, vk_hash);
    let alphas = generate_alpha_challenges(keccak, words, &rel_params.gamma);
    let gate_challenges = generate_gate_challenges(keccak, &alphas[0], log_n);
    let libra_challenge = if zk {
        Some(generate_libra_challenge(keccak, words, &gate_challenges[0]))
    } else {
        None
    };
    let before_sumcheck = match &libra_challenge {
        Some(challenge) => challenge.clone(),
        None => gate_challenges[0].clone(),
    };
    let (sumcheck_u_challenges, previous_challenge) =
        generate_sumcheck_challenges(keccak, zk, words, before_sumcheck, log_n);
    let rho = generate_rho_challenge(keccak, zk, words, &previous_challenge);
    let gemini_r = generate_gemini_r_challenge(keccak, words, &rho, log_n);
    let shplonk_nu = generate_shplonk_nu_challenge(keccak, zk, words, &gemini_r, log_n);
    let shplonk_z = generate_shplonk_z_challenge(keccak, words, &shplonk_nu);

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
