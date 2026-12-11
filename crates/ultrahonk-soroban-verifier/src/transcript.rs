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
//!
//! Each function below is one of bb's and keeps its inputs in bb's order, so
//! the two can be read side by side.

use crate::field::Fr;
use crate::hash::hash32;
use crate::trace;
use crate::types::{
    G1Point, Proof, RelationParameters, Transcript, BATCHED_RELATION_PARTIAL_LENGTH,
    CONST_PROOF_SIZE_LOG_N, FIELD_ELEMENT_SIZE, GROUP_ELEMENT_SIZE, NUMBER_OF_ALPHAS,
    NUMBER_OF_ENTITIES_ZK, PAIRING_POINTS_SIZE, ZK_BATCHED_RELATION_PARTIAL_LENGTH,
};
use soroban_sdk::{crypto::bn254::Bn254Fr, Bytes, Env};

/// Words in the longest hash input after round 0: the previous challenge and
/// the Gemini fold commitments of the largest circuit.
const MAX_ROUND_WORDS: usize = 1 + 2 * (CONST_PROOF_SIZE_LOG_N - 1);
// The round of ρ in a ZK proof: the previous challenge, the evaluations, the
// Libra evaluation and two Libra commitments.
const _: () = assert!(MAX_ROUND_WORDS >= 1 + NUMBER_OF_ENTITIES_ZK + 1 + 2 * 2);

/// Keccak-256 of `bytes`, reduced modulo the scalar-field modulus.
///
/// About four digests in five are at or above the modulus, so the reduction
/// is the usual case. `Bn254Fr::from_bytes` performs it.
/// bb writes this step inline in every challenge function, as
/// `FrLib.from(uint256(keccak256(...)) % P)`.
// bb v6.1.0: honk_contract.hpp, TranscriptLib; honk_zk_contract.hpp, ZKTranscriptLib
fn hash_to_fr(bytes: &Bytes) -> Fr {
    Fr(Bn254Fr::from_bytes(hash32(bytes)))
}

/// The input of one hash, collected in guest memory so that the host is
/// called once to hash it and not once per element.
struct Round {
    bytes: [u8; MAX_ROUND_WORDS * FIELD_ELEMENT_SIZE],
    len: usize,
}

impl Round {
    /// Starts the input with the challenge of the round before.
    fn after(previous_challenge: &Fr) -> Self {
        let mut round = Self {
            bytes: [0u8; MAX_ROUND_WORDS * FIELD_ELEMENT_SIZE],
            len: 0,
        };
        round.fr(previous_challenge);
        round
    }

    fn fr(&mut self, value: &Fr) {
        let end = self.len + FIELD_ELEMENT_SIZE;
        self.bytes[self.len..end].copy_from_slice(&value.to_bytes());
        self.len = end;
    }

    fn point(&mut self, point: &G1Point) {
        let end = self.len + GROUP_ELEMENT_SIZE;
        self.bytes[self.len..end].copy_from_slice(&point.to_bytes());
        self.len = end;
    }

    fn challenge(&self, env: &Env) -> Fr {
        hash_to_fr(&Bytes::from_slice(env, &self.bytes[..self.len]))
    }
}

/// Round 0: η from the key's hash, the public inputs, the pairing-point
/// object and the first three wire commitments, then the ROM gamma from η
/// alone. The ROM gamma is the challenge the next round starts from. In a ZK
/// proof the Gemini masking commitment is hashed in front of the wires.
///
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
    // The limbs, the masking commitment of a ZK proof, and three wires.
    let mut tail = [0u8; PAIRING_POINTS_SIZE * FIELD_ELEMENT_SIZE + 4 * GROUP_ELEMENT_SIZE];
    let mut len = 0;
    for limb in &proof.pairing_point_object {
        tail[len..len + FIELD_ELEMENT_SIZE].copy_from_slice(&limb.to_bytes());
        len += FIELD_ELEMENT_SIZE;
    }
    let masking = proof.zk.as_ref().map(|zk| &zk.gemini_masking_poly);
    for point in masking.into_iter().chain([&proof.w1, &proof.w2, &proof.w3]) {
        tail[len..len + GROUP_ELEMENT_SIZE].copy_from_slice(&point.to_bytes());
        len += GROUP_ELEMENT_SIZE;
    }

    let mut round0 = Bytes::from_array(env, &vk_hash.to_bytes());
    round0.append(public_inputs);
    round0.extend_from_slice(&tail[..len]);

    let eta = hash_to_fr(&round0);
    let rom_logup_gamma = hash_to_fr(&Bytes::from_array(env, &eta.to_bytes()));
    (eta, rom_logup_gamma)
}

/// Round 1: β from the lookup read counts, the read tags and the fourth wire,
/// then γ from β alone. γ is the challenge the next round starts from.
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

/// α from the lookup inverses and the permutation grand product, and its
/// powers `α, α², …, α³⁰`, which batch the subrelations.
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

/// The gate challenges: one hash of the previous challenge, then each entry
/// the square of the one before, for `log_n` entries. The rest stays zero.
/// The next round starts from the first entry, not from the last square.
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

/// The Libra challenge of a ZK proof, from the first Libra commitment and the
/// Libra sum.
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

/// One challenge per sumcheck round, from the challenge before it and the
/// round's univariate, which has eight coefficients and nine in a ZK proof. The rest of the array stays zero. Returns the
/// challenges and the last of them, which the next round starts from.
// bb v6.1.0: honk_contract.hpp, generateSumcheckChallenges; honk_zk_contract.hpp, generateSumcheckChallenges
fn generate_sumcheck_challenges(
    env: &Env,
    proof: &Proof,
    previous_challenge: Fr,
    log_n: usize,
) -> ([Fr; CONST_PROOF_SIZE_LOG_N], Fr) {
    let coefficients = if proof.zk.is_some() {
        ZK_BATCHED_RELATION_PARTIAL_LENGTH
    } else {
        BATCHED_RELATION_PARTIAL_LENGTH
    };
    let mut previous_challenge = previous_challenge;
    let mut challenges = Fr::zero_array::<CONST_PROOF_SIZE_LOG_N>(env);
    for (challenge, univariate) in challenges
        .iter_mut()
        .zip(&proof.sumcheck_univariates)
        .take(log_n)
    {
        let mut round = Round::after(&previous_challenge);
        for value in &univariate[..coefficients] {
            round.fr(value);
        }
        previous_challenge = round.challenge(env);
        *challenge = previous_challenge.clone();
    }
    (challenges, previous_challenge)
}

/// ρ, which batches the sumcheck evaluations, from all 41 of them. A ZK
/// proof has the evaluation of the Gemini masking polynomial in front of
/// them, and the claimed Libra evaluation and the other two Libra
/// commitments after them.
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

/// The Gemini challenge r, from the `log_n - 1` fold commitments.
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

/// The Shplonk challenge ν, from the `log_n` Gemini evaluations and, in a ZK
/// proof, the four evaluations of the Libra polynomials.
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

/// The Shplonk evaluation point z, from the Shplonk quotient commitment.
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
/// caller to fill in. The Libra challenge is `Some` for a ZK proof and `None`
/// otherwise.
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
mod tests {
    use super::*;

    /// BN254 scalar-field modulus `r`.
    const R: [u8; 32] = [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58,
        0x5d, 0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xf0, 0x00,
        0x00, 0x01,
    ];

    fn add(a: [u8; 32], b: [u8; 32]) -> [u8; 32] {
        let mut out = [0u8; 32];
        let mut carry = 0u16;
        for i in (0..32).rev() {
            let sum = a[i] as u16 + b[i] as u16 + carry;
            out[i] = sum as u8;
            carry = sum >> 8;
        }
        assert_eq!(carry, 0);
        out
    }

    /// Keccak-256 of the empty string starts with `c5`, so it is above the
    /// modulus, which starts with `30`. The challenge must be that digest
    /// with the modulus taken off as often as it fits.
    #[test]
    fn a_digest_above_the_modulus_is_reduced() {
        let env = Env::default();
        let empty = Bytes::new(&env);
        let digest = hash32(&empty).to_array();
        assert!(digest >= R);

        let challenge = hash_to_fr(&empty).to_bytes();
        assert!(challenge < R);
        let mut restored = challenge;
        while restored < digest {
            restored = add(restored, R);
        }
        assert_eq!(restored, digest);
    }

    /// bb hashes the point at infinity as `(0, 0)`.
    #[test]
    fn the_point_at_infinity_is_hashed_as_zeros() {
        let env = Env::default();
        assert_eq!(G1Point::infinity(&env).to_bytes(), [0u8; 64]);
    }
}
