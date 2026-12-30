//! Reference transcript: develop's (f5b60dd, 0.2.0-beta.1) `transcript.rs`, the parts of
//! `types.rs`, `flavour.rs` and `hash.rs` that it uses, and `Reader` of `proof.rs`.
//!
//! develop's `Fr` is the SDK's `Bn254Fr`: `from_array` reduces 32 big-endian bytes modulo r and
//! `to_bytes` gives the canonical 32 big-endian bytes. Here an `Fr` is its canonical value
//! (`U256`), `decode` is `from_array` and `encode` is `to_bytes`. develop's `G1Point` keeps the
//! 64 bytes `x || y` it was parsed from and `to_bytes` returns them; here a point is those 64
//! bytes. `Flavour` is a `bool`, `true` for `Flavour::Zk`.
//!
//! Every hash goes through [`Keccak::hash`], which `HostLog` logs with its input. develop's `for`
//! loops over iterators are `while` loops over indices with the same order, for the translation
//! to Lean, and so are its slice copies. A loop over two or three fields is written out. Each other change is marked `// differs:`.

use crate::reference::reduce;
use crypto_bigint::U256;

pub const CONST_PROOF_SIZE_LOG_N: usize = 25;

/// Powers of alpha that batch the subrelations: `alpha, ..., alpha^30`.
pub const NUMBER_OF_ALPHAS: usize = NUMBER_OF_SUBRELATIONS - 1;

pub const BATCHED_RELATION_PARTIAL_LENGTH: usize = 8;

pub const ZK_BATCHED_RELATION_PARTIAL_LENGTH: usize = 9;

pub const NUMBER_OF_ENTITIES: usize = 41;

pub const NUMBER_OF_ENTITIES_ZK: usize = 42;

pub const NUMBER_OF_WITNESS_ENTITIES: usize = 8;

pub const PAIRING_POINTS_SIZE: usize = 8;

pub const LIBRA_COMMITMENTS: usize = 3;

pub const LIBRA_EVALUATIONS: usize = 4;

pub const FIELD_ELEMENT_SIZE: usize = 32;

pub const GROUP_ELEMENT_SIZE: usize = 64;

/// Bytes a low limb of the pairing-point object may use.
pub const LOW_LIMB_BYTES: usize = 17;

/// Bytes a high limb of the pairing-point object may use.
pub const HIGH_LIMB_BYTES: usize = 15;

/// Words in the longest hash input after round 0: the previous challenge and
/// the Gemini fold commitments of the largest circuit.
const MAX_ROUND_WORDS: usize = 1 + 2 * (CONST_PROOF_SIZE_LOG_N - 1);

pub const FOLD_COMMS: usize = CONST_PROOF_SIZE_LOG_N - 1;

pub type Point = [u8; GROUP_ELEMENT_SIZE];

/// develop `Fr::to_bytes`: the 32 big-endian bytes of `x`.
pub fn encode(x: &U256) -> [u8; 32] {
    let words = x.to_words();
    let mut out = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        let word = words[3 - i / 8];
        out[i] = (word >> (56 - 8 * (i % 8))) as u8;
        i += 1;
    }
    out
}

/// The number that 32 big-endian bytes hold.
pub fn be_number(word: &[u8; 32]) -> U256 {
    let mut n = U256::ZERO;
    let mut i = 0;
    while i < 32 {
        n = n
            .wrapping_mul(&U256::from_u32(256))
            .wrapping_add(&U256::from_u32(word[i] as u32));
        i += 1;
    }
    n
}

/// develop `Fr::from_array`: 32 big-endian bytes reduced modulo r.
pub fn decode(word: &[u8; 32]) -> U256 {
    reduce(&be_number(word))
}

/// develop `flavour.rs`, `batched_relation_partial_length`.
pub fn batched_relation_partial_length(zk: bool) -> usize {
    if zk {
        ZK_BATCHED_RELATION_PARTIAL_LENGTH
    } else {
        BATCHED_RELATION_PARTIAL_LENGTH
    }
}

/// develop `flavour.rs`, `number_of_entities`.
pub fn number_of_entities(zk: bool) -> usize {
    if zk {
        NUMBER_OF_ENTITIES_ZK
    } else {
        NUMBER_OF_ENTITIES
    }
}

/// develop `flavour.rs`, `proof_fields`.
pub fn proof_fields(zk: bool, log_n: usize) -> usize {
    let fold_comms = log_n.saturating_sub(1);
    let common = PAIRING_POINTS_SIZE
        + NUMBER_OF_WITNESS_ENTITIES * 2
        + log_n * batched_relation_partial_length(zk)
        + number_of_entities(zk)
        + fold_comms * 2
        + log_n
        + 2 * 2;
    if zk {
        common + 2 + LIBRA_COMMITMENTS * 2 + LIBRA_EVALUATIONS + 2
    } else {
        common
    }
}

/// develop `types.rs`, `ZkProof`.
pub struct ZkProof {
    pub gemini_masking_poly: Point,
    pub gemini_masking_eval: U256,
    pub libra_commitments: [Point; LIBRA_COMMITMENTS],
    pub libra_sum: U256,
    pub libra_evaluation: U256,
    pub libra_poly_evals: [U256; LIBRA_EVALUATIONS],
}

/// develop `types.rs`, `Proof`.
pub struct Proof {
    pub pairing_point_object: [U256; PAIRING_POINTS_SIZE],
    pub w1: Point,
    pub w2: Point,
    pub w3: Point,
    pub w4: Point,
    pub lookup_read_counts: Point,
    pub lookup_read_tags: Point,
    pub lookup_inverses: Point,
    pub z_perm: Point,
    pub sumcheck_univariates: [[U256; ZK_BATCHED_RELATION_PARTIAL_LENGTH]; CONST_PROOF_SIZE_LOG_N],
    pub sumcheck_evaluations: [U256; NUMBER_OF_ENTITIES],
    pub gemini_fold_comms: [Point; FOLD_COMMS],
    pub gemini_a_evaluations: [U256; CONST_PROOF_SIZE_LOG_N],
    pub shplonk_q: Point,
    pub kzg_quotient: Point,
    pub zk: Option<ZkProof>,
}

/// develop `proof.rs`, `Reader`: where the next word starts.
// differs: a position in bytes that each call gets, for develop's iterator over the words.
pub struct Reader {
    pub pos: usize,
}

impl Reader {
    /// develop `Reader::word`.
    // differs: past the end this panics, and develop returns `ProofLength`. The exact length
    // check before the first read makes both unreachable.
    pub fn word(&mut self, bytes: &[u8]) -> [u8; 32] {
        let mut out = [0u8; 32];
        let mut i = 0;
        while i < 32 {
            out[i] = bytes[self.pos + i];
            i += 1;
        }
        self.pos += FIELD_ELEMENT_SIZE;
        out
    }
}

/// Reduces the Keccak-256 digest modulo the scalar-field modulus.
// bb v6.1.0: honk_contract.hpp, TranscriptLib; honk_zk_contract.hpp, ZKTranscriptLib
pub fn hash_to_fr(bytes: &Bytes) -> U256 {
    U256(Bn254Fr::from_bytes(hash32(bytes)))
}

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

    fn after(previous_challenge: &U256) -> Self {
        let mut round = Self::new();
        round.fr(previous_challenge);
        round
    }

    // `fr`, `point` and `challenge` are inlined by force. Left to the compiler
    // they become calls once the ZK branches are added, which costs a non-ZK
    // proof about 0.7M wasm instructions.
    fn fr(&mut self, value: &U256) {
        let end = self.len + FIELD_ELEMENT_SIZE;
        self.bytes[self.len..end].copy_from_slice(&value.to_bytes());
        self.len = end;
    }

    fn point(&mut self, point: &Point) {
        let end = self.len + GROUP_ELEMENT_SIZE;
        self.bytes[self.len..end].copy_from_slice(&point.to_bytes());
        self.len = end;
    }

    fn challenge(&self) -> U256 {
        hash_to_fr(&Bytes::from_slice(&self.bytes[..self.len]))
    }
}

/// Challenges and derived values the relations take as parameters.
///
/// BB: `Honk.RelationParameters`
#[derive(Clone, Debug)]
pub struct RelationParameters {
    pub eta: U256,
    /// Additive offset of the ROM log-derivative relation.
    pub rom_logup_gamma: U256,
    pub beta: U256,
    pub gamma: U256,
    pub public_inputs_delta: U256,
}

/// All Fiat–Shamir challenges of one proof.
///
/// BB: `Transcript` and `ZKTranscript`
#[derive(Clone, Debug)]
pub struct Transcript {
    pub rel_params: RelationParameters,
    pub alphas: [U256; NUMBER_OF_ALPHAS],
    pub gate_challenges: [U256; CONST_PROOF_SIZE_LOG_N],
    /// `Some` for a ZK proof, `None` otherwise.
    pub libra_challenge: Option<U256>,
    pub sumcheck_u_challenges: [U256; CONST_PROOF_SIZE_LOG_N],
    pub rho: U256,
    pub gemini_r: U256,
    pub shplonk_nu: U256,
    pub shplonk_z: U256,
}

/// `public_inputs` goes into the hash as it is. The caller has checked its
/// length against the key and that every input is below the scalar-field
/// modulus; bb makes the second check inside this function.
// bb v6.1.0: honk_contract.hpp, generateEtaChallenge; honk_zk_contract.hpp, generateEtaChallenge
fn generate_eta_challenge(proof: &Proof, public_inputs: &Bytes, vk_hash: &U256) -> (U256, U256) {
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

    let mut round0 = Bytes::from_array(&vk_hash.to_bytes());
    round0.append(public_inputs);
    round0.extend_from_slice(&tail.bytes[..tail.len]);

    let eta = hash_to_fr(&round0);
    let rom_logup_gamma = hash_to_fr(&Bytes::from_array(&eta.to_bytes()));
    (eta, rom_logup_gamma)
}

// bb v6.1.0: honk_contract.hpp, generateBetaGammaChallenges; honk_zk_contract.hpp, generateBetaGammaChallenges
fn generate_beta_gamma_challenges(previous_challenge: &U256, proof: &Proof) -> (U256, U256) {
    let mut round = Round::after(previous_challenge);
    round.point(&proof.lookup_read_counts);
    round.point(&proof.lookup_read_tags);
    round.point(&proof.w4);
    let beta = round.challenge();
    let gamma = hash_to_fr(&Bytes::from_array(&beta.to_bytes()));
    (beta, gamma)
}

/// η, the ROM gamma, β and γ. The public-input delta is left at zero;
/// `verify` computes it from β and γ and stores it afterwards, as bb does.
// bb v6.1.0: honk_contract.hpp, generateRelationParametersChallenges; honk_zk_contract.hpp, generateRelationParametersChallenges
fn generate_relation_parameters_challenges(
    proof: &Proof,
    public_inputs: &Bytes,
    vk_hash: &U256,
) -> RelationParameters {
    let (eta, rom_logup_gamma) = generate_eta_challenge(proof, public_inputs, vk_hash);
    let (beta, gamma) = generate_beta_gamma_challenges(&rom_logup_gamma, proof);
    RelationParameters {
        eta,
        rom_logup_gamma,
        beta,
        gamma,
        public_inputs_delta: U256::zero(),
    }
}

// bb v6.1.0: honk_contract.hpp, generateAlphaChallenges; honk_zk_contract.hpp, generateAlphaChallenges
fn generate_alpha_challenges(previous_challenge: &U256, proof: &Proof) -> [U256; NUMBER_OF_ALPHAS] {
    let mut round = Round::after(previous_challenge);
    round.point(&proof.lookup_inverses);
    round.point(&proof.z_perm);
    let alpha = round.challenge();

    let mut alphas = U256::zero_array::<NUMBER_OF_ALPHAS>();
    alphas[0] = alpha.clone();
    for i in 1..NUMBER_OF_ALPHAS {
        alphas[i] = &alphas[i - 1] * &alpha;
    }
    alphas
}

/// The first gate challenge seeds the next sumcheck round.
// bb v6.1.0: honk_contract.hpp, generateGateChallenges; honk_zk_contract.hpp, generateGateChallenges
fn generate_gate_challenges(
    previous_challenge: &U256,
    log_n: usize,
) -> [U256; CONST_PROOF_SIZE_LOG_N] {
    let mut gate_challenges = U256::zero_array::<CONST_PROOF_SIZE_LOG_N>();
    gate_challenges[0] = hash_to_fr(&Bytes::from_array(&previous_challenge.to_bytes()));
    for i in 1..log_n.min(CONST_PROOF_SIZE_LOG_N) {
        gate_challenges[i] = &gate_challenges[i - 1] * &gate_challenges[i - 1];
    }
    gate_challenges
}

// bb v6.1.0: honk_zk_contract.hpp, generateLibraChallenge
fn generate_libra_challenge(
    previous_challenge: &U256,
    libra_commitment: &Point,
    libra_sum: &U256,
) -> U256 {
    let mut round = Round::after(previous_challenge);
    round.point(libra_commitment);
    round.fr(libra_sum);
    round.challenge()
}

// bb v6.1.0: honk_contract.hpp, generateSumcheckChallenges; honk_zk_contract.hpp, generateSumcheckChallenges
fn generate_sumcheck_challenges(
    proof: &Proof,
    mut previous_challenge: U256,
    log_n: usize,
) -> ([U256; CONST_PROOF_SIZE_LOG_N], U256) {
    let flavour = if proof.zk.is_some() {
        Flavour::Zk
    } else {
        Flavour::NonZk
    };
    let mut challenges = U256::zero_array::<CONST_PROOF_SIZE_LOG_N>();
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
        previous_challenge = round.challenge();
        *challenge = previous_challenge.clone();
    }
    (challenges, previous_challenge)
}

// bb v6.1.0: honk_contract.hpp, generateRhoChallenge; honk_zk_contract.hpp, generateRhoChallenge
fn generate_rho_challenge(proof: &Proof, previous_challenge: &U256) -> U256 {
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
    round.challenge()
}

// bb v6.1.0: honk_contract.hpp, generateGeminiRChallenge; honk_zk_contract.hpp, generateGeminiRChallenge
fn generate_gemini_r_challenge(proof: &Proof, previous_challenge: &U256, log_n: usize) -> U256 {
    let mut round = Round::after(previous_challenge);
    for commitment in proof.gemini_fold_comms.iter().take(log_n.saturating_sub(1)) {
        round.point(commitment);
    }
    round.challenge()
}

// bb v6.1.0: honk_contract.hpp, generateShplonkNuChallenge; honk_zk_contract.hpp, generateShplonkNuChallenge
fn generate_shplonk_nu_challenge(proof: &Proof, previous_challenge: &U256, log_n: usize) -> U256 {
    let mut round = Round::after(previous_challenge);
    for evaluation in proof.gemini_a_evaluations.iter().take(log_n) {
        round.fr(evaluation);
    }
    if let Some(zk) = &proof.zk {
        for evaluation in &zk.libra_poly_evals {
            round.fr(evaluation);
        }
    }
    round.challenge()
}

// bb v6.1.0: honk_contract.hpp, generateShplonkZChallenge; honk_zk_contract.hpp, generateShplonkZChallenge
fn generate_shplonk_z_challenge(proof: &Proof, previous_challenge: &U256) -> U256 {
    let mut round = Round::after(previous_challenge);
    round.point(&proof.shplonk_q);
    round.challenge()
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
    proof: &Proof,
    public_inputs: &Bytes,
    vk_hash: &U256,
    log_n: usize,
) -> Transcript {
    let rel_params = generate_relation_parameters_challenges(proof, public_inputs, vk_hash);
    let alphas = generate_alpha_challenges(&rel_params.gamma, proof);
    let gate_challenges = generate_gate_challenges(&alphas[0], log_n);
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
        generate_sumcheck_challenges(proof, before_sumcheck.clone(), log_n);
    let rho = generate_rho_challenge(proof, &previous_challenge);
    let gemini_r = generate_gemini_r_challenge(proof, &rho, log_n);
    let shplonk_nu = generate_shplonk_nu_challenge(proof, &gemini_r, log_n);
    let shplonk_z = generate_shplonk_z_challenge(proof, &shplonk_nu);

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
