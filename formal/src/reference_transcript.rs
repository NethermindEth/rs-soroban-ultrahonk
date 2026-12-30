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

use crate::reference::{mul_mod, reduce};
use crypto_bigint::U256;
use ultrahonk_core::transcript::Keccak;

pub const CONST_PROOF_SIZE_LOG_N: usize = 25;
pub const NUMBER_OF_ALPHAS: usize = 30;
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
/// Words in the longest hash input after round 0.
pub const MAX_ROUND_WORDS: usize = 1 + 2 * (CONST_PROOF_SIZE_LOG_N - 1);
/// Bytes of the round buffer, and the fold commitments of the largest circuit. Named
/// constants, so that Aeneas sees no array length expression.
pub const ROUND_BYTES: usize = MAX_ROUND_WORDS * FIELD_ELEMENT_SIZE;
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

/// develop `hash_to_fr`: the digest of `bytes` reduced modulo r.
pub fn hash_to_fr<K: Keccak>(keccak: &mut K, bytes: &[u8]) -> U256 {
    decode(&keccak.hash(bytes))
}

/// develop `transcript.rs`, `Round`: the input of one hash.
pub struct Round {
    pub bytes: [u8; ROUND_BYTES],
    pub len: usize,
}

impl Round {
    #[allow(
        clippy::new_without_default,
        reason = "develop's `Round` has no `Default`"
    )]
    pub fn new() -> Self {
        Self {
            bytes: [0u8; ROUND_BYTES],
            len: 0,
        }
    }

    pub fn after(previous_challenge: &U256) -> Self {
        let mut round = Self::new();
        round.fr(previous_challenge);
        round
    }

    pub fn fr(&mut self, value: &U256) {
        let bytes = encode(value);
        let mut i = 0;
        while i < FIELD_ELEMENT_SIZE {
            self.bytes[self.len + i] = bytes[i];
            i += 1;
        }
        self.len += FIELD_ELEMENT_SIZE;
    }

    pub fn point(&mut self, point: &Point) {
        let mut i = 0;
        while i < GROUP_ELEMENT_SIZE {
            self.bytes[self.len + i] = point[i];
            i += 1;
        }
        self.len += GROUP_ELEMENT_SIZE;
    }

    pub fn challenge<K: Keccak>(&self, keccak: &mut K) -> U256 {
        hash_to_fr(keccak, &self.bytes[..self.len])
    }
}

/// develop `RelationParameters`.
pub struct RelationParameters {
    pub eta: U256,
    pub rom_logup_gamma: U256,
    pub beta: U256,
    pub gamma: U256,
    pub public_inputs_delta: U256,
}

/// develop `Transcript`.
pub struct Transcript {
    pub rel_params: RelationParameters,
    pub alphas: [U256; NUMBER_OF_ALPHAS],
    pub gate_challenges: [U256; CONST_PROOF_SIZE_LOG_N],
    pub libra_challenge: Option<U256>,
    pub sumcheck_u_challenges: [U256; CONST_PROOF_SIZE_LOG_N],
    pub rho: U256,
    pub gemini_r: U256,
    pub shplonk_nu: U256,
    pub shplonk_z: U256,
}

/// develop `generate_eta_challenge`.
pub fn generate_eta_challenge<K: Keccak>(
    keccak: &mut K,
    proof: &Proof,
    public_inputs: &[u8],
    vk_hash: &U256,
) -> (U256, U256) {
    let mut tail = Round::new();
    let mut i = 0;
    while i < PAIRING_POINTS_SIZE {
        tail.fr(&proof.pairing_point_object[i]);
        i += 1;
    }
    if let Some(zk) = &proof.zk {
        tail.point(&zk.gemini_masking_poly);
    }
    tail.point(&proof.w1);
    tail.point(&proof.w2);
    tail.point(&proof.w3);

    // differs: a `Vec` for develop's host `Bytes`.
    let mut round0 = Vec::new();
    round0.extend_from_slice(&encode(vk_hash));
    round0.extend_from_slice(public_inputs);
    round0.extend_from_slice(&tail.bytes[..tail.len]);
    let eta = hash_to_fr(keccak, &round0);
    let rom_logup_gamma = hash_to_fr(keccak, &encode(&eta));
    (eta, rom_logup_gamma)
}

/// develop `generate_beta_gamma_challenges`.
pub fn generate_beta_gamma_challenges<K: Keccak>(
    keccak: &mut K,
    previous_challenge: &U256,
    proof: &Proof,
) -> (U256, U256) {
    let mut round = Round::after(previous_challenge);
    round.point(&proof.lookup_read_counts);
    round.point(&proof.lookup_read_tags);
    round.point(&proof.w4);
    let beta = round.challenge(keccak);
    let gamma = hash_to_fr(keccak, &encode(&beta));
    (beta, gamma)
}

/// develop `generate_relation_parameters_challenges`.
pub fn generate_relation_parameters_challenges<K: Keccak>(
    keccak: &mut K,
    proof: &Proof,
    public_inputs: &[u8],
    vk_hash: &U256,
) -> RelationParameters {
    let (eta, rom_logup_gamma) = generate_eta_challenge(keccak, proof, public_inputs, vk_hash);
    let (beta, gamma) = generate_beta_gamma_challenges(keccak, &rom_logup_gamma, proof);
    RelationParameters {
        eta,
        rom_logup_gamma,
        beta,
        gamma,
        public_inputs_delta: U256::ZERO,
    }
}

/// develop `generate_alpha_challenges`.
pub fn generate_alpha_challenges<K: Keccak>(
    keccak: &mut K,
    previous_challenge: &U256,
    proof: &Proof,
) -> [U256; NUMBER_OF_ALPHAS] {
    let mut round = Round::after(previous_challenge);
    round.point(&proof.lookup_inverses);
    round.point(&proof.z_perm);
    let alpha = round.challenge(keccak);

    let mut alphas = [U256::ZERO; NUMBER_OF_ALPHAS];
    alphas[0] = alpha;
    let mut i = 1;
    while i < NUMBER_OF_ALPHAS {
        alphas[i] = mul_mod(&alphas[i - 1], &alpha);
        i += 1;
    }
    alphas
}

/// develop `generate_gate_challenges`.
pub fn generate_gate_challenges<K: Keccak>(
    keccak: &mut K,
    previous_challenge: &U256,
    log_n: usize,
) -> [U256; CONST_PROOF_SIZE_LOG_N] {
    let mut gate_challenges = [U256::ZERO; CONST_PROOF_SIZE_LOG_N];
    gate_challenges[0] = hash_to_fr(keccak, &encode(previous_challenge));
    // differs: an `if` for develop's `min`.
    let end = if log_n < CONST_PROOF_SIZE_LOG_N {
        log_n
    } else {
        CONST_PROOF_SIZE_LOG_N
    };
    let mut i = 1;
    while i < end {
        gate_challenges[i] = mul_mod(&gate_challenges[i - 1], &gate_challenges[i - 1]);
        i += 1;
    }
    gate_challenges
}

/// develop `generate_libra_challenge`.
pub fn generate_libra_challenge<K: Keccak>(
    keccak: &mut K,
    previous_challenge: &U256,
    libra_commitment: &Point,
    libra_sum: &U256,
) -> U256 {
    let mut round = Round::after(previous_challenge);
    round.point(libra_commitment);
    round.fr(libra_sum);
    round.challenge(keccak)
}

/// develop `generate_sumcheck_challenges`.
pub fn generate_sumcheck_challenges<K: Keccak>(
    keccak: &mut K,
    proof: &Proof,
    previous: &U256,
    log_n: usize,
) -> ([U256; CONST_PROOF_SIZE_LOG_N], U256) {
    let length = batched_relation_partial_length(proof.zk.is_some());
    let mut previous_challenge = *previous;
    let mut challenges = [U256::ZERO; CONST_PROOF_SIZE_LOG_N];
    let mut i = 0;
    while i < CONST_PROOF_SIZE_LOG_N && i < log_n {
        let mut round = Round::after(&previous_challenge);
        let mut j = 0;
        while j < length {
            round.fr(&proof.sumcheck_univariates[i][j]);
            j += 1;
        }
        previous_challenge = round.challenge(keccak);
        challenges[i] = previous_challenge;
        i += 1;
    }
    (challenges, previous_challenge)
}

/// develop `generate_rho_challenge`.
pub fn generate_rho_challenge<K: Keccak>(
    keccak: &mut K,
    proof: &Proof,
    previous_challenge: &U256,
) -> U256 {
    let mut round = Round::after(previous_challenge);
    if let Some(zk) = &proof.zk {
        round.fr(&zk.gemini_masking_eval);
    }
    let mut i = 0;
    while i < NUMBER_OF_ENTITIES {
        round.fr(&proof.sumcheck_evaluations[i]);
        i += 1;
    }
    if let Some(zk) = &proof.zk {
        round.fr(&zk.libra_evaluation);
        round.point(&zk.libra_commitments[1]);
        round.point(&zk.libra_commitments[2]);
    }
    round.challenge(keccak)
}

/// develop `generate_gemini_r_challenge`.
pub fn generate_gemini_r_challenge<K: Keccak>(
    keccak: &mut K,
    proof: &Proof,
    previous_challenge: &U256,
    log_n: usize,
) -> U256 {
    let mut round = Round::after(previous_challenge);
    let count = log_n.saturating_sub(1);
    let mut i = 0;
    while i < FOLD_COMMS && i < count {
        round.point(&proof.gemini_fold_comms[i]);
        i += 1;
    }
    round.challenge(keccak)
}

/// develop `generate_shplonk_nu_challenge`.
pub fn generate_shplonk_nu_challenge<K: Keccak>(
    keccak: &mut K,
    proof: &Proof,
    previous_challenge: &U256,
    log_n: usize,
) -> U256 {
    let mut round = Round::after(previous_challenge);
    let mut i = 0;
    while i < CONST_PROOF_SIZE_LOG_N && i < log_n {
        round.fr(&proof.gemini_a_evaluations[i]);
        i += 1;
    }
    if let Some(zk) = &proof.zk {
        let mut j = 0;
        while j < LIBRA_EVALUATIONS {
            round.fr(&zk.libra_poly_evals[j]);
            j += 1;
        }
    }
    round.challenge(keccak)
}

/// develop `generate_shplonk_z_challenge`.
pub fn generate_shplonk_z_challenge<K: Keccak>(
    keccak: &mut K,
    proof: &Proof,
    previous_challenge: &U256,
) -> U256 {
    let mut round = Round::after(previous_challenge);
    round.point(&proof.shplonk_q);
    round.challenge(keccak)
}

/// develop `generate_transcript`.
pub fn generate_transcript<K: Keccak>(
    keccak: &mut K,
    proof: &Proof,
    public_inputs: &[u8],
    vk_hash: &U256,
    log_n: usize,
) -> Transcript {
    let rel_params = generate_relation_parameters_challenges(keccak, proof, public_inputs, vk_hash);
    let alphas = generate_alpha_challenges(keccak, &rel_params.gamma, proof);
    let gate_challenges = generate_gate_challenges(keccak, &alphas[0], log_n);
    // differs: a `match` for develop's `map`.
    #[allow(clippy::manual_map, reason = "Aeneas does not translate the closure")]
    let libra_challenge = match &proof.zk {
        Some(zk) => Some(generate_libra_challenge(
            keccak,
            &gate_challenges[0],
            &zk.libra_commitments[0],
            &zk.libra_sum,
        )),
        None => None,
    };
    // differs: a `match` for develop's `as_ref().unwrap_or(..)`.
    let before_sumcheck = match &libra_challenge {
        Some(challenge) => *challenge,
        None => gate_challenges[0],
    };
    let (sumcheck_u_challenges, previous_challenge) =
        generate_sumcheck_challenges(keccak, proof, &before_sumcheck, log_n);
    let rho = generate_rho_challenge(keccak, proof, &previous_challenge);
    let gemini_r = generate_gemini_r_challenge(keccak, proof, &rho, log_n);
    let shplonk_nu = generate_shplonk_nu_challenge(keccak, proof, &gemini_r, log_n);
    let shplonk_z = generate_shplonk_z_challenge(keccak, proof, &shplonk_nu);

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
