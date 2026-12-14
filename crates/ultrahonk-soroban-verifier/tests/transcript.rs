//! The Fiat–Shamir challenges and the public-input delta, compared with the
//! values bb's own verifier computed for the same proofs.
//!
//! A wrong challenge shows only at the very end of verification, as a failed
//! pairing check. The first test here compares the values one by one, in the
//! order they are derived, and names the first that differs.

use soroban_sdk::xdr::ContractCostType;
use soroban_sdk::{testutils::Ledger, Bytes, Env};
use ultrahonk_soroban_verifier::field::Fr;
use ultrahonk_soroban_verifier::proof::load_proof;
use ultrahonk_soroban_verifier::public_inputs::{check_public_inputs, compute_public_input_delta};
use ultrahonk_soroban_verifier::transcript::generate_transcript;
use ultrahonk_soroban_verifier::types::{
    G1Point, Proof, Transcript, ZkProof, BATCHED_RELATION_PARTIAL_LENGTH, CONST_PROOF_SIZE_LOG_N,
    LIBRA_EVALUATIONS, NUMBER_OF_ALPHAS, NUMBER_OF_ENTITIES, PAIRING_POINTS_SIZE,
};
use ultrahonk_soroban_verifier::{Flavour, UltraHonkVerifier, VerifyError};
use ultrahonk_test_utils::{circuits, Fixture, Reference};

const WORD: usize = 32;
const FLAVOURS: [Flavour; 2] = [Flavour::NonZk, Flavour::Zk];

/// BN254 scalar-field modulus, `r`.
const R: [u8; 32] = [
    0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58, 0x5d,
    0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xf0, 0x00, 0x00, 0x01,
];

/// `a + b` for big-endian 256-bit integers. Panics if the sum does not fit.
fn add_be_words(a: [u8; 32], b: [u8; 32]) -> [u8; 32] {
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

fn test_env() -> Env {
    let env = Env::default();
    env.ledger().set_protocol_version(28);
    env.cost_estimate().budget().reset_unlimited();
    env
}

/// A circuit's proof of one flavour with a verifier built from its key.
struct Case {
    env: Env,
    proof_bytes: Vec<u8>,
    public_inputs: Vec<u8>,
    reference: Reference,
    verifier: UltraHonkVerifier,
    log_n: usize,
    proof: Proof,
}

impl Case {
    fn of(name: &str, flavour: Flavour) -> Self {
        let env = test_env();
        let fixture = Fixture::load(name, flavour);
        let verifier =
            UltraHonkVerifier::new(&env, flavour, &Bytes::from_slice(&env, &fixture.vk)).unwrap();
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
            proof_bytes: fixture.proof,
            public_inputs: fixture.public_inputs,
            reference: fixture.reference,
            verifier,
            log_n,
            proof,
        }
    }

    fn simple_circuit() -> Self {
        Self::of("simple_circuit", Flavour::NonZk)
    }

    fn bytes(&self, bytes: &[u8]) -> Bytes {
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

    fn transcript(&self) -> Transcript {
        self.transcript_of(&self.proof, &self.public_inputs, self.verifier.vk_hash())
    }

    fn delta(&self, public_inputs: &[u8], beta: &Fr, gamma: &Fr) -> Result<Fr, VerifyError> {
        compute_public_input_delta(
            &self.env,
            &self.bytes(public_inputs),
            &self.proof.pairing_point_object,
            beta,
            gamma,
            self.verifier.vk().pub_inputs_offset,
        )
    }

    /// The error `verify` gives for the circuit's proof with `public_inputs`.
    fn verify(&self, public_inputs: &[u8]) -> VerifyError {
        self.verifier
            .verify(&self.bytes(&self.proof_bytes), &self.bytes(public_inputs))
            .unwrap_err()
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

fn hex(bytes: &[u8]) -> String {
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

fn word_at(bytes: &[u8], index: usize) -> [u8; 32] {
    bytes[index * WORD..(index + 1) * WORD].try_into().unwrap()
}

fn with_word(bytes: &[u8], index: usize, word: [u8; 32]) -> Vec<u8> {
    let mut out = bytes.to_vec();
    out[index * WORD..(index + 1) * WORD].copy_from_slice(&word);
    out
}

fn split_limbs(coordinate: &[u8; WORD]) -> ([u8; WORD], [u8; WORD]) {
    let mut lo = [0u8; WORD];
    let mut hi = [0u8; WORD];
    lo[15..].copy_from_slice(&coordinate[15..]);
    hi[17..].copy_from_slice(&coordinate[..15]);
    (lo, hi)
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
            let x: [u8; WORD] = point[..WORD].try_into().unwrap();
            let y: [u8; WORD] = point[WORD..].try_into().unwrap();
            let limbs = [split_limbs(&x), split_limbs(&y)];
            if [x, y]
                .iter()
                .all(|coordinate| coordinate.iter().any(|&b| b != 0))
                && limbs
                    .iter()
                    .all(|(lo, hi)| lo.iter().any(|&b| b != 0) && hi.iter().any(|&b| b != 0))
            {
                return point;
            }
        }
    }

    fn pairing_point(&mut self) {
        let point = self.next_point_bytes();
        let x: [u8; WORD] = point[..WORD].try_into().unwrap();
        let y: [u8; WORD] = point[WORD..].try_into().unwrap();
        for coordinate in [x, y] {
            let (lo, hi) = split_limbs(&coordinate);
            self.bytes.extend_from_slice(&lo);
            self.bytes.extend_from_slice(&hi);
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
                "{name}: {challenge} is the first value that differs\n  ours: 0x{}\n  bb's: 0x{}",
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

/// The delta needs only β and γ from the transcript. With bb's values for
/// both it is checked on its own, so a wrong delta is told apart from a
/// wrong challenge.
#[test]
fn the_delta_equals_bbs_given_bbs_beta_and_gamma() {
    let names = circuits();
    for (name, flavour) in names.iter().flat_map(|n| FLAVOURS.map(|f| (n, f))) {
        let case = Case::of(name, flavour);
        let beta = Fr::from_array(&case.env, &case.reference.word("challenges.beta"));
        let gamma = Fr::from_array(&case.env, &case.reference.word("challenges.gamma"));
        let delta = case.delta(&case.public_inputs, &beta, &gamma).unwrap();
        assert_eq!(
            hex(&delta.to_bytes()),
            hex(&case.reference.word("publicInputsDelta")),
            "{name} {flavour:?}"
        );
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

#[test]
fn verify_rejects_public_inputs_of_another_count() {
    for name in ["simple_circuit", "many_pubs"] {
        let case = Case::of(name, Flavour::NonZk);
        let inputs = &case.public_inputs;
        assert_eq!(
            inputs.len() / WORD + 8,
            case.verifier.vk().num_public_inputs as usize
        );
        let mut one_more = inputs.clone();
        one_more.extend([0u8; WORD]);
        let mut one_byte_more = inputs.clone();
        one_byte_more.push(0);

        for wrong in [
            &inputs[..0],
            &inputs[..inputs.len() - WORD],
            &inputs[..inputs.len() - 1],
            &one_byte_more,
            &one_more,
        ] {
            assert_eq!(
                case.verify(wrong),
                VerifyError::PublicInputsLength,
                "{name}, {} bytes",
                wrong.len()
            );
        }
        assert_eq!(case.verify(inputs), VerifyError::NotImplemented, "{name}");
    }
}

/// Audit L-02 and its follow-up: `v + r` is the same scalar as `v`. The
/// transcript would hash it as written and the delta would reduce it, so it
/// is rejected before either reads it.
#[test]
fn verify_rejects_a_public_input_at_or_above_r() {
    let case = Case::of("many_pubs", Flavour::NonZk);
    let inputs = &case.public_inputs;
    for i in 0..inputs.len() / WORD {
        for word in [add_be_words(word_at(inputs, i), R), R, [0xff; 32]] {
            assert_eq!(
                case.verify(&with_word(inputs, i, word)),
                VerifyError::NonCanonicalField,
                "input {i}"
            );
        }
    }
    // The length is checked first, as in bb.
    let mut bad_and_short = with_word(inputs, 0, R);
    bad_and_short.truncate(inputs.len() - WORD);
    assert_eq!(case.verify(&bad_and_short), VerifyError::PublicInputsLength);
}

#[test]
fn check_public_inputs_accepts_what_the_key_expects() {
    for name in circuits() {
        let case = Case::of(&name, Flavour::NonZk);
        assert_eq!(
            check_public_inputs(&case.bytes(&case.public_inputs), case.verifier.vk()),
            Ok(()),
            "{name}"
        );
    }
}

/// `r - 1` is the largest canonical value and is accepted in every slot.
#[test]
fn the_largest_canonical_public_input_is_accepted() {
    let case = Case::of("many_pubs", Flavour::NonZk);
    let mut r_minus_one = R;
    r_minus_one[31] -= 1;
    for i in 0..case.public_inputs.len() / WORD {
        let largest = with_word(&case.public_inputs, i, r_minus_one);
        assert_eq!(
            check_public_inputs(&case.bytes(&largest), case.verifier.vk()),
            Ok(()),
            "input {i}"
        );
    }
}

/// A circuit can have no public inputs of its own. Its key then counts only
/// the eight limbs of the pairing-point object, and the caller passes
/// nothing. No fixture is such a circuit, so the key here is made from one
/// that is not.
#[test]
fn a_circuit_without_public_inputs_takes_an_empty_buffer() {
    let case = Case::simple_circuit();
    let mut vk = case.verifier.vk().clone();
    vk.num_public_inputs = 8;

    assert_eq!(check_public_inputs(&case.bytes(&[]), &vk), Ok(()));
    assert_eq!(
        check_public_inputs(&case.bytes(&[0u8; WORD]), &vk),
        Err(VerifyError::PublicInputsLength)
    );
    // The delta is then a quotient over the eight limbs alone.
    let t = case.transcript();
    assert!(case
        .delta(&[], &t.rel_params.beta, &t.rel_params.gamma)
        .is_ok());
}

/// Audit 969a141: a zero denominator is an error. With β = 1 and γ = 6 the
/// first denominator factor is `γ - β·(offset + 1) + input`, which is zero
/// for an input of zero at offset 5.
#[test]
fn a_zero_denominator_is_rejected() {
    let case = Case::simple_circuit();
    let env = &case.env;
    assert_eq!(case.verifier.vk().pub_inputs_offset, 5);
    let beta = Fr::one(env);
    let gamma = Fr::from_u64(env, 6);
    let zero_input = [0u8; WORD];

    assert_eq!(
        case.delta(&zero_input, &beta, &gamma),
        Err(VerifyError::InvertOfZero)
    );
    // The factors after the first are `γ - 6 - k` for the eight limbs, which
    // are zero in this proof, so γ from 6 to 14 gives a zero and 5 does not.
    assert!(case
        .delta(&zero_input, &beta, &Fr::from_u64(env, 5))
        .is_ok());
    assert_eq!(
        case.delta(&zero_input, &beta, &Fr::from_u64(env, 14)),
        Err(VerifyError::InvertOfZero)
    );
    assert!(case
        .delta(&zero_input, &beta, &Fr::from_u64(env, 15))
        .is_ok());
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
            with(&|p, _| p.sumcheck_univariates[last][8] = &p.sumcheck_univariates[last][8] + &one),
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

/// `verify` derives the challenges of both flavours. Its result does not
/// show that yet, because the stages after the transcript are not ported and
/// it ends in `NotImplemented` either way. The number of Keccak hashes it
/// makes does: `10 + log_n` for a non-ZK proof, and one more, for the Libra
/// challenge, for a ZK proof.
#[test]
fn verify_makes_the_hashes_of_the_transcript() {
    for name in circuits() {
        for flavour in FLAVOURS {
            let case = Case::of(&name, flavour);
            let hashes = || {
                case.env
                    .cost_estimate()
                    .budget()
                    .tracker(ContractCostType::ComputeKeccak256Hash)
                    .iterations
            };
            let expected = 10 + case.log_n as u64 + u64::from(flavour == Flavour::Zk);

            let before = hashes();
            assert_eq!(
                case.verify(&case.public_inputs),
                VerifyError::NotImplemented,
                "{name} {flavour:?}"
            );
            assert_eq!(hashes() - before, expected, "{name} {flavour:?}");

            // Public inputs that do not fit the key are rejected before the
            // first hash.
            let before = hashes();
            assert_eq!(
                case.verify(&[]),
                VerifyError::PublicInputsLength,
                "{name} {flavour:?}"
            );
            assert_eq!(hashes() - before, 0, "{name} {flavour:?}");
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
                load_proof(&env, flavour, log_n, &Bytes::from_slice(&env, &proof_bytes)).unwrap();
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

#[test]
fn the_proof_is_read_before_the_public_inputs() {
    let case = Case::simple_circuit();
    assert!(!case.public_inputs.is_empty());
    let short = &case.proof_bytes[..case.proof_bytes.len() - WORD];
    assert_eq!(
        case.verifier.verify(&case.bytes(short), &case.bytes(&[])),
        Err(VerifyError::ProofLength)
    );
}

#[test]
fn public_input_counts_below_eight_are_rejected() {
    let case = Case::simple_circuit();
    let mut vk = case.verifier.vk().clone();
    for count in [0, 7] {
        vk.num_public_inputs = count;
        assert_eq!(
            check_public_inputs(&case.bytes(&[]), &vk),
            Err(VerifyError::PublicInputsLength)
        );
    }
}
