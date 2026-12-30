//! The Fiat–Shamir challenges of a proof: [`ultrahonk_core::transcript`] with the host's
//! Keccak-256.
//!
//! The core computes every byte that is hashed and every challenge. This module gives it the
//! host's Keccak-256 and the public inputs, which stay a host object and enter the first hash
//! as they are.
//!
//! Only the tests of this stage use this module: the verifier calls
//! [`ultrahonk_core::verify::verify`], which runs every stage.

use crate::field::Fr;
use crate::flavour::Flavour;
use crate::host::SorobanHost;
use crate::types::Transcript;
use soroban_sdk::{Bytes, Env};

/// Derives every challenge of a proof of either flavour.
///
/// `proof` is the proof's bytes, which [`crate::proof::load_proof`] has accepted
/// for this `flavour` and `log_n`; `log_n` is the key's `log_circuit_size`. A
/// round hashes the encoding the proof holds, which the checks of `load_proof` make
/// the canonical one. `vk_hash` is the hash of the key the proof is checked against.
/// `public_inputs` holds the circuit's public inputs as 32-byte words, without
/// the pairing-point object, which is taken from the proof. The caller must have
/// checked that there are as many inputs as the key says and that each is below
/// the scalar-field modulus; [`crate::public_inputs::check_public_inputs`] does
/// both.
///
/// The public-input delta in the relation parameters is left at zero for the
/// caller to fill in.
///
/// # Panics
///
/// When `proof` is shorter than [`Flavour::proof_bytes`] gives for `log_n`.
// bb v6.1.0: honk_contract.hpp, generateTranscript; honk_zk_contract.hpp, generateTranscript
pub(crate) fn generate_transcript(
    env: &Env,
    flavour: Flavour,
    proof: &[u8],
    public_inputs: &Bytes,
    vk_hash: &Fr,
    log_n: usize,
) -> Transcript {
    let keccak = &mut SorobanHost(env, public_inputs);
    ultrahonk_core::transcript::generate_transcript(keccak, flavour.is_zk(), proof, vk_hash, log_n)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::hash_to_fr;
    use crate::proof::read_proof;
    use crate::test_support::{split_limbs, HarnessExt};
    use crate::types::{
        G1Point, Proof, ZkProof, BATCHED_RELATION_PARTIAL_LENGTH, CONST_PROOF_SIZE_LOG_N,
        LIBRA_EVALUATIONS, NUMBER_OF_ALPHAS, NUMBER_OF_ENTITIES, PAIRING_POINTS_SIZE,
        ZK_BATCHED_RELATION_PARTIAL_LENGTH,
    };
    use ruint::aliases::U256;
    use std::collections::VecDeque;
    use ultrahonk_test_utils::{
        circuits, test_env, word_at, BbValues, Harness, Layout, Slot, WORD,
    };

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
    fn expected(bb_values: &BbValues, name: &str) -> [u8; 32] {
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
        pending: VecDeque<[u8; WORD]>,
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
                let scalar = Fr::from_u64(self.next_point);
                let point = self
                    .env
                    .crypto()
                    .bn254()
                    .g1_mul(
                        generator.as_bn254(),
                        &soroban_sdk::crypto::bn254::Bn254Fr::from_u256(crate::field::to_u256(
                            self.env,
                            &scalar.to_plain(),
                        )),
                    )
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
                    Fr::from_u64(self.next_scalar).to_bytes()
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
            input.extend_from_slice(&zk.libra_sum.to_bytes());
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
                input.extend_from_slice(&coefficient.to_bytes());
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
            let zero = Fr::ZERO;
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
        let original = challenges(&harness.transcript(), log_n);
        let position = |name: &str| original.iter().position(|(n, _)| n == name).unwrap();
        let one = Fr::ONE;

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
            with(&|p| {
                p.sumcheck_univariates[0][0] = &p.sumcheck_univariates[0][0] + &one.to_plain()
            }),
        );
        change(
            "the last coefficient of the last round",
            &format!("challenges.sumCheckUChallenges[{last}]"),
            with(&|p| {
                p.sumcheck_univariates[last][BATCHED_RELATION_PARTIAL_LENGTH - 1] = &p
                    .sumcheck_univariates[last][BATCHED_RELATION_PARTIAL_LENGTH - 1]
                    + &one.to_plain()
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
                with(&|p| {
                    p.sumcheck_univariates[0][BATCHED_RELATION_PARTIAL_LENGTH] = one.to_plain()
                }),
            ),
            (
                "a round past log_n",
                with(&|p| p.sumcheck_univariates[log_n][0] = one.to_plain()),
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
        let harness = Harness::default(Flavour::Zk.into());
        let log_n = harness.log_n();
        let last = log_n - 1;
        let one = Fr::ONE;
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
                with(&|_, zk| zk.libra_sum = &zk.libra_sum + &one.to_plain()),
            ),
            (
                "the ninth coefficient of the first round",
                "challenges.sumCheckUChallenges[0]",
                with(&|p, _| {
                    p.sumcheck_univariates[0][ZK_BATCHED_RELATION_PARTIAL_LENGTH - 1] = &p
                        .sumcheck_univariates[0][ZK_BATCHED_RELATION_PARTIAL_LENGTH - 1]
                        + &one.to_plain()
                }),
            ),
            (
                "the ninth coefficient of the last round",
                &last_u,
                with(&|p, _| {
                    p.sumcheck_univariates[last][ZK_BATCHED_RELATION_PARTIAL_LENGTH - 1] = &p
                        .sumcheck_univariates[last][ZK_BATCHED_RELATION_PARTIAL_LENGTH - 1]
                        + &one.to_plain()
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

    #[test]
    fn a_transcript_is_derived_for_every_supported_size() {
        for flavour in Flavour::all() {
            for log_n in 1..=CONST_PROOF_SIZE_LOG_N {
                let env = test_env();
                let proof_bytes = synthetic_proof(&env, flavour, log_n);
                let proof =
                    read_proof(&env, flavour, log_n, &Bytes::from_slice(&env, &proof_bytes))
                        .unwrap();
                let mut public_inputs = Vec::new();
                for value in [17u64, 39, 71] {
                    public_inputs.extend_from_slice(&Fr::from_u64(value).to_bytes());
                }
                let vk_hash = Fr::from_u64(0xbadc0de);
                let transcript = generate_transcript(
                    &env,
                    flavour,
                    &proof_bytes,
                    &Bytes::from_slice(&env, &public_inputs),
                    &vk_hash,
                    log_n,
                );
                assert_eq!(transcript.libra_challenge.is_some(), flavour.is_zk());
                let ours = challenges(&transcript, log_n);
                let rederived = rederive_challenges(&env, &proof, &public_inputs, &vk_hash, log_n);
                assert_same_challenges(&format!("{flavour:?} log_n {log_n}"), &ours, &rederived);
                let zero = Fr::ZERO;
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
