//! Helpers shared by the unit tests, and the bridge to `ultrahonk-test-utils`.

use core::{array, cell::Cell};

use crate::{
    field::Fr,
    proof::load_proof,
    public_inputs::compute_public_input_delta,
    transcript::generate_transcript,
    types::{
        G1Point, Proof, RelationParameters, Transcript, VerificationKey, ZkProof,
        CONST_PROOF_SIZE_LOG_N,
    },
    vk::load_vk_from_bytes,
    Flavour, UltraHonkVerifier, VerifyError,
};
use ruint::aliases::U256;
use soroban_sdk::{Bytes, Env};
use ultrahonk_test_utils::{Fixture, Harness};

/// A coordinate's low 136-bit limb and high limb, as bb's pairing-point object holds it.
pub(crate) fn split_limbs(coordinate: U256) -> (U256, U256) {
    (
        coordinate & ((U256::ONE << 136) - U256::ONE),
        coordinate >> 136,
    )
}

/// Unit-test access to a [`Harness`] through this build of the crate.
pub(crate) trait HarnessExt {
    /// A verifier of this build, from the harness's key and flavour.
    fn unit_verifier(&self) -> UltraHonkVerifier;

    /// The key's hash as a field element.
    fn vk_hash(&self) -> Fr;

    fn transcript_of(&self, proof: &Proof, public_inputs: &[u8], vk_hash: &Fr) -> Transcript;

    fn transcript(&self) -> Transcript;

    /// `proof` as `load_proof` reads it for this circuit's flavour and size.
    fn load(&self, proof: &[u8]) -> Result<Proof, VerifyError>;

    /// The circuit's proof as `load_proof` reads it.
    fn proof(&self) -> Proof;

    /// The error this build's `verify` gives for `proof` with the circuit's public inputs.
    fn unit_verify_proof(&self, proof: &[u8]) -> VerifyError;

    fn delta(&self, public_inputs: &[u8], beta: &Fr, gamma: &Fr) -> Result<Fr, VerifyError>;
}

impl HarnessExt for Harness {
    fn unit_verifier(&self) -> UltraHonkVerifier {
        UltraHonkVerifier::new(
            &self.env,
            self.verifier.flavour().into(),
            &self.bytes(&self.fixture.vk),
        )
        .unwrap()
    }

    fn vk_hash(&self) -> Fr {
        Fr::from_array(&self.env, &self.unit_verifier().vk_hash())
    }

    fn transcript_of(&self, proof: &Proof, public_inputs: &[u8], vk_hash: &Fr) -> Transcript {
        generate_transcript(
            &self.env,
            proof,
            &self.bytes(public_inputs),
            vk_hash,
            self.log_n(),
        )
    }

    fn transcript(&self) -> Transcript {
        self.transcript_of(&self.proof(), &self.fixture.public_inputs, &self.vk_hash())
    }

    fn load(&self, proof: &[u8]) -> Result<Proof, VerifyError> {
        load_proof(
            &self.env,
            self.verifier.flavour().into(),
            self.log_n(),
            &self.bytes(proof),
        )
    }

    fn proof(&self) -> Proof {
        self.load(&self.fixture.proof).unwrap()
    }

    fn unit_verify_proof(&self, proof: &[u8]) -> VerifyError {
        self.unit_verifier()
            .verify(&self.bytes(proof), &self.bytes(&self.fixture.public_inputs))
            .unwrap_err()
    }

    fn delta(&self, public_inputs: &[u8], beta: &Fr, gamma: &Fr) -> Result<Fr, VerifyError> {
        compute_public_input_delta(
            &self.env,
            &self.bytes(public_inputs),
            &self.proof().pairing_point_object,
            beta,
            gamma,
            self.unit_verifier().vk().pub_inputs_offset,
        )
    }
}

/// Inputs where every value the stage reads at `log_n` is zero or the point
/// at infinity, and every value it must not read (rounds and Gemini
/// evaluations from `log_n` on, the slots past the flavour's row width, the
/// masking and Libra polynomial evaluations) is a distinct non-zero filler,
/// and every fold commitment from `log_n - 1` on is the generator, so reading
/// one changes the result.
pub(crate) fn zero_inputs(
    env: &Env,
    flavour: Flavour,
    log_n: usize,
) -> (Proof, Transcript, VerificationKey) {
    let filler = Cell::new(0xdead_0000u64);
    let unread = || {
        filler.set(filler.get() + 1);
        Fr::from_u64(env, filler.get())
    };
    let zero = || Fr::zero(env);
    let width = flavour.batched_relation_partial_length();
    let sumcheck_univariates = array::from_fn(|r| {
        array::from_fn(|j| {
            if r < log_n && j < width {
                zero()
            } else {
                unread()
            }
        })
    });
    let per_round = || -> [Fr; CONST_PROOF_SIZE_LOG_N] {
        array::from_fn(|r| if r < log_n { zero() } else { unread() })
    };
    let zk = match flavour {
        Flavour::NonZk => None,
        Flavour::Zk => Some(ZkProof {
            gemini_masking_poly: G1Point::infinity(env),
            gemini_masking_eval: unread(),
            libra_commitments: array::from_fn(|_| G1Point::infinity(env)),
            libra_sum: zero(),
            libra_evaluation: zero(),
            libra_poly_evals: array::from_fn(|_| unread()),
        }),
    };
    let proof = Proof {
        pairing_point_object: Fr::zero_array(env),
        w1: G1Point::infinity(env),
        w2: G1Point::infinity(env),
        w3: G1Point::infinity(env),
        w4: G1Point::infinity(env),
        lookup_read_counts: G1Point::infinity(env),
        lookup_read_tags: G1Point::infinity(env),
        lookup_inverses: G1Point::infinity(env),
        z_perm: G1Point::infinity(env),
        sumcheck_univariates,
        sumcheck_evaluations: Fr::zero_array(env),
        gemini_fold_comms: array::from_fn(|i| {
            if i + 1 < log_n {
                G1Point::infinity(env)
            } else {
                G1Point::generator(env)
            }
        }),
        gemini_a_evaluations: per_round(),
        shplonk_q: G1Point::infinity(env),
        kzg_quotient: G1Point::infinity(env),
        zk,
    };
    let tp = Transcript {
        rel_params: RelationParameters {
            eta: zero(),
            rom_logup_gamma: zero(),
            beta: zero(),
            gamma: zero(),
            public_inputs_delta: zero(),
        },
        alphas: Fr::zero_array(env),
        gate_challenges: per_round(),
        libra_challenge: flavour.is_zk().then(zero),
        sumcheck_u_challenges: per_round(),
        rho: zero(),
        gemini_r: zero(),
        shplonk_nu: zero(),
        shplonk_z: zero(),
    };
    let vk = VerificationKey {
        log_circuit_size: log_n as u64,
        num_public_inputs: 0,
        pub_inputs_offset: 0,
        commitments: array::from_fn(|_| G1Point::infinity(env)),
    };
    (proof, tp, vk)
}

/// bb's proof and key, read by `load_proof` and `load_vk_from_bytes`, and
/// bb's challenges. The transcript slots from round `log_n` on keep the
/// fillers of `zero_inputs`.
pub(crate) fn reference_inputs(
    env: &Env,
    f: &Fixture,
    flavour: Flavour,
) -> (Proof, Transcript, VerificationKey) {
    let r = &f.bb_values;
    let log_n = r.log_n();
    let proof =
        load_proof(env, flavour, log_n, &Bytes::from_slice(env, &f.proof)).expect("bb's proof");
    let vk = load_vk_from_bytes(env, &Bytes::from_slice(env, &f.vk)).expect("bb's key");
    let (_, mut tp, _) = zero_inputs(env, flavour, log_n);
    let fr = |w: &[u8; 32]| Fr::from_array(env, w);

    let alphas = r.words("challenges.alphas");
    tp.alphas = array::from_fn(|i| fr(&alphas[i]));
    for (slot, w) in tp
        .gate_challenges
        .iter_mut()
        .zip(&r.words("challenges.gateChallenges"))
    {
        *slot = fr(w);
    }
    for (slot, w) in tp
        .sumcheck_u_challenges
        .iter_mut()
        .zip(&r.words("challenges.sumCheckUChallenges"))
    {
        *slot = fr(w);
    }
    tp.rel_params = RelationParameters {
        eta: fr(&r.word("challenges.eta")),
        rom_logup_gamma: fr(&r.word("challenges.romLogupGamma")),
        beta: fr(&r.word("challenges.beta")),
        gamma: fr(&r.word("challenges.gamma")),
        public_inputs_delta: fr(&r.word("publicInputsDelta")),
    };
    if flavour.is_zk() {
        tp.libra_challenge = Some(fr(&r.word("challenges.libraChallenge")));
    }
    tp.rho = fr(&r.word("challenges.rho"));
    tp.gemini_r = fr(&r.word("challenges.geminiR"));
    tp.shplonk_nu = fr(&r.word("challenges.shplonkNu"));
    tp.shplonk_z = fr(&r.word("challenges.shplonkZ"));
    (proof, tp, vk)
}

#[test]
fn constants_match_types() {
    use crate::types;
    use ultrahonk_test_utils as tu;
    let be = U256::from_be_bytes;
    assert_eq!(tu::BN254_FR_MODULUS, be(types::BN254_FR_MODULUS_BE));
    assert_eq!(tu::BN254_FP_MODULUS, be(types::BN254_FP_MODULUS_BE));
    assert_eq!(tu::WORD, types::FIELD_ELEMENT_SIZE);
    assert_eq!(
        tu::BATCHED_RELATION_PARTIAL_LENGTH,
        types::BATCHED_RELATION_PARTIAL_LENGTH
    );
    assert_eq!(
        tu::ZK_BATCHED_RELATION_PARTIAL_LENGTH,
        types::ZK_BATCHED_RELATION_PARTIAL_LENGTH
    );
    assert_eq!(tu::NUMBER_OF_ENTITIES, types::NUMBER_OF_ENTITIES);
    assert_eq!(tu::NUMBER_OF_ENTITIES_ZK, types::NUMBER_OF_ENTITIES_ZK);
    assert_eq!(
        tu::NUMBER_OF_PRECOMPUTED_ENTITIES,
        types::NUMBER_OF_PRECOMPUTED_ENTITIES
    );
    assert_eq!(tu::PAIRING_POINTS_SIZE, types::PAIRING_POINTS_SIZE);
    assert_eq!(tu::LIBRA_EVALUATIONS, types::LIBRA_EVALUATIONS);
}
