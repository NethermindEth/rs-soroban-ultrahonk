//! Helpers shared by the unit tests, and the bridge to `ultrahonk-test-utils`.
//!
//! The dev-dependency builds a second copy of this crate, so its `Flavour`
//! is a different type from `crate::Flavour`.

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
    Flavour, VerifyError,
};
use soroban_sdk::{Bytes, Env};
use ultrahonk_test_utils::{Fixture, Flavour as FixtureFlavour, Harness};

impl From<FixtureFlavour> for crate::Flavour {
    fn from(flavour: FixtureFlavour) -> Self {
        match flavour {
            FixtureFlavour::NonZk => Self::NonZk,
            FixtureFlavour::Zk => Self::Zk,
        }
    }
}

impl From<crate::Flavour> for FixtureFlavour {
    fn from(flavour: crate::Flavour) -> Self {
        match flavour {
            crate::Flavour::NonZk => Self::NonZk,
            crate::Flavour::Zk => Self::Zk,
        }
    }
}

/// Methods of the test-utils [`Harness`] that return types of this test build of the
/// crate, which test-utils cannot name because it links the normal build.
pub(crate) trait HarnessExt {
    /// The circuit's key as `load_vk_from_bytes` reads it.
    fn vk(&self) -> VerificationKey;

    /// The key's hash as a field element.
    fn vk_hash(&self) -> Fr;

    fn transcript_of(&self, proof: &Proof, public_inputs: &[u8], vk_hash: &Fr) -> Transcript;

    fn transcript(&self) -> Transcript;

    /// `proof` as `load_proof` reads it for this circuit's flavour and size.
    fn load(&self, proof: &[u8]) -> Result<Proof, VerifyError>;

    /// The circuit's proof as `load_proof` reads it.
    fn proof(&self) -> Proof;

    fn delta(&self, public_inputs: &[u8], beta: &Fr, gamma: &Fr) -> Result<Fr, VerifyError>;
}

impl HarnessExt for Harness {
    fn vk(&self) -> VerificationKey {
        load_vk_from_bytes(&self.env, &self.bytes(&self.fixture.vk)).unwrap()
    }

    fn vk_hash(&self) -> Fr {
        Fr::from_array(&self.env, &self.verifier.vk_hash().to_bytes())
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

    fn delta(&self, public_inputs: &[u8], beta: &Fr, gamma: &Fr) -> Result<Fr, VerifyError> {
        compute_public_input_delta(
            &self.env,
            &self.bytes(public_inputs),
            &self.proof().pairing_point_object,
            beta,
            gamma,
            self.vk().pub_inputs_offset,
        )
    }
}

/// Inputs where every value the stage reads at `log_n` is zero or the point
/// at infinity, and every value it must not read (rounds and Gemini
/// evaluations from `log_n` on, the slots past the flavour's row width, and,
/// in sumcheck, the masking and Libra polynomial evaluations) is a distinct
/// non-zero filler, and every fold commitment from `log_n - 1` on is the
/// generator, so reading one changes the result.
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
    let r = &f.reference;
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

mod tests {
    use super::FixtureFlavour;
    use crate::Flavour;
    use ultrahonk_test_utils::Fixture;

    #[test]
    fn fixture_flavours_convert() {
        for (fixture_flavour, flavour) in [
            (FixtureFlavour::NonZk, Flavour::NonZk),
            (FixtureFlavour::Zk, Flavour::Zk),
        ] {
            let fixture = Fixture::load("simple_circuit", fixture_flavour);
            assert_eq!(Flavour::from(fixture_flavour), flavour);
            assert_eq!(FixtureFlavour::from(flavour), fixture_flavour);
            assert_eq!(
                flavour.proof_bytes(fixture.reference.log_n()),
                fixture.proof.len()
            );
        }
    }
}
