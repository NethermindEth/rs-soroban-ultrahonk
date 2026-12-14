//! Inputs shared by the stage unit tests, and the bridge to `ultrahonk-test-utils`.
//!
//! The dev-dependency builds a second copy of this crate, so its `Flavour`
//! is a different type from `crate::Flavour`.

use core::{array, cell::Cell};

use crate::{
    field::Fr,
    types::{
        G1Point, Proof, RelationParameters, Transcript, VerificationKey, ZkProof,
        CONST_PROOF_SIZE_LOG_N, FIELD_ELEMENT_SIZE, GROUP_ELEMENT_SIZE, NUMBER_OF_ALPHAS,
        NUMBER_OF_ENTITIES_ZK, NUMBER_OF_WITNESS_ENTITIES, NUM_MASKING_POLYNOMIALS,
        PAIRING_POINTS_SIZE,
    },
    Flavour,
};
use soroban_sdk::Env;
use ultrahonk_test_utils::{Fixture, Flavour as FixtureFlavour};

impl From<FixtureFlavour> for crate::Flavour {
    fn from(flavour: FixtureFlavour) -> Self {
        match flavour {
            FixtureFlavour::NonZk => Self::NonZk,
            FixtureFlavour::Zk => Self::Zk,
        }
    }
}

// Proof byte offsets, as in bb's `loadProof`. A ZK proof adds the Gemini masking and
// Libra[0] commitments, then `libraSum`, ahead of the univariates.
const LIBRA_SUM: usize = PAIRING_POINTS_SIZE * FIELD_ELEMENT_SIZE
    + (NUMBER_OF_WITNESS_ENTITIES + 2) * GROUP_ELEMENT_SIZE;

fn sumcheck_univariate(flavour: Flavour, round: usize, j: usize) -> usize {
    let start = match flavour {
        Flavour::NonZk => {
            PAIRING_POINTS_SIZE * FIELD_ELEMENT_SIZE
                + NUMBER_OF_WITNESS_ENTITIES * GROUP_ELEMENT_SIZE
        }
        Flavour::Zk => LIBRA_SUM + FIELD_ELEMENT_SIZE,
    };
    start + FIELD_ELEMENT_SIZE * (flavour.batched_relation_partial_length() * round + j)
}

/// bb's `sumcheckEvaluations[i]`, after the `log_n` rounds. In ZK, index 0 is the masking
/// evaluation and `libraEvaluation` follows the `NUMBER_OF_ENTITIES_ZK` evaluations.
pub(crate) fn sumcheck_evaluation(flavour: Flavour, log_n: usize, i: usize) -> usize {
    sumcheck_univariate(flavour, log_n, 0) + FIELD_ELEMENT_SIZE * i
}

pub(crate) fn word(env: &Env, bytes: &[u8], offset: usize) -> Fr {
    Fr::from_array(
        env,
        bytes[offset..offset + FIELD_ELEMENT_SIZE]
            .try_into()
            .unwrap(),
    )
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

/// `zero_inputs` with the first `log_n` rounds, the evaluations, the ZK
/// values and the challenges taken from the proof bytes and bb's reference
/// values.
pub(crate) fn reference_inputs(
    env: &Env,
    f: &Fixture,
    flavour: Flavour,
) -> (Proof, Transcript, VerificationKey) {
    let r = &f.reference;
    let log_n = r.log_n();
    let (mut proof, mut tp, vk) = zero_inputs(env, flavour, log_n);
    let fr = |w: &[u8; 32]| Fr::from_array(env, w);
    let evaluation = |i| word(env, &f.proof, sumcheck_evaluation(flavour, log_n, i));

    for (round, row) in proof
        .sumcheck_univariates
        .iter_mut()
        .take(log_n)
        .enumerate()
    {
        for (j, value) in row
            .iter_mut()
            .take(flavour.batched_relation_partial_length())
            .enumerate()
        {
            *value = word(env, &f.proof, sumcheck_univariate(flavour, round, j));
        }
    }
    let masking = match flavour {
        Flavour::NonZk => 0,
        Flavour::Zk => NUM_MASKING_POLYNOMIALS,
    };
    proof.sumcheck_evaluations = array::from_fn(|k| evaluation(masking + k));
    if let Some(zk) = &mut proof.zk {
        zk.libra_sum = word(env, &f.proof, LIBRA_SUM);
        zk.gemini_masking_eval = evaluation(0);
        zk.libra_evaluation = evaluation(NUMBER_OF_ENTITIES_ZK);
        tp.libra_challenge = Some(fr(&r.word("challenges.libraChallenge")));
    }

    let alphas = r.words("challenges.alphas");
    assert_eq!(alphas.len(), NUMBER_OF_ALPHAS);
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
            assert_eq!(
                flavour.proof_bytes(fixture.reference.log_n()),
                fixture.proof.len()
            );
        }
    }
}
