//! The relations against the subrelation values bb computes for every committed proof.

use soroban_sdk::Env;
use ultrahonk_soroban_verifier::{
    field::Fr,
    relations::accumulate_relation_evaluations,
    types::{
        RelationParameters, Wire, FIELD_ELEMENT_SIZE, NUMBER_OF_ALPHAS, NUMBER_OF_ENTITIES,
        NUMBER_OF_SUBRELATIONS, NUMBER_OF_WITNESS_ENTITIES, NUM_MASKING_POLYNOMIALS,
        PAIRING_POINTS_SIZE,
    },
};
use ultrahonk_test_utils::{Fixture, Flavour, Reference};

const CIRCUITS: [&str; 9] = [
    "coverage",
    "fib_chain",
    "identity",
    "lookup_heavy",
    "many_pubs",
    "range_heavy",
    "simple_circuit",
    "small_circuit",
    "tornado",
];

const FLAVOURS: [Flavour; 2] = [Flavour::NonZk, Flavour::Zk];

/// Every slot except 22 (NNF).
const CHECKED_SLOTS: [usize; 30] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26,
    27, 28, 29, 30,
];

/// Reads the 41 relation inputs from the proof bytes, where bb `loadProof` puts them, and the
/// relation parameters and pow from the reference values.
fn inputs(
    env: &Env,
    fixture: &Fixture,
    flavour: Flavour,
) -> ([Fr; NUMBER_OF_ENTITIES], RelationParameters, Fr) {
    let log_n = fixture.reference.log_n();
    // ZK adds the Gemini masking and Libra[0] commitments, libraSum, and the masking evaluation.
    let words_before = match flavour {
        Flavour::NonZk => PAIRING_POINTS_SIZE + 2 * NUMBER_OF_WITNESS_ENTITIES,
        Flavour::Zk => {
            PAIRING_POINTS_SIZE + 2 * (NUMBER_OF_WITNESS_ENTITIES + 2) + 1 + NUM_MASKING_POLYNOMIALS
        }
    } + flavour.batched_relation_partial_length() * log_n;
    let p = core::array::from_fn(|i| {
        let start = (words_before + i) * FIELD_ELEMENT_SIZE;
        let word = fixture.proof[start..start + FIELD_ELEMENT_SIZE]
            .try_into()
            .unwrap();
        Fr::from_array(env, &word)
    });

    let fr = |path: &str| Fr::from_array(env, &fixture.reference.word(path));
    let rp = RelationParameters {
        eta: fr("challenges.eta"),
        rom_logup_gamma: fr("challenges.romLogupGamma"),
        beta: fr("challenges.beta"),
        gamma: fr("challenges.gamma"),
        public_inputs_delta: fr("publicInputsDelta"),
    };
    (p, rp, fr("sumcheck.powPartialEvaluation"))
}

fn alphas(env: &Env, reference: &Reference) -> [Fr; NUMBER_OF_ALPHAS] {
    let words = reference.words("challenges.alphas");
    core::array::from_fn(|i| Fr::from_array(env, &words[i]))
}

/// All-zero relation parameters, pow = 5 and `alphas[i] = 2 + i`.
fn hand_inputs(env: &Env) -> (RelationParameters, Fr, [Fr; NUMBER_OF_ALPHAS]) {
    let zero = Fr::zero(env);
    let rp = RelationParameters {
        eta: zero.clone(),
        rom_logup_gamma: zero.clone(),
        beta: zero.clone(),
        gamma: zero.clone(),
        public_inputs_delta: zero,
    };
    let alphas = core::array::from_fn(|i| Fr::from_u64(env, 2 + i as u64));
    (rp, Fr::from_u64(env, 5), alphas)
}

/// Recovers every slot through the batched sum: slot 0 with all alphas zero, slot k with
/// `alphas[k - 1] = 1` and the others zero, minus slot 0.
fn slots(
    env: &Env,
    p: &[Fr; NUMBER_OF_ENTITIES],
    rp: &RelationParameters,
    pow: &Fr,
) -> [Fr; NUMBER_OF_SUBRELATIONS] {
    let zeros = Fr::zero_array::<NUMBER_OF_ALPHAS>(env);
    let batch = |alphas: &[Fr; NUMBER_OF_ALPHAS]| {
        accumulate_relation_evaluations(env, p, rp, alphas, pow.clone())
    };
    let slot_0 = batch(&zeros);
    core::array::from_fn(|k| {
        if k == 0 {
            return slot_0.clone();
        }
        let mut alphas = zeros.clone();
        alphas[k - 1] = Fr::one(env);
        batch(&alphas) - &slot_0
    })
}

#[test]
fn subrelations_match_bb() {
    for circuit in CIRCUITS {
        for flavour in FLAVOURS {
            let env = Env::default();
            let fixture = Fixture::load(circuit, flavour);
            let (p, rp, pow) = inputs(&env, &fixture, flavour);
            let actual = slots(&env, &p, &rp, &pow);
            let expected = fixture.reference.words("sumcheck.subrelations");
            for k in CHECKED_SLOTS {
                assert_eq!(
                    actual[k].to_bytes(),
                    expected[k],
                    "{circuit} {flavour:?} slot {k}"
                );
            }
        }
    }
}

#[test]
fn batched_sum_matches_bb() {
    // bb's slots 14-22 (memory, ROM LogUp, NNF) are non-zero only on coverage.
    for circuit in CIRCUITS.into_iter().filter(|&c| c != "coverage") {
        for flavour in FLAVOURS {
            let env = Env::default();
            let fixture = Fixture::load(circuit, flavour);
            let (p, rp, pow) = inputs(&env, &fixture, flavour);
            let alphas = alphas(&env, &fixture.reference);
            assert_eq!(
                accumulate_relation_evaluations(&env, &p, &rp, &alphas, pow).to_bytes(),
                fixture.reference.word("sumcheck.grandHonkRelationSum"),
                "{circuit} {flavour:?}"
            );
        }
    }
}

/// The relation-level counterpart of bb's `testRevertSumcheckFailedFinalCheck`, which adds 1 to
/// the last sumcheck evaluation, `Z_PERM_SHIFT`.
#[test]
fn z_perm_shift_plus_one_changes_slots_0_and_1() {
    for flavour in FLAVOURS {
        let env = Env::default();
        let fixture = Fixture::load("simple_circuit", flavour);
        let (mut p, rp, pow) = inputs(&env, &fixture, flavour);
        p[Wire::ZPermShift.index()] = &p[Wire::ZPermShift] + &Fr::one(&env);
        let actual = slots(&env, &p, &rp, &pow);
        let expected = fixture.reference.words("sumcheck.subrelations");
        for k in CHECKED_SLOTS {
            let changed = actual[k].to_bytes() != expected[k];
            assert_eq!(changed, k < 2, "{flavour:?} slot {k}");
        }
        let alphas = alphas(&env, &fixture.reference);
        assert_ne!(
            accumulate_relation_evaluations(&env, &p, &rp, &alphas, pow).to_bytes(),
            fixture.reference.word("sumcheck.grandHonkRelationSum"),
            "{flavour:?}"
        );
    }
}

#[test]
fn nonzero_initial_z_perm_is_rejected_by_slot_2() {
    let env = Env::default();
    let (rp, pow, alphas) = hand_inputs(&env);
    // gamma = 0 makes both grand products zero, so slot 0 stays zero.
    for (z_perm, slot_2, sum) in [(7, 105, 315), (0, 0, 0)] {
        let mut p = Fr::zero_array::<NUMBER_OF_ENTITIES>(&env);
        p[Wire::LagrangeFirst.index()] = Fr::from_u64(&env, 3);
        p[Wire::ZPerm.index()] = Fr::from_u64(&env, z_perm);
        let mut expected = Fr::zero_array::<NUMBER_OF_SUBRELATIONS>(&env);
        expected[2] = Fr::from_u64(&env, slot_2);
        assert_eq!(slots(&env, &p, &rp, &pow), expected, "z_perm {z_perm}");
        assert_eq!(
            accumulate_relation_evaluations(&env, &p, &rp, &alphas, pow.clone()),
            Fr::from_u64(&env, sum),
            "z_perm {z_perm}"
        );
    }
}

#[test]
fn non_boolean_read_tag_is_rejected_by_slot_5() {
    let env = Env::default();
    let (rp, pow, alphas) = hand_inputs(&env);
    let rp = RelationParameters {
        gamma: Fr::one(&env),
        ..rp
    };
    // With q_lookup = 0, lookup_term = table_term = 1 and inverse = tag keep slots 3 and 4 at zero.
    for (tag, slot_5, sum) in [(3, 30, 180), (1, 0, 0), (0, 0, 0)] {
        let mut p = Fr::zero_array::<NUMBER_OF_ENTITIES>(&env);
        p[Wire::LookupReadTags.index()] = Fr::from_u64(&env, tag);
        p[Wire::LookupInverses.index()] = Fr::from_u64(&env, tag);
        let mut expected = Fr::zero_array::<NUMBER_OF_SUBRELATIONS>(&env);
        expected[5] = Fr::from_u64(&env, slot_5);
        assert_eq!(slots(&env, &p, &rp, &pow), expected, "tag {tag}");
        assert_eq!(
            accumulate_relation_evaluations(&env, &p, &rp, &alphas, pow.clone()),
            Fr::from_u64(&env, sum),
            "tag {tag}"
        );
    }
}

#[test]
fn non_boolean_ram_access_is_rejected_by_slot_14() {
    let env = Env::default();
    let (rp, pow, alphas) = hand_inputs(&env);
    // eta = 0 and the other wires zero give access_type = w4: slot 14 = w4·(w4 − 1)·3·(7·5).
    for (w4, slot_14, sum) in [(2, 210, 3150), (1, 0, 0), (0, 0, 0)] {
        let mut p = Fr::zero_array::<NUMBER_OF_ENTITIES>(&env);
        p[Wire::Qo.index()] = Fr::from_u64(&env, 3);
        p[Wire::QMemory.index()] = Fr::from_u64(&env, 7);
        p[Wire::W4.index()] = Fr::from_u64(&env, w4);
        let mut expected = Fr::zero_array::<NUMBER_OF_SUBRELATIONS>(&env);
        expected[14] = Fr::from_u64(&env, slot_14);
        assert_eq!(slots(&env, &p, &rp, &pow), expected, "w4 {w4}");
        assert_eq!(
            accumulate_relation_evaluations(&env, &p, &rp, &alphas, pow.clone()),
            Fr::from_u64(&env, sum),
            "w4 {w4}"
        );
    }
}

#[test]
fn pow_scales_rom_logup_slot_20_but_not_slot_21() {
    let env = Env::default();
    let (rp, pow, alphas) = hand_inputs(&env);
    let rp = RelationParameters {
        rom_logup_gamma: Fr::one(&env),
        ..rp
    };
    // q_logup_read = q4, denom = 1: slot 20 = q4·(w4 − 1)·(7·5), slot 21 = q4·w4·7.
    for (q4, w4, slot_20, slot_21, sum) in
        [(1, 1, 0, 7, 154), (1, 2, 35, 14, 1043), (0, 2, 0, 0, 0)]
    {
        let mut p = Fr::zero_array::<NUMBER_OF_ENTITIES>(&env);
        p[Wire::Q4.index()] = Fr::from_u64(&env, q4);
        p[Wire::QMemory.index()] = Fr::from_u64(&env, 7);
        p[Wire::W4.index()] = Fr::from_u64(&env, w4);
        let mut expected = Fr::zero_array::<NUMBER_OF_SUBRELATIONS>(&env);
        expected[20] = Fr::from_u64(&env, slot_20);
        expected[21] = Fr::from_u64(&env, slot_21);
        assert_eq!(slots(&env, &p, &rp, &pow), expected, "q4 {q4} w4 {w4}");
        assert_eq!(
            accumulate_relation_evaluations(&env, &p, &rp, &alphas, pow.clone()),
            Fr::from_u64(&env, sum),
            "q4 {q4} w4 {w4}"
        );
    }
}
