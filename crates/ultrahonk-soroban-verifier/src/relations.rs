//! Tests of the relations of `ultrahonk_core` against bb's reference values.

#[cfg(test)]
mod tests {
    use crate::{
        field::Fr,
        types::{
            RelationParameters, Wire, FIELD_ELEMENT_SIZE, NUMBER_OF_ALPHAS, NUMBER_OF_ENTITIES,
            NUMBER_OF_WITNESS_ENTITIES, NUM_MASKING_POLYNOMIALS, PAIRING_POINTS_SIZE,
        },
        Flavour,
    };
    use ultrahonk_core::relations::accumulate_relation_evaluations;
    use ultrahonk_core::types::NUMBER_OF_SUBRELATIONS;
    use ultrahonk_test_utils::{circuits, BbValues, Fixture, Flavour as FixtureFlavour};

    /// Reads the 41 relation inputs from the proof bytes, where bb `loadProof` puts them, and the
    /// relation parameters and pow from the reference values.
    fn inputs(
        fixture: &Fixture,
        flavour: Flavour,
    ) -> ([Fr; NUMBER_OF_ENTITIES], RelationParameters, Fr) {
        let log_n = fixture.bb_values.log_n();
        // ZK adds the Gemini masking and Libra[0] commitments, libraSum, and the masking evaluation.
        let words_before = match flavour {
            Flavour::NonZk => PAIRING_POINTS_SIZE + 2 * NUMBER_OF_WITNESS_ENTITIES,
            Flavour::Zk => {
                PAIRING_POINTS_SIZE
                    + 2 * (NUMBER_OF_WITNESS_ENTITIES + 2)
                    + 1
                    + NUM_MASKING_POLYNOMIALS
            }
        } + flavour.batched_relation_partial_length() * log_n;
        let p = core::array::from_fn(|i| {
            let start = (words_before + i) * FIELD_ELEMENT_SIZE;
            let word = fixture.proof[start..start + FIELD_ELEMENT_SIZE]
                .try_into()
                .unwrap();
            Fr::from_array(&word)
        });

        let fr = |path: &str| Fr::from_array(&fixture.bb_values.word(path));
        let rp = RelationParameters {
            eta: fr("challenges.eta"),
            rom_logup_gamma: fr("challenges.romLogupGamma"),
            beta: fr("challenges.beta"),
            gamma: fr("challenges.gamma"),
            public_inputs_delta: fr("publicInputsDelta"),
        };
        (p, rp, fr("sumcheck.powPartialEvaluation"))
    }

    fn alphas(bb_values: &BbValues) -> [Fr; NUMBER_OF_ALPHAS] {
        let words = bb_values.words("challenges.alphas");
        assert_eq!(words.len(), NUMBER_OF_ALPHAS);
        core::array::from_fn(|i| Fr::from_array(&words[i]))
    }

    /// All-zero relation parameters, pow = 5 and `alphas[i] = 2 + i`.
    fn hand_inputs() -> (RelationParameters, Fr, [Fr; NUMBER_OF_ALPHAS]) {
        let zero = Fr::ZERO;
        let rp = RelationParameters {
            eta: zero.clone(),
            rom_logup_gamma: zero.clone(),
            beta: zero.clone(),
            gamma: zero.clone(),
            public_inputs_delta: zero,
        };
        let alphas = core::array::from_fn(|i| Fr::from_u64(2 + i as u64));
        (rp, Fr::from_u64(5), alphas)
    }

    /// Recovers every slot through the batched sum: slot 0 with all alphas zero, slot k with
    /// `alphas[k - 1] = 1` and the others zero, minus slot 0.
    fn slots(
        p: &[Fr; NUMBER_OF_ENTITIES],
        rp: &RelationParameters,
        pow: &Fr,
    ) -> [Fr; NUMBER_OF_SUBRELATIONS] {
        let zeros = Fr::zero_array::<NUMBER_OF_ALPHAS>();
        let batch =
            |alphas: &[Fr; NUMBER_OF_ALPHAS]| accumulate_relation_evaluations(p, rp, alphas, pow);
        let slot_0 = batch(&zeros);
        core::array::from_fn(|k| {
            if k == 0 {
                return slot_0.clone();
            }
            let mut alphas = zeros.clone();
            alphas[k - 1] = Fr::ONE;
            batch(&alphas) - &slot_0
        })
    }

    #[test]
    fn subrelations_match_bb() {
        for flavour in FixtureFlavour::all() {
            let mut non_zero = [false; NUMBER_OF_SUBRELATIONS];
            for circuit in circuits() {
                let fixture = Fixture::load(&circuit, flavour);
                let (p, rp, pow) = inputs(&fixture, flavour.into());
                let actual = slots(&p, &rp, &pow);
                let expected = fixture.bb_values.words("sumcheck.subrelations");
                assert_eq!(expected.len(), NUMBER_OF_SUBRELATIONS);
                for k in 0..NUMBER_OF_SUBRELATIONS {
                    assert_eq!(
                        actual[k].to_bytes(),
                        expected[k],
                        "{circuit} {flavour:?} slot {k}"
                    );
                    non_zero[k] |= !actual[k].is_zero();
                }
            }
            for (k, seen) in non_zero.into_iter().enumerate() {
                assert!(seen, "{flavour:?} slot {k} is zero on every circuit");
            }
        }
    }

    #[test]
    fn batched_sum_matches_bb() {
        for circuit in circuits() {
            for flavour in FixtureFlavour::all() {
                let fixture = Fixture::load(&circuit, flavour);
                let (p, rp, pow) = inputs(&fixture, flavour.into());
                let alphas = alphas(&fixture.bb_values);
                assert_eq!(
                    accumulate_relation_evaluations(&p, &rp, &alphas, &pow).to_bytes(),
                    fixture.bb_values.word("sumcheck.grandHonkRelationSum"),
                    "{circuit} {flavour:?}"
                );
            }
        }
    }

    /// The relation-level counterpart of bb's `testRevertSumcheckFailedFinalCheck`, which adds 1 to
    /// the last sumcheck evaluation, `Z_PERM_SHIFT`.
    #[test]
    fn z_perm_shift_plus_one_changes_slots_0_and_1() {
        for flavour in FixtureFlavour::all() {
            let fixture = Fixture::load_default(flavour);
            let (mut p, rp, pow) = inputs(&fixture, flavour.into());
            p[Wire::ZPermShift.index()] = &p[Wire::ZPermShift.index()] + &Fr::ONE;
            let actual = slots(&p, &rp, &pow);
            let expected = fixture.bb_values.words("sumcheck.subrelations");
            for k in 0..NUMBER_OF_SUBRELATIONS {
                let changed = actual[k].to_bytes() != expected[k];
                assert_eq!(changed, k < 2, "{flavour:?} slot {k}");
            }
            let alphas = alphas(&fixture.bb_values);
            assert_ne!(
                accumulate_relation_evaluations(&p, &rp, &alphas, &pow).to_bytes(),
                fixture.bb_values.word("sumcheck.grandHonkRelationSum"),
                "{flavour:?}"
            );
        }
    }

    #[test]
    fn nonzero_initial_z_perm_is_rejected_by_slot_2() {
        let (rp, pow, alphas) = hand_inputs();
        // gamma = 0 makes both grand products zero, so slot 0 stays zero.
        for (z_perm, slot_2, sum) in [(7, 105, 315), (0, 0, 0)] {
            let mut p = Fr::zero_array::<NUMBER_OF_ENTITIES>();
            p[Wire::LagrangeFirst.index()] = Fr::from_u64(3);
            p[Wire::ZPerm.index()] = Fr::from_u64(z_perm);
            let mut expected = Fr::zero_array::<NUMBER_OF_SUBRELATIONS>();
            expected[2] = Fr::from_u64(slot_2);
            assert_eq!(slots(&p, &rp, &pow), expected, "z_perm {z_perm}");
            assert_eq!(
                accumulate_relation_evaluations(&p, &rp, &alphas, &pow),
                Fr::from_u64(sum),
                "z_perm {z_perm}"
            );
        }
    }

    #[test]
    fn non_boolean_read_tag_is_rejected_by_slot_5() {
        let (rp, pow, alphas) = hand_inputs();
        let rp = RelationParameters {
            gamma: Fr::ONE,
            ..rp
        };
        // With q_lookup = 0, lookup_term = table_term = 1 and inverse = tag keep slots 3 and 4 at zero.
        for (tag, slot_5, sum) in [(3, 30, 180), (1, 0, 0), (0, 0, 0)] {
            let mut p = Fr::zero_array::<NUMBER_OF_ENTITIES>();
            p[Wire::LookupReadTags.index()] = Fr::from_u64(tag);
            p[Wire::LookupInverses.index()] = Fr::from_u64(tag);
            let mut expected = Fr::zero_array::<NUMBER_OF_SUBRELATIONS>();
            expected[5] = Fr::from_u64(slot_5);
            assert_eq!(slots(&p, &rp, &pow), expected, "tag {tag}");
            assert_eq!(
                accumulate_relation_evaluations(&p, &rp, &alphas, &pow),
                Fr::from_u64(sum),
                "tag {tag}"
            );
        }
    }

    #[test]
    fn non_boolean_ram_access_is_rejected_by_slot_14() {
        let (rp, pow, alphas) = hand_inputs();
        // eta = 0 and the other wires zero give access_type = w4: slot 14 = w4·(w4 − 1)·3·(7·5).
        for (w4, slot_14, sum) in [(2, 210, 3150), (1, 0, 0), (0, 0, 0)] {
            let mut p = Fr::zero_array::<NUMBER_OF_ENTITIES>();
            p[Wire::Qo.index()] = Fr::from_u64(3);
            p[Wire::QMemory.index()] = Fr::from_u64(7);
            p[Wire::W4.index()] = Fr::from_u64(w4);
            let mut expected = Fr::zero_array::<NUMBER_OF_SUBRELATIONS>();
            expected[14] = Fr::from_u64(slot_14);
            assert_eq!(slots(&p, &rp, &pow), expected, "w4 {w4}");
            assert_eq!(
                accumulate_relation_evaluations(&p, &rp, &alphas, &pow),
                Fr::from_u64(sum),
                "w4 {w4}"
            );
        }
    }

    #[test]
    fn pow_scales_rom_logup_slot_20_but_not_slot_21() {
        let (rp, pow, alphas) = hand_inputs();
        let rp = RelationParameters {
            rom_logup_gamma: Fr::ONE,
            ..rp
        };
        // q_logup_read = q4, denom = 1: slot 20 = q4·(w4 − 1)·(7·5), slot 21 = q4·w4·7.
        for (q4, w4, slot_20, slot_21, sum) in
            [(1, 1, 0, 7, 154), (1, 2, 35, 14, 1043), (0, 2, 0, 0, 0)]
        {
            let mut p = Fr::zero_array::<NUMBER_OF_ENTITIES>();
            p[Wire::Q4.index()] = Fr::from_u64(q4);
            p[Wire::QMemory.index()] = Fr::from_u64(7);
            p[Wire::W4.index()] = Fr::from_u64(w4);
            let mut expected = Fr::zero_array::<NUMBER_OF_SUBRELATIONS>();
            expected[20] = Fr::from_u64(slot_20);
            expected[21] = Fr::from_u64(slot_21);
            assert_eq!(slots(&p, &rp, &pow), expected, "q4 {q4} w4 {w4}");
            assert_eq!(
                accumulate_relation_evaluations(&p, &rp, &alphas, &pow),
                Fr::from_u64(sum),
                "q4 {q4} w4 {w4}"
            );
        }
    }
}
