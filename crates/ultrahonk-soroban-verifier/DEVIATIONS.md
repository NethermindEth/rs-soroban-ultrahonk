# Deviations from Barretenberg

The Rust verifier follows Barretenberg 6.1.0's generated Solidity verifiers
for `UltraKeccakFlavor` and `UltraKeccakZKFlavor`. The reference templates
are [honk_contract.hpp](https://github.com/AztecProtocol/aztec-packages/blob/v6.1.0/barretenberg/cpp/src/barretenberg/dsl/acir_proofs/honk_contract.hpp)
and [honk_zk_contract.hpp](https://github.com/AztecProtocol/aztec-packages/blob/v6.1.0/barretenberg/cpp/src/barretenberg/dsl/acir_proofs/honk_zk_contract.hpp).

For a given circuit, key and flavour, single-proof verification accepts the
same proofs as bb. The errors can differ. A difference that is not listed
here is a bug.

## Reading the verification key

"The key loader" in this file is `UltraHonkVerifier::new`. A verifier read from
storage is not checked again: it relies on the contract to read only a verifier
that it stored itself.

| Where | bb 6.1 | This crate | Why the result is the same | Test |
| --- | --- | --- | --- | --- |
| Commitments at infinity | The key is a constant in the generated contract, and `verify` does not check its points. With all 28 commitments at infinity, it accepts an all-zero proof for any public inputs. bb's native verifier rejects that proof. | The key loader rejects a key with a sigma, ID or Lagrange commitment (`Wire::Sigma1` to `Wire::LagrangeLast`) at infinity, with `VkLoadError::InvalidPoint`. The other 18 commitments may be at infinity. | It is the same for every key bb generates. The sigma, ID and Lagrange polynomials are never zero, so their commitments are not at infinity. bb does commit to an unused selector or table as infinity, and such a key still loads. | `only_selectors_and_tables_may_be_at_infinity` and `every_fixture_vk_loads` in `src/vk.rs`, plus `key_with_every_commitment_at_infinity_is_rejected` in `tests/it/vk.rs` |

## Reading the proof

| Where | bb 6.1 | This crate | Why the result is the same | Test |
| --- | --- | --- | --- | --- |
| Proof length | `verify` compares the proof's length with `calculateProofSize(logN)` before it calls `loadProof`. | `proof::load_proof` makes the comparison itself, as its first step. `verify` calls `load_proof` before anything else. | It is the same comparison with the same outcome, a rejection. Only the function that holds it differs. | `a_proof_of_another_length_is_rejected` and `a_proof_of_the_other_flavour_is_rejected` in `tests/it/proof.rs`, `a_proof_for_another_circuit_size_is_rejected` in `src/proof.rs`, plus `the_proof_is_read_before_the_public_inputs` in `tests/it/public_inputs.rs` |
| Points in the proof | `bytesToG1Point` checks that both coordinates are below the base-field modulus. It does not check that the point is on the curve. An off-curve point fails later in the EVM precompiles, and `verify` reverts. | `proof::load_proof` checks the coordinates and also that the point is on the curve, for every point in the proof, and rejects with `VerifyError::InvalidPoint`. | bb never accepts a proof with an off-curve point either, so the same proofs are accepted. This crate rejects earlier and with an error. Without the check, the Soroban host would trap on such a point (audit finding L-04). | `an_invalid_point_is_rejected_in_every_slot` in `tests/it/proof.rs` |
| Points of the pairing-point object | `loadProof` checks all eight limb widths. At the end of the opening check, `verifyShplemini` skips the all-zero default. For any other pair it checks the coordinate bounds and rejects either point at infinity. The EVM precompiles check curve membership. | After checking all eight widths, `load_proof` validates both points. An invalid coordinate or off-curve point gives `InvalidPoint`. Exactly one point at infinity gives `PointAtInfinity`. | Both accept the all-zero default and require two finite, valid points for any other pair. Checking during loading rejects malformed pairs before sumcheck and avoids a Soroban host trap on invalid points. | `a_pairing_point_is_checked_like_every_other_point` in `src/proof.rs` and `a_pairing_point_limb_is_held_to_its_width` in `tests/it/proof.rs` |
| First error in a malformed proof | `loadProof` checks the eight limb widths and continues reading the proof. Conversion of the pairing points and rejection of infinity happen later in `verifyShplemini`. | After checking the widths, `load_proof` checks coordinate bounds and curve membership before rejecting a single point at infinity. It completes these checks before reading subsequent proof elements. | Both reject malformed pairs. An invalid point paired with infinity gives `InvalidPoint` here. A pairing-point error can also take precedence over a later parsing error that bb reports first. | `a_pairing_point_limb_is_held_to_its_width` and `a_pairing_point_error_precedes_a_later_error` in `tests/it/proof.rs`, plus `a_pairing_point_is_checked_like_every_other_point` in `src/proof.rs` |

## Public inputs and challenges

| Where | bb 6.1 | This crate | Why the result is the same | Test |
| --- | --- | --- | --- | --- |
| Public inputs below the scalar-field modulus | `generateEtaChallenge` checks each input while it copies it into the first hash. | `public_inputs::check_public_inputs` checks all of them before the transcript is started. | The same inputs are rejected, and the bytes that are hashed are the same. | `verify_rejects_a_public_input_at_or_above_r` in `tests/it/public_inputs.rs` |
| Public inputs as whole words | The inputs are a `bytes32[]`, which cannot hold part of a word. | The inputs are bytes, and `check_public_inputs` rejects a length that is not a multiple of 32. | No input bb can receive is rejected. | `verify_rejects_public_inputs_of_another_count` in `tests/it/public_inputs.rs` |
| Public-input count below eight | `publicInputsSize - PAIRING_POINTS_SIZE` underflows and `verify` reverts. | The key loader rejects such a key, and `check_public_inputs` subtracts with a check. | Both reject. | `public_input_count_below_8_is_rejected` in `tests/it/vk.rs` and `public_input_counts_below_eight_are_rejected` in `src/public_inputs.rs` |
| Offset of the public inputs | `verify` passes the literal 5 to `computePublicInputDelta`. | `verify` passes the offset stored in the key. | The key loader accepts only an offset of 5. | `offset_other_than_5_is_rejected` in `tests/it/vk.rs` |
| Hash function | The EVM's `keccak256`. | The Soroban host's `keccak256`. | It is the same function, and every challenge equals bb's. | `every_challenge_and_the_delta_equal_bbs` in `src/transcript.rs` |
| Round counts above 25 in internal helpers | `generateGateChallenges` and the ZK `checkEvalsConsistency` loop to the circuit's log n using fixed arrays. | `transcript.rs` caps the gate loop at 25, and `shplemini::consistency_evals` caps the ZK consistency check. Iteration over fixed arrays also limits the sumcheck and Gemini inputs to the available entries. A direct call with a larger count silently stops at those bounds. | The key loader rejects log n above 25 before `verify` can call these helpers. The opening claim checks the bound again before `check_evals_consistency`. | `log_n_above_25_is_rejected` in `tests/it/vk.rs` covers the public boundary. `a_transcript_is_derived_for_every_supported_size` in `src/transcript.rs` and `consistency_reads_exactly_log_n_rounds` in `src/shplemini.rs` exercise the upper limit of 25. |

## Sumcheck

| Where | bb 6.1 | This crate | Why the result is the same | Test |
| --- | --- | --- | --- | --- |
| Rounds | `$LOG_N` is an immutable that the constructor sets for one circuit. `verifySumcheck` runs `$LOG_N` rounds without a check. | `sumcheck::verify_sumcheck` reads `log_circuit_size` from the key and rejects a value outside 1 to 25 with `SumcheckFailed`. It converts the `u64` with `usize::try_from`, so no value truncates. | The key loader accepts only 1 to 25, so no loaded key fails here. Without the check, log n 0 would run no rounds and a larger value would run only 25, and on wasm32 the conversion would truncate 2^32 + 5 to 5. | `log_n_out_of_range_is_rejected` in `src/sumcheck.rs`, plus `log_n_zero_is_rejected` and `log_n_above_25_is_rejected` in `tests/it/vk.rs` |
| Flavour | Each flavour has its own contract: `honk_contract.hpp` takes a `Proof` and a `Transcript`, `honk_zk_contract.hpp` a `ZKProof` and a `ZKTranscript`. A proof of one flavour cannot meet a transcript of the other. | One `verify_sumcheck` serves both flavours. It rejects a ZK proof with a transcript that has no Libra challenge, and a non-ZK proof with a transcript that has one, with `SumcheckFailed`. | bb cannot receive such a pair. `transcript::generate_transcript` derives the Libra challenge exactly when the proof has its ZK part, so a transcript built from a proof always matches it. | `flavour_mismatch_is_rejected` in `src/sumcheck.rs`, plus `every_challenge_and_the_delta_equal_bbs` in `src/transcript.rs` |
| Barycentric inverses | `computeNextTargetSum` calls `invert` once for each of the 8 domain points (ZK: 9). Each call reverts with `InvertOfZero` on a zero. | `compute_next_target_sum` inverts the 8 (ZK: 9) denominators with one `field::batch_inverse`. A zero product gives `SumcheckFailed`. | Each denominator is a non-zero constant times `u − i`, so one is zero exactly when the challenge `u` is a domain point, and then the product is zero. The same challenges are rejected. Otherwise the batch inverses equal the separate ones, and every round target equals bb's. Only the error is different. | `compute_next_target_sum_rejects_domain_point_zero`, `compute_next_target_sum_rejects_domain_point_three`, `compute_next_target_sum_rejects_zero_denominator`, `compute_next_target_sum_rejects_domain_points_of_nine`, `barycentric_denominators_match_lagrange_formula`, `non_zk_sumcheck_matches_bb` and `zk_sumcheck_matches_bb` in `src/sumcheck.rs` |
| Row storage | `Proof.sumcheckUnivariates` holds 25 rows of 8 values, and `ZKProof.sumcheckUnivariates` 25 rows of 9. `loadProof` fills the first log n rows. | `Proof::sumcheck_univariates` holds 25 rows of 9 values for both flavours. `load_proof` fills the first log n rows, with 8 values each for non-ZK. Sumcheck reads those rows, and for non-ZK only the first 8 values of each. | Both read the same log n rows and the same values in each row. The ninth value of a non-ZK row stays zero, and neither sumcheck nor the transcript reads it. | `log_n_out_of_range_is_rejected`, `zk_row_disabling_at_small_log_n` and `non_zk_sumcheck_matches_bb` in `src/sumcheck.rs`, plus `unused_array_entries_are_zero` in `src/proof.rs` and `a_changed_element_moves_the_challenges_from_its_round_on` in `src/transcript.rs` |
| Masking evaluation | `ZKProof.sumcheckEvaluations` holds 42 values, with the Gemini masking evaluation at index 0. `verifySumcheck` copies indices 1 to 41 into a new array for the relations. | `load_proof` reads the masking evaluation into `ZkProof::gemini_masking_eval` and the next 41 values into `Proof::sumcheck_evaluations`. Sumcheck passes `sumcheck_evaluations` to the relations and does not read the masking evaluation. | The relations get the same 41 values. The transcript hashes the masking evaluation first and then the 41, so the hashed bytes are bb's. | `zk_masking_evaluation_is_not_read` in `src/sumcheck.rs`, plus `elements_are_read_from_bbs_positions` in `src/proof.rs` and `every_challenge_and_the_delta_equal_bbs` in `src/transcript.rs` |

## The Shplemini opening claim

| Where | bb 6.1 | This crate | Why the result is the same | Test |
| --- | --- | --- | --- | --- |
| Circuit size | `$LOG_N` is an immutable that the constructor sets for one circuit. `verifyShplemini` uses it without a check. | `shplemini::batch_opening_claim` reads `log_circuit_size` from the key and rejects a value outside 1 to 25 with `ShpleminiFailed`. It converts the `u64` with `usize::try_from`, so no value truncates. | The key loader accepts only 1 to 25, so no loaded key fails here. | `log_n_out_of_range_is_rejected` in `src/shplemini.rs` |
| Inversions | `verifyShplemini` and `computeFoldPosEvaluations` call `invert` on each of the 3·log n + 1 values one at a time. In ZK, `verifyShplemini` also calls `ONE.div` on z − r again, on z − g·r and on z − 1. Each call reverts with `InvertOfZero` on a zero. | `batch_opening_claim` collects the same values in bb's order and inverts them with one `field::batch_inverse`: 3·log n + 1 values, and in ZK also z − g·r and z − 1, so 3·log n + 3. It uses the inverse of z − r from the batch again. A zero gives `ShpleminiFailed`. | The product of the values is zero only when one value is zero, so the same inputs are rejected. z − r is in the batch, so its second inversion in bb cannot fail first. Only the error is different. | `zero_denominator_is_rejected` in `src/shplemini.rs`, with nine inputs in non-ZK and eleven in ZK that each make one value zero, and `zk_rejections_follow_bb_order` |
| Terms of the consistency check | `checkEvalsConsistency` builds all 256 denominators `rootPower·r − 1`, calls `invert` on each one and sums 256 products. A zero reverts with `InvertOfZero`. | `shplemini::consistency_evals` builds only the first 1 + 9·log n denominators and the last one, and inverts them with one `field::batch_inverse`. The sum stops after the first 1 + 9·log n products. A zero gives `ConsistencyCheckFailed`. | The coefficients after the first 1 + 9·log n are zero, so the products left out add nothing. We still need the last inverse for `lagrangeLast`. Since g has order 256, g⁻²⁵⁵ = g, so the last denominator is g·r − 1. In bb's optimized contract (`honk_zk_optimized_contract.hpp`), `checkEvalsConsistency` batch-inverts the same first 1 + 9·log n denominators plus g·r − 1 and uses the last inverse for `lagrangeLast`. A denominator can be zero only when r is in H. Both reject such an r first, with `GeminiChallengeInSubgroup`, so leaving out a denominator hides no error and the batch inversion cannot fail. | `consistency_evals_equal_those_over_the_whole_subgroup`, `consistency_evals_match_bb`, `gemini_challenge_in_subgroup_is_rejected` and `subgroup_generator_inverse_has_order_256` in `src/shplemini.rs` |
| Interface of the consistency check | `checkEvalsConsistency` reads the immutable `$LOG_N` and returns a `bool`. `verifyShplemini` reverts with `ConsistencyCheckFailed` when it is false. | `check_evals_consistency` takes `log_n` as an argument and returns `Result<(), VerifyError>`, with `ConsistencyCheckFailed` where bb returns false. | The challenge polynomial uses the first `log_n` u challenges, as bb uses the first `$LOG_N`. The same inputs are rejected, with the same error. | `consistency_reads_exactly_log_n_rounds` and `tampered_libra_value_fails_consistency` in `src/shplemini.rs` |
| SmallSubgroupIPA claims | `verifyShplemini` opens the five claims at r, g·r, r, 1 and r in three loops: before, at and after `SMALL_IPA_BOUNDARY_OPENING_IDX`. | `batch_opening_claim` opens them in one `map` over the five claims. The claim at 1 has no evaluation, so it adds nothing to the constant term. | Each claim takes the same denominator, the same power of ν and the same evaluation, in the same order, so the scalars are the same. | `zk_log_n_one_opens_libra_claims_with_nu_squared` and `opening_claim_matches_bb` in `src/shplemini.rs` |
| Flavour | There is one contract for each flavour. | `batch_opening_claim` serves both and takes the flavour from `proof.zk`. It does not read `tp.libra_challenge`. | bb's stage does not read the Libra challenge either. `load_proof` fills `proof.zk` only for a ZK proof, and the scalars and commitments equal bb's for both flavours. | `zk_log_n_one_opens_libra_claims_with_nu_squared`, which gives a ZK proof with no Libra challenge, and `opening_claim_matches_bb` and `pairing_points_match_bb` in `src/shplemini.rs` |
| Zero inverse | No check. | After the batch inversion, `batch_opening_claim` rejects a zero inverse with `ShpleminiFailed` (audit hardening `54325e0`). | The inverse of a value that is not zero is never zero, and `batch_inverse` rejects a zero product first. The check cannot fire, so the same proofs are accepted. | No input reaches the guard. `batch_inverse_round_trip` and `batch_inverse_zero_element` in `src/field.rs` cover successful inversion and rejection of a zero input. |
| End of the stage | `verifyShplemini` builds the scalars and commitments, calls `batchMul` and `negateInplace`, folds the proof's pairing points into the result and returns the pairing check, all in one function. | `batch_opening_claim` stops at `BatchOpeningClaim`, the scalars and commitments that go into the MSM. `verify_shplemini` runs the MSM, negates the KZG quotient commitment and returns the pair (P0, P1). The fold and the pairing check are separate steps. | The MSM receives the same scalars and commitments, and the pair is the one bb folds. Tests compare the claim and the pair with bb's values. | `opening_claim_matches_bb` and `pairing_points_match_bb` in `src/shplemini.rs` |
| The MSM | `batchMul` calls the EVM precompiles `ecMul` and `ecAdd` once for each of the 38 + log n terms, or 42 + log n in ZK, zero scalars included. A failed call reverts with `ShpleminiFailed`. | `ec::g1_msm` drops the terms with a zero scalar and calls the Soroban host's `g1_msm` once. With no term left it returns the point at infinity. Its only error is a length mismatch, which `verify_shplemini` turns into `ShpleminiFailed`. | A term with a zero scalar adds the point at infinity, so the sum is the same. `verify_shplemini` passes `claim.len` commitments and scalars, so the error cannot occur. Every point was checked in `load_proof` or the key loader, so the host does not trap. | `pairing_points_match_bb` in `src/shplemini.rs`, and `g1_msm_skips_zero_scalar_terms`, `g1_msm_with_only_zero_scalars_is_identity` and `g1_msm_rejects_length_mismatch` in `src/ec.rs` |
| Negating the KZG quotient commitment | `negateInplace` replaces y with Q − y, except when y is 0, so the point at infinity (0, 0) stays (0, 0). | `verify_shplemini` uses the Soroban SDK's negation of a G1 point. | Both give the same point for every input, and the point at infinity stays the point at infinity. Neither rejects P1 at infinity. | `pairing_points_match_bb` and `kzg_quotient_at_infinity_gives_p1_at_infinity` in `src/shplemini.rs` |

## Folding the pairing points

| Where | bb 6.1 | This crate | Why the result is the same | Test |
| --- | --- | --- | --- | --- |
| Checks on the proof's pairing points | `verifyShplemini` computes the recursion separator first. `generateRecursionSeparator` takes the eight limbs and converts them itself with `convertPairingPointsToG1`, which checks their coordinates. With the separator computed, `verifyShplemini` rejects a point at infinity. The limb widths were checked in `loadProof`, and curve membership is left to the EVM precompiles. | `pairing::fold_pairing_points` checks the limb widths, the coordinates, curve membership and the point at infinity, and only then computes the separator. `pairing::recursion_separator` takes the four already-converted points rather than the limbs. | Every check ends in a rejection, so their order does not change which proofs are accepted. Passing the converted points instead of limbs does not change the hashed bytes. The widths and the curve are checked here again because `pairing::fold_and_check_pairing` takes any eight scalars. For a proof that `load_proof` returned, none of these checks can fail. | `a_changed_limb_is_rejected`, `a_coordinate_at_or_above_q_is_rejected`, `a_single_point_at_infinity_is_rejected`, `errors_of_the_fold_are_returned` and `the_fold_of_a_recursive_proof_equals_bbs` in `src/pairing.rs` |
| Curve operations of the fold | `mulWithSeperator` calls the EVM precompiles `ecMul` and `ecAdd`. | The fold calls the Soroban host functions `g1_mul` and `g1_add`. | Both compute `s * P + P'` on BN254 G1. The results are compared with bb's for both flavours of the recursive proof. | `the_fold_of_a_recursive_proof_equals_bbs` in `src/pairing.rs` |
| The pairing check after the fold | `verifyShplemini` computes the pair, folds the proof's points into it and returns `pairing(P0, P1)`, which calls the EVM precompile `ecPairing` with two fixed G2 points. `verify` reverts with `ShpleminiFailed` when it is false. | `shplemini::verify_shplemini` stops at the pair. `pairing::fold_and_check_pairing` folds the proof's points into it and calls the Soroban host's `pairing_check` with the same two G2 points, returning `VerifyError::ShpleminiFailed` when it is false. | The steps run in bb's order on the same values, and only the function boundary moves. The host check and the precompile decide the same equation. | `every_proof_passes`, `the_opening_pair_folds_to_bbs_final_pair`, `a_carried_pair_that_fails_its_own_check_is_rejected` and `a_failing_opening_pair_is_rejected_with_or_without_a_fold` in `src/pairing.rs` |

## Verifying a batch

bb's Solidity verifiers check one proof at a time. `verify_batch` rejects an
empty batch and calls `verify` for a single item. For two or more items, it
derives the weights before evaluating any opening and checks one pairing
for the batch. `verify_batch` shares the opening MSM when every proof
starts with eight zero limbs. The `experimental-recursive-batch` feature
adds `verify_batch_separate_pairs`, which can also share the MSM when
proofs carry pairing points. The method the caller chooses determines
the schedule and root tag, even when another dependency enables the feature.

| Where | bb 6.1 | This crate | What justifies the change | Test |
| --- | --- | --- | --- | --- |
| Batch weights | bb's recursive `aggregate_multiple` in [pairing_points.hpp](https://github.com/AztecProtocol/aztec-packages/blob/v6.1.0/barretenberg/cpp/src/barretenberg/stdlib/primitives/pairing_points.hpp#L94) derives separate 128-bit challenges from all the pairs. | `prepare_batch` hashes the ordered inputs that determine the pairs. Both paths use successive powers of the result. | The full proof binds the KZG quotient, which comes after the last challenge of the per-proof transcript. The argument below assumes a random oracle. | `batch_challenge_matches_independent_vectors`, `batch_challenge_binds_the_key_and_ordered_items` and `an_error_fitted_to_the_challenge_is_rejected` in `src/verifier.rs` |
| Shared opening | Each proof has its own `batchMul`. | `OpeningBatch` combines coefficients for the key commitments and generator. One MSM gives the weighted sum of the first points. | Distributivity gives the same sum for both flavours. The opening claim still checks ZK consistency. | `distinct_openings_match_in_both_orders` in `src/verifier.rs`, `shared_openings_match_individual_sums_at_every_log_n` and `opposite_weights_cancel_the_shared_coefficients` in `src/shplemini/batch.rs` |
| Pairing check | Each proof ends with its own `pairing(P0, P1)`. | In `verify_batch`, if any proof carries pairing points, each proof keeps its own opening and fold. Two MSMs combine the resulting pairs with the same weights on both sides. | Bilinearity preserves every valid batch. The bound below covers an invalid pair. | `batch_points_match_bbs_equations_in_order` in `src/verifier.rs`, `both_aggregates_match_individual_multiplications` and `a_batch_checks_the_carried_pairs` in `src/pairing.rs` |
| Experimental recursive batch | The recursion separator depends on the evaluated opening. | Each non-default carried pair contributes a separate equation immediately after its opening. | The new domain fixes the equation order before weighting. The argument below awaits independent review. | `shared_openings_include_each_carried_equation_in_order` and `shared_openings_reject_a_bad_carried_pair_at_each_position` in `src/pairing.rs` |
| Error order | Not applicable. | The first pass decodes items and checks lengths before hashing each item. The second pass runs all per-proof checks. A failed final pairing returns `ShpleminiFailed`. | A malformed proof still takes precedence over a public-input length error in the same item. When several items are invalid, the first error can differ from verifying them in sequence. | `a_bad_length_stops_the_batch_before_any_opening` and `an_invalid_proof_is_rejected_at_every_position` in `tests/it/batch.rs` |

### Shared opening

The first pass checks proof lengths before inspecting the eight leading
limbs. In `verify_batch`, any nonzero byte selects separate openings for
the entire batch. Both methods parse each proof in full, validate the limbs
and points, and check the transcript, sumcheck and opening claim.
An object with just one point at infinity is invalid.

For a batch without carried pairs, let `s[i,j]` be the scalar of term `j`
in proof `i`, with commitment `C[i,j]` and proof weight `w[i]`. Write `S`
for the shared slots. Each slot in `S` has the same base `C[j]` in every
claim. The two points for the pairing are

```text
A = sum over j in S of (sum over i of w[i] * s[i,j]) * C[j]
    + sum over i and j outside S of w[i] * s[i,j] * C[i,j]
B = sum over i of w[i] * (-kzg_quotient[i])
```

The 28 key commitments start at index 1 for non-ZK and 2 for ZK. The
generator is at `claim.len - 2`. Every other term stays separate, even if
two commitments happen to be equal. Zero scalars and points at infinity
contribute the identity. With two equations, B needs one multiplication
and one addition because the first weight is one. With three or more,
B uses a second MSM.

For both flavours and every supported circuit size, the tests
compare A and B with the weighted sums of two, three and four distinct
synthetic openings evaluated individually.

### Experimental recursive batches

Barretenberg 6.1.0 derives the recursion separator from the carried pair
and the evaluated opening in both [non-ZK](https://github.com/AztecProtocol/aztec-packages/blob/v6.1.0/barretenberg/cpp/src/barretenberg/dsl/acir_proofs/honk_contract.hpp#L2119)
and [ZK](https://github.com/AztecProtocol/aztec-packages/blob/v6.1.0/barretenberg/cpp/src/barretenberg/dsl/acir_proofs/honk_zk_contract.hpp#L2269)
verification. The default batch therefore needs each opening before it
can fold in the carried pair.

For batches of at least two proofs, `verify_batch_separate_pairs` assigns
the next power of `c` to each opening and one more to each
non-default carried pair. For example, if only the middle proof of
three carries a pair, the four terms on each side are

```text
opening[0] + c * opening[1] + c^2 * carried[1] + c^3 * opening[2]
```

Use the opening weights in the formulas for A and B above. Add each
weighted carried P0 to A and its P1 to B with the same weight. The
carried P1 already has its sign. Only the opening's KZG quotient is
negated. No recursion separator enters this schedule. Tests compare
both sums against the individual openings before the fold and the
carried points recorded by bb. The folded sums need not match.

### Batch challenge encoding

Let `H` be Keccak-256 and `||` denote byte concatenation. The tags are raw
ASCII without a terminator. Both the public-input byte length and the item
count `n` are big-endian u32 values. The flavour is one byte, 0 for non-ZK
and 1 for ZK. The key hash is the existing 32-byte big-endian
`UltraHonkVerifier::vk_hash()`, already reduced modulo the scalar-field
order `r`. Each leaf is a full 32-byte digest.

```text
leaf[i] = H("UH-ITEM-1" || len(public_inputs[i]) || public_inputs[i] || proof[i])
c = H(tag || vk_hash || flavour || n || leaf[0] || ... || leaf[n-1]) mod r
weight[j] = c^j, for equation j = 0, ..., m-1
```

| Schedule | Root tag | Equations |
| --- | --- | --- |
| `verify_batch`, or either method with no carried pairs | `UH-OPEN-BATCH-1` | `m = n`, one pair per proof after any fold |
| `verify_batch_separate_pairs` with `k > 0` carried pairs | `UH-OPEN-BATCH-2` | `m = n + k`, each carried pair follows its opening |

The public-input length fixes the boundary with the proof. Each proof
includes all eight pairing limbs and the final KZG quotient. The root
lists the leaves in order, including duplicates. The tag and proof bytes
therefore determine the equation count and order without a separate
encoding of `k`. Interpret the digest as a big-endian integer before
reduction. The first weight is one.

### What the bound covers

Fix a trusted key and flavour. The per-proof transcript and the carried
points are independent of `c`. The default fold also uses no `c`. Each of
the `m` equations uses the same two G2 points. Write its pairing product
as `g^d[j]` in the target group of prime order `r`. By bilinearity the
combined product has exponent `sum(d[j] * c^j)`. If every equation holds,
every coefficient is zero. If any fails, this polynomial is nonzero and
has at most `m - 1` roots in the scalar field.

A uniform field challenge gives a bound of `(m - 1) / r`. At most six
256-bit digests reduce to any residue. Modelling Keccak-256 as a random
oracle, for `q` distinct root queries across both domains with at most
`M` equations each, the bound is `6 q (M - 1) / 2^256` plus the probability
of a collision in a leaf or reduced key hash. Count the verifier's query
too. For at most `N` proofs the experimental schedule has `M <= 2N`.

This bound covers aggregation of the specified equations. The default
schedule relies on the recursive fold within each proof. The experimental
schedule requires the opening and carried equations to hold separately.
Independent review of this change is still pending.
