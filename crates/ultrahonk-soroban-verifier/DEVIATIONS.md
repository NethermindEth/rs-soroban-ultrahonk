# Deviations from Barretenberg

This verifier follows the Solidity verifier of Barretenberg 6.1.0
(`dsl/acir_proofs/honk_contract.hpp` and `honk_zk_contract.hpp`). This file
lists every place where it does something else on purpose. Each row says what
bb does, what this crate does, why both accept the same proofs, and which test
holds the behaviour in place.

A difference that is not listed here is a bug.

## Reading the proof

| Where | bb 6.1 | This crate | Why the result is the same | Test |
| --- | --- | --- | --- | --- |
| Proof length | `verify` compares the proof's length with `calculateProofSize(logN)` before it calls `loadProof`. | `proof::load_proof` makes the comparison itself, as its first step. `verify` calls `load_proof` before anything else. | It is the same comparison with the same outcome, a rejection. Only the function that holds it differs. | `a_proof_of_another_length_is_rejected`, `a_proof_of_the_other_flavour_is_rejected` and `a_proof_for_another_circuit_size_is_rejected` in `tests/proof_load.rs`, plus `the_proof_is_read_before_the_public_inputs` in `tests/transcript.rs` |
| Points in the proof | `bytesToG1Point` checks that both coordinates are below the base-field modulus. It does not check that the point is on the curve. An off-curve point fails later in the EVM precompiles, and `verify` reverts. | `proof::load_proof` checks the coordinates and also that the point is on the curve, for every point in the proof, and rejects with `VerifyError::InvalidPoint`. | bb never accepts a proof with an off-curve point either, so the same proofs are accepted. This crate rejects earlier and with an error. Without the check, the Soroban host would trap on such a point (audit finding L-04). | `an_invalid_point_is_rejected_in_every_slot` in `tests/proof_load.rs` |
| Points of the pairing-point object | `loadProof` checks all eight limb widths. At the end of the opening check, `verifyShplemini` skips the all-zero default. For any other pair it checks the coordinate bounds and rejects either point at infinity. The EVM precompiles check curve membership. | After checking all eight widths, `load_proof` validates both points. An invalid coordinate or off-curve point gives `InvalidPoint`. Exactly one point at infinity gives `PointAtInfinity`. | Both accept the all-zero default and require two finite, valid points for any other pair. Checking during loading rejects malformed pairs before sumcheck and avoids a Soroban host trap on invalid points. | `a_pairing_point_is_checked_like_every_other_point` and `a_pairing_point_limb_is_held_to_its_width` in `tests/proof_load.rs` |

## Public inputs and challenges

| Where | bb 6.1 | This crate | Why the result is the same | Test |
| --- | --- | --- | --- | --- |
| Public inputs below the scalar-field modulus | `generateEtaChallenge` checks each input while it copies it into the first hash. | `public_inputs::check_public_inputs` checks all of them before the transcript is started. | The same inputs are rejected, and the bytes that are hashed are the same. | `verify_rejects_a_public_input_at_or_above_r` in `tests/transcript.rs` |
| Public inputs as whole words | The inputs are a `bytes32[]`, which cannot hold part of a word. | The inputs are bytes, and `check_public_inputs` rejects a length that is not a multiple of 32. | No input bb can receive is rejected. | `verify_rejects_public_inputs_of_another_count` in `tests/transcript.rs` |
| Public-input count below eight | `publicInputsSize - PAIRING_POINTS_SIZE` underflows and `verify` reverts. | The key loader rejects such a key, and `check_public_inputs` subtracts with a check. | Both reject. | `public_input_count_below_8_is_rejected` in `tests/vk_load.rs` and `public_input_counts_below_eight_are_rejected` in `tests/transcript.rs` |
| Offset of the public inputs | `verify` passes the literal 5 to `computePublicInputDelta`. | `verify` passes the offset stored in the key. | The key loader accepts only an offset of 5. | `offset_other_than_5_is_rejected` in `tests/vk_load.rs` |
| Hash function | The EVM's `keccak256`. | The Soroban host's `keccak256`. | It is the same function, and every challenge equals bb's. | `every_challenge_and_the_delta_equal_bbs` in `tests/transcript.rs` |

## The Shplemini opening claim

| Where | bb 6.1 | This crate | Why the result is the same | Test |
| --- | --- | --- | --- | --- |
| Circuit size | `$LOG_N` is an immutable that the constructor sets for one circuit. `verifyShplemini` uses it without a check. | `shplemini::batch_opening_claim` reads `log_circuit_size` from the key and rejects a value outside 1 to 25 with `ShpleminiFailed`. It checks the `u64` before it converts it to `usize`. | The key loader accepts only 1 to 25, so no loaded key fails here. The check on the `u64` stops a wasm32 build from truncating 2^32 + 5 to 5. | `log_n_out_of_range_is_rejected` in `src/shplemini.rs` |
| Inversions | `verifyShplemini` and `computeFoldPosEvaluations` call `invert` on each of the 3·log n + 1 values one at a time. Each call reverts with `InvertOfZero` on a zero. | `batch_opening_claim` collects the same values in bb's order and inverts them with one `field::batch_inverse`. A zero gives `ShpleminiFailed`. | The product of the values is zero only when one value is zero, so the same inputs are rejected. Only the error is different. | `zero_denominator_is_rejected` in `src/shplemini.rs`, with nine inputs that each make one value zero |
| Zero inverse | No check. | After the batch inversion, `batch_opening_claim` rejects a zero inverse with `ShpleminiFailed` (audit hardening `54325e0`). | The inverse of a value that is not zero is never zero, and `batch_inverse` rejects a zero product first. The check cannot fire, so the same proofs are accepted. | None. No input reaches the check. |
| End of the stage | `verifyShplemini` builds the scalars and commitments, then calls `batchMul` and the pairing check in the same function. | `batch_opening_claim` stops at `BatchOpeningClaim`, the scalars and commitments that go into the MSM. The MSM and the pairing check are separate steps. | The MSM receives the same scalars and commitments. A test can compare each of them with bb's values. | `non_zk_opening_claim_matches_bb` in `src/shplemini.rs` |

## Folding the pairing points

| Where | bb 6.1 | This crate | Why the result is the same | Test |
| --- | --- | --- | --- | --- |
| Checks on the proof's pairing points | `verifyShplemini` computes the recursion separator first. `generateRecursionSeparator` takes the eight limbs and converts them itself with `convertPairingPointsToG1`, which checks their coordinates. With the separator computed, `verifyShplemini` rejects a point at infinity. The limb widths were checked in `loadProof`, and curve membership is left to the EVM precompiles. | `pairing::fold_pairing_points` checks the limb widths, the coordinates, curve membership and the point at infinity, and only then computes the separator. `pairing::recursion_separator` takes the four already-converted points rather than the limbs. | Every check ends in a rejection, so their order does not change which proofs are accepted. Passing the converted points instead of limbs does not change the hashed bytes. The widths and the curve are checked here again because the function is public and takes any eight scalars. For a proof that `load_proof` returned, none of these checks can fail. | `a_changed_limb_is_rejected`, `a_coordinate_at_or_above_q_is_rejected`, `a_limb_that_is_too_wide_is_rejected`, `a_single_point_at_infinity_is_rejected` and `the_fold_of_a_recursive_proof_equals_bbs` in `tests/pairing_fold.rs` |
| Curve operations of the fold | `mulWithSeperator` calls the EVM precompiles `ecMul` and `ecAdd`. | The fold calls the Soroban host functions `g1_mul` and `g1_add`. | Both compute `s * P + P'` on BN254 G1. The results are compared with bb's for both flavours of the recursive proof. | `the_fold_of_a_recursive_proof_equals_bbs` in `tests/pairing_fold.rs` |
