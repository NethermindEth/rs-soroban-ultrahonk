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
