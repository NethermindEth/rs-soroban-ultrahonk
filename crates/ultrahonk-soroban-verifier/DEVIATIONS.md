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
| Proof length | `verify` compares the proof's length with `calculateProofSize(logN)` before it calls `loadProof`. | `proof::load_proof` makes the comparison itself, as its first step. `verify` calls `load_proof` before anything else. | It is the same comparison with the same outcome, a rejection. Only the function that holds it differs. | `a_proof_of_another_length_is_rejected`, `a_proof_of_the_other_flavour_is_rejected` and `a_proof_for_another_circuit_size_is_rejected` in `tests/proof_load.rs` |
| Points in the proof | `bytesToG1Point` checks that both coordinates are below the base-field modulus. It does not check that the point is on the curve. An off-curve point fails later in the EVM precompiles, and `verify` reverts. | `proof::load_proof` checks the coordinates and also that the point is on the curve, for every point in the proof, and rejects with `VerifyError::InvalidPoint`. | bb never accepts a proof with an off-curve point either, so the same proofs are accepted. This crate rejects earlier and with an error. Without the check, the Soroban host would trap on such a point (audit finding L-04). | `an_invalid_point_is_rejected_in_every_slot` in `tests/proof_load.rs` |
| Points of the pairing-point object | `loadProof` checks only the width of the eight limbs. `convertPairingPointsToG1` puts the two points together and requires their coordinates to be below the base-field modulus. It runs at the end of the opening check, and only when the limbs are not all zero. The curve check is left to the EVM precompiles. | `proof::load_proof` puts the two points together after the width check, checks their coordinates and that they are on the curve, and rejects with `VerifyError::InvalidPoint`. | bb never accepts a proof with such a pairing point either, so the same proofs are accepted. This crate rejects before sumcheck and not after it, and with an error where the Soroban host would trap. All-zero limbs give the point at infinity twice, which passes, so a proof without pairing points is read as in bb. | `a_pairing_point_is_checked_like_every_other_point` and `a_pairing_point_limb_is_held_to_its_width` in `tests/proof_load.rs` |
