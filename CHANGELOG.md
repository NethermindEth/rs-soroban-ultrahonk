# Changelog

## Unreleased

- Added `verify_batch` to the verifier and the contract. Each `BatchItem` pairs
  a proof with its public inputs. All proofs must use the same key and flavour.
- Added `VerifyError::InvalidBatch` (9212) for empty batches and elements that
  cannot be decoded as `BatchItem`. Downstream code that matches `VerifyError`
  exhaustively needs a new arm.
- Batch verification now derives the pairing weights from the key hash,
  flavour, batch size and ordered proofs with their public inputs. This adds
  one hash per proof for batches of two or more. A single proof goes through
  `verify` directly.
- Proofs in a batch now share the opening MSM when none carries pairing
  points. Across 17 circuit and flavour combinations with distinct proofs,
  this reduced CPU instructions by 13.3% for two proofs and 20.7% for the
  fourth proof. By default, a batch with any carried pair keeps separate
  openings.
- The `experimental-recursive-batch` feature adds `verify_batch_separate_pairs`
  to the verifier. It shares the opening MSM across recursive and mixed
  batches by weighting each carried pair separately. The library's
  `verify_batch` keeps the recursive fold. The contract calls the new method
  only when its own feature is enabled. The experimental schedule awaits
  independent review.

## 0.2.0-beta.1 (2026-12-22)

The verifier now targets Noir 1.0.0 and Barretenberg 6.1.0. Existing
integrations need new keys, proofs and contract deployments. See the
[0.1 to 0.2 migration guide](MIGRATION.md) for the API and error changes.

### Proofs and verification

- Added zero-knowledge Keccak proofs (`UltraKeccakZKFlavor`) alongside
  non-ZK proofs (`UltraKeccakFlavor`). Only the ZK flavour hides the witness.
- Added recursive verification for both flavours. The verifier folds the
  pairing points carried by the proof into the final pairing check. A
  non-default accumulator is now checked instead of rejected outright.
- Updated the key format to 1,888 bytes. The loader accepts commitments at
  infinity for unused selectors and tables while rejecting them for sigma,
  ID and Lagrange commitments. Proof lengths vary by circuit size and flavour.

### Library and contracts

- Moved to Soroban SDK 30. Contracts require Stellar protocol 30 or newer.
- Added a flavour argument to `UltraHonkVerifier::new` and to the verifier
  contract's constructor. The contract stores both.
- A contract can store an `UltraHonkVerifier` and read it back without checking
  the key again. The verifier contract does so in one `verifier` entry, which
  replaces `vk`, and checks its key only at deployment. Read a verifier only
  from the contract's own storage.
- Added `UltraHonkVerifier::vk_bytes`.
- Replaced the fixed proof-size constants and public implementation modules
  with a smaller API. Removed `get_vk()` and the `std` and `trace` features.
- The verifier and identity contracts now return the library's
  `VkLoadError` and `VerifyError` directly. Contract error codes have changed.
- Removed the `VkNotSet` and `AlreadyInitialized` errors from both contracts,
  because a deployed contract cannot raise them. `vk_bytes()` now returns
  `Bytes`, not a `Result`.

The [OpenZeppelin audit](audits/README.md) covered the 0.1 code. It predates
the bb 6.1 port, ZK verification and the recursive pairing-point fold.
[DEVIATIONS.md](crates/ultrahonk-soroban-verifier/DEVIATIONS.md) records
differences from the bb 6.1 Solidity verifier.

## [0.1.1](https://github.com/NethermindEth/rs-soroban-ultrahonk/tree/ultrahonk_soroban_verifier-v0.1.1) (2026-12-08)

This patch targets Barretenberg 0.87.0 and supports only non-recursive,
non-ZK Keccak proofs.

- Fixed a verification gap in 0.1.0. The verifier could accept an outer
  proof without checking the pairing-point accumulator for the nested
  proof. Version 0.1.1 rejects any non-default accumulator with
  `VerifyError::InvalidInput`.
- Rejected G1 points at infinity in verification keys and proof commitments.

## [0.1.0](https://github.com/NethermindEth/rs-soroban-ultrahonk/tree/ultrahonk_soroban_verifier-v0.1.0) (2026-10-12, yanked)

The first release included fixes for all findings from the
[OpenZeppelin audit](audits/README.md). The [audit report](audits/2026-09-18-openzeppelin-ultrahonk-verifier-audit.pdf#page=8)
described recursive verification as unsupported, but 0.1.0 could still
accept an outer proof without checking the nested proof's accumulator.
Upgrade to 0.1.1 or later.
