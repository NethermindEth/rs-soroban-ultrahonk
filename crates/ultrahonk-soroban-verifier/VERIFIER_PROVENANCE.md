# Verifier Provenance

This document records the 1:1 correspondence between the Rust Soroban
`ultrahonk-soroban-verifier` and the Barretenberg (BB) native UltraHonk verifier.
It is intended as a permanent audit trail so that future maintainers can
re-validate the implementation when BB is upgraded or when bugs are suspected.

- **Supported toolchain (target):** `aztec-packages` tag **v0.87.0**
- **Port lineage (origin):** `aztec-packages` tag **v0.82.2**, inherited from the
  original `rs-soroban-ultrahonk`
- **Implemented flavor:** **`UltraKeccakFlavor`** — non-ZK, Keccak transcript
- **Audit date:** 2026-05-28 (internal); OpenZeppelin external audit
  2026-08-10 → 2026-08-28
- **Scope:** Non-ZK, non-recursive, native BN254 UltraHonk path only

> **Partial upgrade to bb v6.1.0.** `relations.rs` follows bb v6.1.0 for the ZK
> and non-ZK flavors, and `shplemini.rs` follows it for the non-ZK flavor. The
> `relations.rs` and `shplemini.rs` entries in section 2, sections 3.4 and 3.5,
> and steps 6 and 7 of section 7 describe them. The rest of this document still
> describes the v0.87.0 port. Issue #73 rewrites it for bb v6.1.0.

> **Version note — lineage versus target.** These are two different facts and
> earlier revisions of this document conflated them by recording only the first.
>
> *Lineage:* the port was written from `v0.82.2`, inherited from the original
> `rs-soroban-ultrahonk`. That is accurate history and is retained here; it is
> why the module headers previously cited `v0.82.2`, and it is the right
> starting point for anyone tracing a line of this crate back to its origin.
>
> *Target:* the serialization surface the crate actually parses is the `v0.87.0`
> default layout — 456 field elements, being a 440-element proof body plus the
> 16-element pairing-point object. `v0.82.2` emits that same layout only when
> invoked as `bb prove -s ultra_honk --oracle_hash keccak --init_kzg_accumulator`.
> Both versions therefore *work*, each with its own verification key, but they
> are not interchangeable.
>
> The supported toolchain is `v0.87.0`, and module headers now cite it for that
> reason rather than because the code was written against it. Note that both
> versions produce a 440-field proof body, so a version mismatch is **not**
> detectable by the proof-length check — it surfaces later as a failed pairing
> check. Proofs and verification keys must come from the same version.

---

## 1. Supported Flavor & Limits

The verifier implements **exactly** the following BB path:

| Feature                                          | Status            |
|--------------------------------------------------|-------------------|
| `UltraKeccakFlavor` (native BN254, non-ZK)        | ✅ Full support    |
| Keccak-256 transcript                            | ✅ Full support    |
| Non-ZK sumcheck                                  | ✅ Full support    |
| 26 subrelations (8 families)                     | ✅ Full support    |
| Shplemini batch-opening (Gemini + Shplonk + KZG) | ✅ Full support    |
| UltraZKFlavor (hiding polynomial, Libra)         | ❌ Not implemented |
| Recursive / stdlib verifier                      | ❌ Not implemented |
| Mega / Goblin flavors                            | ❌ Not implemented |
| Rollup / IPA (Grumpkin)                          | ❌ Not implemented |
| Poseidon2 transcript                             | ❌ Not implemented |

**Constants aligned with BB v0.87.0:**

| Constant                          | Value | BB Source          |
|-----------------------------------|-------|--------------------|
| `CONST_PROOF_SIZE_LOG_N`          | 28    | `stdlib_circuit_builders/ultra_flavor.hpp` |
| `NUMBER_OF_SUBRELATIONS`          | 26    | `stdlib_circuit_builders/ultra_flavor.hpp` |
| `BATCHED_RELATION_PARTIAL_LENGTH` | 8     | `stdlib_circuit_builders/ultra_flavor.hpp` |
| `NUMBER_OF_ENTITIES`              | 40    | `stdlib_circuit_builders/ultra_flavor.hpp` |
| `NUMBER_UNSHIFTED`                | 35    | `stdlib_circuit_builders/ultra_flavor.hpp` |
| `NUMBER_TO_BE_SHIFTED`            | 5     | `stdlib_circuit_builders/ultra_flavor.hpp` |
| `PAIRING_POINTS_SIZE`             | 16    | `stdlib_circuit_builders/ultra_flavor.hpp` |
| `NUMBER_OF_ALPHAS`                | 25    | `stdlib_circuit_builders/ultra_flavor.hpp` |
| `PROOF_FIELDS`                    | 456   | `stdlib_circuit_builders/ultra_flavor.hpp` (`PROOF_LENGTH_WITHOUT_PUB_INPUTS` + `PAIRING_POINTS_SIZE`) |

---

## 2. Architecture Map

```
Rust Module                         BB Component (v0.87.0)
─────────────────────────────────────────────────────────────────────────────
transcript.rs    ─────────────────► transcript/transcript.hpp
                                    oink_verifier.cpp (challenge rounds)
                                    ultra_verifier.cpp (gate challenges)
                                    sumcheck/sumcheck.hpp (sumcheck challenges)
                                    commitment_schemes/shplonk/shplemini.hpp

verifier.rs      ─────────────────► ultra_verifier.cpp::verify_proof
                                    oink_verifier.cpp::OinkVerifier::verify
                                    decider_verifier.cpp::DeciderVerifier_::verify

sumcheck.rs      ─────────────────► sumcheck/sumcheck.hpp::SumcheckVerifier::verify
                                    sumcheck/sumcheck_round.hpp
                                    polynomials/barycentric.hpp
                                    polynomials/gate_separator.hpp

relations.rs     ─────────────────► RelationsLib, bb v6.1.0 (see section 3.4)
                                    dsl/acir_proofs/honk_contract.hpp (non-ZK)
                                    dsl/acir_proofs/honk_zk_contract.hpp (ZK)

shplemini.rs     ─────────────────► verifyShplemini, bb v6.1.0 (see section 3.5)
                                    dsl/acir_proofs/honk_contract.hpp (non-ZK)

types.rs         ─────────────────► stdlib_circuit_builders/ultra_flavor.hpp
                                    relations/relation_parameters.hpp

utils.rs         ─────────────────► honk/proof_system/types/proof.hpp
                                    ultra_flavor.hpp:110 PROOF_LENGTH_WITHOUT_PUB_INPUTS
                                    ultra_flavor.hpp:683-760 Transcript_ (de)serialisation
                                    ultra_keccak_flavor.hpp:132 VerificationKey MSGPACK_FIELDS

ec.rs            ─────────────────► Host bn254_g1_msm / pairing_check
                                    (same cryptographic primitives as BB native)
```

---

## 3. Module-to-BB Function Mapping

### 3.1 Transcript (`transcript.rs`)

| Rust Function                                   | BB Equivalent                                                       |
|-------------------------------------------------|---------------------------------------------------------------------|
| `push_coord_halves` / `push_point`              | `transcript.hpp::add_element_frs_to_hash_buffer` (BN254 limb split) |
| `split_challenge` / `split_challenge_from_be32` | `transcript.hpp::NativeTranscriptParams::split_challenge`           |
| `hash_to_fr`                                    | `transcript.hpp::keccak_hash_uint256`                               |
| `generate_eta_challenge`                        | `oink_verifier.cpp::execute_sorted_list_accumulator_round`          |
| `generate_beta_and_gamma_challenges`            | `oink_verifier.cpp::execute_log_derivative_inverse_round`           |
| `generate_alpha_challenges`                     | `oink_verifier.cpp::generate_alphas_round`                          |
| `generate_gate_challenges`                      | `ultra_verifier.cpp::verify_proof`                                  |
| `generate_sumcheck_challenges`                  | `sumcheck.hpp::SumcheckVerifier::verify`                            |
| `generate_rho_challenge`                        | `shplemini.hpp` (`"rho"`)                                           |
| `generate_gemini_r_challenge`                   | `shplemini.hpp` (`"Gemini:r"`)                                      |
| `generate_shplonk_nu_challenge`                 | `shplemini.hpp` (`"Shplonk:nu"`)                                    |
| `generate_shplonk_z_challenge`                  | `shplemini.hpp` (`"Shplonk:z"`)                                     |

### 3.2 Verifier (`verifier.rs`)

| Rust Function                | BB Equivalent                                         |
|------------------------------|-------------------------------------------------------|
| `UltraHonkVerifier::verify`  | `ultra_verifier.cpp::UltraVerifier_::verify_proof`    |
| `compute_public_input_delta` | `grand_product_delta.hpp::compute_public_input_delta` |

### 3.3 Sumcheck (`sumcheck.rs`)

| Rust Function             | BB Equivalent                                                        |
|---------------------------|----------------------------------------------------------------------|
| `check_sum`               | `sumcheck_round.hpp::SumcheckVerifierRound::check_sum`               |
| `compute_next_target_sum` | `sumcheck_round.hpp::SumcheckVerifierRound::compute_next_target_sum` |
| `partially_evaluate_pow`  | `gate_separator.hpp::GateSeparatorPolynomial::partially_evaluate`    |
| `verify_sumcheck`         | `sumcheck.hpp::SumcheckVerifier::verify`                             |

### 3.4 Relations (`relations.rs`)

The source is `RelationsLib` in bb v6.1.0's Solidity verifiers,
`dsl/acir_proofs/honk_contract.hpp` (non-ZK) and
`dsl/acir_proofs/honk_zk_contract.hpp` (ZK). Both files hold the same
`RelationsLib` at different lines. Line numbers are lines of the `.hpp` files at
tag v6.1.0.

| Rust Function                                   | BB Equivalent                           | `honk_contract.hpp` | `honk_zk_contract.hpp` |
|-------------------------------------------------|-----------------------------------------|---------------------|------------------------|
| `accumulate_relation_evaluations`               | `accumulateRelationEvaluations`         | 760-782             | 819-841                |
| `impl Index<Wire> for [Fr; NUMBER_OF_ENTITIES]` | `wire`                                  | 789-791             | 848-850                |
| `accumulate_arithmetic_relation`                | `accumulateArithmeticRelation`          | 797-825             | 856-884                |
| `accumulate_permutation_relation`               | `accumulatePermutationRelation`         | 827-875             | 886-934                |
| `accumulate_log_derivative_lookup_relation`     | `accumulateLogDerivativeLookupRelation` | 877-927             | 936-986                |
| `accumulate_delta_range_relation`               | `accumulateDeltaRangeRelation`          | 929-987             | 988-1046               |
| `accumulate_elliptic_relation`                  | `accumulateEllipticRelation`            | 989-1055            | 1048-1114              |
| `accumulate_memory_relation`                    | `accumulateMemoryRelation`              | 1057-1224           | 1116-1283              |
| `accumulate_rom_logup_relation`                 | `accumulateRomLogupRelation`            | 1239-1258           | 1298-1317              |
| `accumulate_nnf_relation`                       | `accumulateNnfRelation`                 | 1260-1334           | 1319-1393              |
| `accumulate_poseidon_external_relation`         | `accumulatePoseidonExternalRelation`    | 1336-1376           | 1395-1435              |
| `accumulate_poseidon_internal_relation`         | `accumulatePoseidonInternalRelation`    | 1378-1417           | 1437-1476              |
| `scale_and_batch_subrelations`                  | `scaleAndBatchSubrelations`             | 1421-1430           | 1480-1489              |

For each circuit in `circuits/` and each flavor, `relations::tests::subrelations_match_bb`
compares the 31 subrelation values with the values that bb v6.1.0 computes.
`relations::tests::batched_sum_matches_bb` compares the batched sum in the same way.

### 3.5 Shplemini (`shplemini.rs`)

The source is `verifyShplemini` and the `CommitmentSchemeLib` helpers in bb
v6.1.0's non-ZK Solidity verifier, `dsl/acir_proofs/honk_contract.hpp`. Line
numbers are lines of the `.hpp` files at tag v6.1.0. Issue #70 ports the ZK
opening from `dsl/acir_proofs/honk_zk_contract.hpp`.

| Rust Function                  | BB Equivalent                                              | `honk_contract.hpp` | `honk_zk_contract.hpp` |
|--------------------------------|------------------------------------------------------------|---------------------|------------------------|
| `batch_opening_claim`          | `verifyShplemini`, up to the `batchMul` call               | 1925-2112           | #70                    |
| `compute_squares`              | `computeSquares`                                           | 1486-1493           | #70                    |
| `compute_fold_pos_evaluations` | `computeFoldPosEvaluations`                                | 1463-1484           | #70                    |
| `verify_shplemini`             | `verifyShplemini`, the `batchMul` call and `negateInplace` | 2114-2115           | #70                    |

For each circuit in `circuits/`, `shplemini::tests::non_zk_opening_claim_matches_bb`
compares every MSM scalar and commitment with the values that bb v6.1.0 computes.
`shplemini::tests::non_zk_pairing_points_match_bb` compares P0 and P1 in the same
way and checks that the pairing holds.

### 3.6 Serialization (`utils.rs`)

| Rust Function                          | BB Equivalent                                      |
|----------------------------------------|----------------------------------------------------|
| `load_proof`                           | `ultra_flavor.hpp:110` (`PROOF_LENGTH_WITHOUT_PUB_INPUTS`) + `:683-760` (`Transcript_::{de,}serialize_full_transcript`) — there is no `Proof` type |
| `load_vk_from_bytes`                   | `ultra_keccak_flavor.hpp:132` (`UltraKeccakFlavor::VerificationKey::MSGPACK_FIELDS`) — **not** `UltraFlavor::VerificationKey` (`ultra_flavor.hpp:450-454`), which serialises a fifth header field |
| `coord_to_halves_be` / `combine_limbs` | `field_conversion::calc_num_bn254_frs`             |

---

## 4. Audit Findings & Resolutions

### 4.1 Fixed Issues

| # | Finding                                                          | Severity | Fix                                                                                                                                                        |
|---|------------------------------------------------------------------|----------|------------------------------------------------------------------------------------------------------------------------------------------------------------|
| 1 | Hardcoded `pub_inputs_offset = 1` instead of reading from VK     | LOW      | Added `pub_inputs_offset: u64` to `VerificationKey`; parsed in `load_vk_from_bytes`; used dynamically in `verifier.rs`                                     |
| 2 | Duplicate shifted commitments in Shplemini MSM (5 extra entries) | NOTE     | Merged shifted scalars into unshifted counterparts (matching BB `remove_repeated_commitments`); reduced MSM from 70 → 65 entries (~2M instruction savings) |

### 4.2 Verified-Aligned Behaviours

The following were checked line-by-line during the 2026-05-28 internal review,
against BB **v0.82.2** — the version the port was written from.

**The review was re-run against the declared target, BB v0.87.0, on 2026-09-04.**
It followed the procedure in section 7; the checked behaviors and relevant
implementation differences are summarized below.
The outcome: **no soundness or completeness divergence found**.
Two behavioral differences were found that change only the stage and type of
rejection, never the accept/reject outcome:

- A G1 coordinate encoded as `x + p` is rejected at parse time (`fp_in_range`),
  where bb reduces it and then rejects via the transcript, which absorbs the raw
  limbs. This is a *different surface* from the limb-width rule §4.3 already
  recorded, and §4.3 now carries a row for it.
- Verification-key header fields are structurally validated here
  (`circuit_size == 1 << log_circuit_size` and friends); bb v0.87.0 deserializes
  them without re-validation. A narrowing on trusted, public, deployer-supplied data.

The review also corrected two source comments that cited bb symbols which do not
exist at v0.87.0 — `ultra_flavor.hpp::Proof` and `ultra_flavor.hpp::VerificationKey_`.
The second was the more misleading: it resolves to `UltraFlavor::VerificationKey`,
whose `MSGPACK_FIELDS` carries a fifth header field this crate must *not* parse. The
layout implemented here is `UltraKeccakFlavor`'s. Sections 2 and 3.6 are corrected
to match.

Three further differences are unreachable degenerate-input paths where this
verifier returns a clean error and bb calls `throw_or_abort`; these need no action.

The entries below state what was checked on 2026-05-28, and the
v0.87.0 review re-confirmed each of them. The relation algebra and transcript
construction are unchanged between the two versions; the serialization surface is
not, and the deserialization entry was therefore the one re-derived most carefully.

- **Transcript:** All 13 challenge rounds, Keccak-256 hashing, 128-bit challenge splitting, G1 point serialization (lo136/hi118), uint64 serialization.
- **Public-input delta:** Formula, loop bounds, pairing-point-object inclusion, offset handling.
- **Sumcheck:** Univariate degree (8), barycentric weights (all 8 values verified mod BN254 scalar field), `check_sum`, barycentric evaluation, `pow_β` partial evaluation, padded dummy rounds.
- **Relations:** All 26 subrelations across 8 families match exactly. Key constants verified: `neg_half`, `LIMB_SIZE = 1<<68`, `SUBLIMB_SHIFT = 1<<14`, `B_NEG = 17` (Grumpkin), Poseidon2 internal diagonal values.
- **Shplemini:** Gemini challenge powers, batch inversion layout, Shplonk unshifted/shifted weights, batched evaluation accumulation, commitment order, Gemini fold reconstruction, constant-term accumulator, further folding scalars, dummy commitment padding, generator + quotient placement, KZG pairing check.
- **Deserialization:** Proof byte offsets, VK header fields, G1 limb reconstruction, big-endian field decoding.

---

## 4.3 Accepted Proof Language (compatibility contract)

Following the OpenZeppelin audit (findings L-01, L-02, N-05), the crate declares
its accepted proof language explicitly rather than leaving it implicit:

| Surface | Policy | Relative to bb v0.87.0 |
|---|---|---|
| G1 limb encodings | **Canonical only** — `lo < 2^136`, `hi < 2^118`, at parse time | Removes a divergence: bb reconstructs by addition and rejects these |
| G1 coordinates | **Canonical only** — rejected at or above `p`, at parse time | Same outcome, earlier: bb reduces mod `p` but hashed the raw limbs, so rejects at the pairing check. Distinct from the limb widths above — `x + p` can satisfy both bounds. |
| Proof scalar words | **Canonical only** — rejected at or above `r` | **Deliberate narrowing**: bb's native decode reduces silently |
| Public inputs | **Canonical only** — rejected at or above `r` | Stricter than a bare reduction; see note 3 |
| Padded Gemini evaluations | **Zero required** — rejected at parse time (slots `log_n..28`) | Matches bb: bb binds these via its constant-term accumulator and rejects non-zero |
| Padded sumcheck rounds, unused fold commitments | Unconstrained | Matches bb, which masks both |

Two consequences a reader must not have to infer:

1. **The scalar rule is a deliberate divergence from the reference version.** bb
   v0.87.0 accepts `v + k·r`; this verifier does not. Honest proofs are unaffected —
   bb's serializer emits canonical scalars by construction — but a hand-built proof
   that bb accepts may be rejected here, and that is intended.
2. **Padding is constrained only where bb constrains it.** Of the three padded
   surfaces, bb masks the sumcheck rounds and the unused fold commitments exactly as
   this verifier does; the one divergence was the Gemini evaluations, which bb binds
   through its Shplonk constant-term accumulator
   (`shplemini.hpp::batch_gemini_claims_received_from_prover`) while this verifier
   ignored beyond `log_n`. `validate_gemini_padding` now rejects non-zero values in
   those slots at parse time, reaching bb's accept/reject outcome without
   reimplementing its constant-term accumulation over the fixed 28-slot layout.

   The unused fold commitments are deliberately left unconstrained. Rejecting
   non-generator values there would make this verifier *stricter* than bb, and would
   rest on a padding convention confirmed only at `log_circuit_size` 12 and 13.

3. **Public inputs are canonicality-checked, but not because they were malleable.**
   Unlike the proof scalars, public inputs are *not* a malleability surface:
   `generate_eta_challenge` absorbs the raw public-input bytes into the transcript, so
   `v` and `v + k·r` already produce different challenges and a proof for one does not
   verify against the other. Verification failed closed before this check existed —
   with `SumcheckFailed`, as the negative test demonstrates when the check is removed.

   What the check removes is an internal asymmetry: the transcript bound the raw bytes
   while `compute_public_input_delta` decoded through `Fr::from_array`, which reduces,
   so for a non-canonical input the two paths disagreed about the value. That was
   harmless only because the transcript mismatch rejected first. Enforcing canonicality
   makes "both paths see the same value" an invariant rather than an accident of
   ordering, so a future change to how the transcript absorbs public inputs cannot
   silently reintroduce L-02's malleability on this surface.

   Integrator note: a caller that passes an unreduced digest as a public input, relying
   on the verifier's reduction to match what the prover committed, will now be rejected.
   Reduce before calling.

The contract is therefore: **canonical encodings throughout the verified tuple —
proof and public inputs — zero-padded Gemini evaluations, and bb-compatible padding
elsewhere.**

Note that proof bytes remain non-unique as a statement identifier even under a fully
canonical policy: an active prover can still vary padding. Do not key deduplication,
replay protection or nullifiers on raw proof bytes.

---

## 5. Out-of-Scope Items (Intentionally Excluded)

| Feature              | BB Component                      | Reason                                                     |
|----------------------|-----------------------------------|------------------------------------------------------------|
| ZK (UltraZKFlavor)   | `ultra_zk_flavor.hpp`             | Hiding polynomial, Libra sumcheck not implemented          |
| Recursive verifier   | `stdlib/honk_verifier/`           | Circuit-native verification only; no recursive composition |
| Mega / ECC / Goblin  | `mega_flavor.hpp`, `goblin/`      | Different flavor with ECC op wires, databus columns        |
| Rollup / IPA         | `ultra_rollup_flavor.hpp`         | IPA claim handling, Grumpkin MSM                           |
| Poseidon2 transcript | `UltraFlavor` (poseidon2 variant) | Only Keccak-256 path is implemented                        |

---

## 6. Test Fixtures

All verification is validated against BB-generated fixtures in `circuits/`:

| Fixture          | Circuit Size | Description                          |
|------------------|--------------|--------------------------------------|
| `simple_circuit` | 2^12         | Basic arithmetic + permutation       |
| `fib_chain`      | 2^12         | Fibonacci sequence in-circuit        |
| `small_circuit`  | 2^12         | Minimal gate set                     |
| `lookup_heavy`   | 2^13         | Heavy lookup-table usage             |
| `range_heavy`    | 2^13         | Heavy range-check usage              |
| `many_pubs`      | 2^12         | Many public inputs                   |
| `identity`       | 2^12         | Identity circuit (contract e2e)      |
| `tornado`        | 2^13         | Tornado-style circuit (contract e2e) |

Test commands:
```bash
# Full Rust test matrix
cargo test --package ultrahonk_soroban_verifier

# WASM release build (Soroban target)
cargo build --package ultrahonk_soroban_verifier --target wasm32v1-none --release

# E2E scripts
./scripts/run_identity_e2e.sh
./scripts/run_localnet_e2e.sh
```

---

## 7. Re-Auditing Instructions

When Barretenberg is upgraded, follow these steps to validate the Rust verifier:

1. **Update the BB source tree** to the new tag and note the old→new tag in this file.
2. **Check constants** in `types.rs` against `ultra_flavor.hpp`. Any change to `NUM_ALL_ENTITIES`, `NUM_PRECOMPUTED`, `NUM_WITNESS`, `NUM_SHIFTED`, `NUM_SUBRELATIONS`, `BATCHED_RELATION_PARTIAL_LENGTH`, or `CONST_PROOF_SIZE_LOG_N` is **CRITICAL**.
3. **Check proof size** in `lib.rs` (`PROOF_FIELDS`, `PROOF_BYTES`) against
   `stdlib_circuit_builders/ultra_flavor.hpp::PROOF_LENGTH_WITHOUT_PUB_INPUTS`, remembering
   that `PROOF_FIELDS` adds `PAIRING_POINTS_SIZE` on top of it.
4. **Audit transcript** (`transcript.rs`) against `transcript.hpp` and `oink_verifier.cpp`. Challenge labels are **not** hashed in either codebase, but the *order* of absorptions must match exactly.
5. **Audit sumcheck** (`sumcheck.rs`) against `sumcheck.hpp`. Verify barycentric weights if `BATCHED_RELATION_PARTIAL_LENGTH` changes.
6. **Audit relations** (`relations.rs`) against `RelationsLib` in `honk_contract.hpp` and `honk_zk_contract.hpp`, function by function, as section 3.4 maps them. Even a single coefficient change breaks verification.
7. **Audit Shplemini** (`shplemini.rs`) against `verifyShplemini` in bb v6.1.0's Solidity verifier, `honk_contract.hpp`, function by function, as section 3.5 maps them. The MSM layout is especially fragile.
8. **Run the full test matrix** (`cargo test --workspace`) and all e2e scripts.
9. **Update this file** with the new BB tag, any changed constants, and the new audit date.

---

## 8. Glossary

| Term               | Meaning                                                                                                                                      |
|--------------------|----------------------------------------------------------------------------------------------------------------------------------------------|
| **Oink**           | The first phase of UltraHonk verification: transcript preamble, wire commitments, lookup commitments, and challenge generation (η, β, γ, α). |
| **Sumcheck**       | Multivariate polynomial identity protocol. The verifier checks round univariates and derives round challenges.                               |
| **Shplemini**      | Batch-opening protocol combining Gemini (folding), Shplonk (batching), and KZG (pairing).                                                    |
| **PPO**            | Pairing Point Object — 16 Fr values appended to public inputs in the permutation argument.                                                   |
| **Gate separator** | Polynomial `pow_β = ∏((1−Xᵢ) + Xᵢ·βᵢ)` used to combine multiple relations into one sumcheck claim.                                           |
| **Domain sep**     | The partial evaluation of `pow_β` at the sumcheck challenges, scaling each relation contribution.                                            |

---

*Last updated: 2026-09-04 — Barretenberg tag (target): v0.87.0*
