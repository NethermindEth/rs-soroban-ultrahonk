# formal: the optimised verifier equals the published one

One claim, `check_verify` (`src/verify_checks.rs`), says that the optimised verifier
equals the one published as 0.2.0-beta.1. For every key, proof, public inputs and flavour, loading
and storing the key and then verifying one proof makes the same host calls in the same order and
ends with the same result. Only the hash, MSM, addition, multiplication and pairing calls are
compared. Host calls for field arithmetic are not, because the two verifiers compute the same
values in different ways. `check_verify_holds` (`lean/FieldProof/ClaimsVerify.lean`) proves the
claim. It is the only claim, and the stages of the verifier are lemmas under it.

**Both verifiers are still incomplete.** Each one:

- loads, stores and reloads the key
- parses the proof
- checks the public inputs
- computes the transcript challenges
- computes the public-input delta
- runs sumcheck
- runs the consistency check and Shplemini

and then accepts. The claim covers the host calls and the errors of those stages. The value that a
stage returns is covered once a later stage uses it. `check_verify` itself does not change when a
stage is added to both.

### What you trust

A person has to trust five things. The proof covers none of them. The [trusted base](#trusted-base)
has a row for each file.

1. **The claim:** `check_verify` and the code it calls to compare the two sides.
2. **The tools:** Charon, Aeneas, Lean and the gate.
3. **The published verifier as rewritten:** `src/reference_verify.rs` and the `reference_*` files
   that it names.
4. **The host:** the Soroban host meets the conditions below.
5. **The build from Rust to Wasm:** the theorem is about the Rust source, so the Rust compiler and
   `wasm-opt`, which `stellar contract build --optimize` runs on the compiler's output, must keep
   its behaviour.

### What the host must do

The claim models no host operation, so it says something about the real host only if:

- **Answers depend only on inputs.** The same call with the same inputs gets the same answer, or
  traps both times. This includes the curve check.
- **Field arithmetic is exact.** The published verifier adds, subtracts, multiplies, raises to
  powers and inverts through host calls (`bn254_fr_add`, `bn254_fr_sub`, `bn254_fr_mul`,
  `bn254_fr_pow` and `bn254_fr_inv`). The `reference_*` files compute the same operations with
  crypto-bigint, so the claim is about the published code only if each of these host calls returns
  the exact result modulo r.
- **Conversions and comparisons are exact.** The published verifier turns 32 bytes into a field
  element with the SDK's `Bn254Fr::from_bytes` and compares `U256` values on the host. The
  `reference_*` files assume that the first gives the big-endian number modulo r, and that the
  second compares the exact numbers.
- **Inverses are correct.** The optimised verifier asks the host for inverses too, and checks
  each one. If the host returned a wrong one, the optimised verifier would reject the proof, not
  accept it.
- **The curve check does not trap** when both coordinates are below p.

`HostLog` panics on the inverse of zero, on a curve check with a coordinate of p or more, and when
the core asks for an MSM with no term, with more than `MAX_MSM_SIZE` terms or with lists of
different lengths. So the claim also shows that the optimised verifier asks for none of them.

The hash, the group operations and the pairing need not be correct for the two verifiers to
agree, because both make the same calls. They must be correct for either verifier to be sound.

### What the claim leaves out

- **More than 2 GiB (2^31 bytes) of public inputs.** `check_verify` returns `true` for them. The
  first hash copies the key hash, the inputs and a tail into one `Vec`, whose length must stay below
  `usize::MAX`. No other input needs a bound.
- **Wrong inverses.** When the host answers an inverse request wrongly, the claim says only that
  the optimised verifier rejects.
- **Cost.** A call that runs out of CPU or memory fails, whatever the claim says. The Wasm stack
  and the contract's memory are not modelled either.
- **The getters** `vk_hash()`, `vk_bytes()` and `flavour()` of the verifier.
- **A contract that does not store the parsed key.** The claim verifies with a key that was stored
  and reloaded, as `contracts/rs-soroban-ultrahonk` does. `contracts/identity` loads the raw key
  on every call instead.

## How the proof works

Charon and Aeneas translate this crate and `ultrahonk-core` to Lean. The gate ([The gate](#the-gate))
writes the statement `∀ inputs, verify_checks.check_verify inputs = ok true`, and `lake comparator`
fails unless `check_verify_holds` proves exactly that with no axiom outside the three standard
ones. `ok` also means that neither side panics.

Both sides run on a `HostLog` (`src/host_log.rs`). It records each host call and answers from the
inputs of the claim, so the proof covers every answer the host could give. The proof takes the
stages of `verify` one at a time. Each stage lemma starts from two logs that differ at most in
the inverse requests, and says that both sides then make the same calls and hold the same values,
or fail with the error of the same name. Most lemmas compare each side with one model over the
field of integers modulo r.

| Stage | Lean files in `lean/FieldProof/` |
|---|---|
| Kernel arithmetic (`mont.rs`) and crypto-bigint | `Carry*`, `Products*`, `ClaimsPow`, `ClaimsSop`, `Library*` |
| Key load, store and reload | `Vk*`, `KeyParseStage` |
| Proof parser | `Parser*`, `ClaimsParser` |
| Public inputs and their delta | `PublicInputs*` |
| Transcript | `Transcript*` |
| Relations and sumcheck | `Rel*`, `Sumcheck*`, `BatchInverse` |
| ZK consistency check and Shplemini | `Consistency*`, `Shplemini*` |
| All stages together | `TopOutline`, `StageRels`, `StageFields`, `TopCheck`, `ClaimsVerify` |

`lean/gen_products.py` and `lean/gen_steps.py` write the `Products*` files after a change to the
kernel. Lean checks those files like any other proof, so neither script is trusted. `check.sh`
does not run them.

## How the reference differs from develop

Each `reference_*` file marks its changes with `// differs:`. Two files need more than that.

`src/reference_proof.rs` is a rewrite by hand of develop's `load_proof` and `pairing_points`, not
a copy. Only `combine_limbs` is copied literally.

| Develop (f5b60dd) | `src/reference_proof.rs` | Why the behaviour is the same |
|---|---|---|
| `Reader::word` returns `ProofLength` past the end | The read panics | The exact length check makes both unreachable; the claim also excludes a panic. |
| `fr_is_canonical` compares bytes with r, `fp_in_range` with p | Both compare numbers | Same order. |
| `Fr` is a host value | `Fr` is its canonical number | The claim compares canonical values. |
| `G1Point::try_from_xy` calls the host's curve check | `CurveCheck`, a claim input | `bad` can match any host check on one proof. |
| `*point == infinity` compares host objects | Compares the 64 bytes with zero | The infinity point has zero bytes. |
| `(1..=25).contains(&log_n)` | `log_n == 0 \|\| log_n > 25` | Same set. |
| Copies the proof into a buffer | Reads the slice directly | Same bytes. |
| One function with `if let Some(zk)` | Four stages with `fr_if` and `g1_if` | Same reads in the same order. |
| `for` loops, iterators and closures | `while` loops and small functions | Same reads in the same order. |
| ZK part created at the start | ZK part filled, then dropped for non-ZK | A non-ZK proof has no ZK part in both. |
| `debug_assert!` that no word is left | Removed | The exact length check implies it. |

`src/reference_vk.rs`, and `public_inputs_valid` in `src/reference_public_inputs.rs`:

| Develop (f5b60dd) | `src/reference_vk.rs`, `public_inputs_valid` | Why the behaviour is the same |
|---|---|---|
| `u64::from_be_bytes` of the last eight bytes of a header word | Lowest 64-bit word of the word's number | The last eight big-endian bytes are that word. |
| `(1..=25).contains(&n)` | `n == 0 \|\| n > 25` | Same set. |
| `commitments[..].contains(&infinity)` compares host objects | Compares the 64 bytes with zero | The infinity point has zero bytes. |
| `try_from_xy` and Keccak-256 call the host | `HostLog`: `bad` and `digests`, claim inputs | They can match any host on one key. |
| `Fr` is a host value | `Fr` is its canonical number | The claim compares canonical values. |
| A stored verifier is three ledger values | `StoredVerifier`, two byte arrays | The flavour is stored and read unchanged. That the ledger returns what it was given is trusted. |
| Public inputs read from the host 32 words at a time | One slice | Same words in the same order. |
| `num_public_inputs.checked_sub(8)` | A comparison, then a subtraction | Same rejection below eight. |
| Array patterns, iterators and closures | `while` loops and word reads | Same reads in the same order. |

## Trusted base

A reviewer reads these files and trusts these tools. Every other Lean file is checked by Lean.

| Item | What to check |
|---|---|
| `src/reference.rs` | Each wrapper is the crypto-bigint call it names. |
| `src/reference_sumcheck.rs` | It is develop's `compute_next_target_sum`, `partially_evaluate_pow` and `verify_sumcheck`. |
| `src/reference_consistency.rs` | It is develop's `check_evals_consistency`. |
| `src/reference_public_inputs.rs` | It is develop's `compute_public_input_delta`, with a Fermat inverse in place of the host inverse, and its check of the public inputs. |
| `src/reference_relations.rs` | It is develop's `accumulate_relation_evaluations`. |
| `src/reference_transcript.rs` | It is develop's `generate_transcript`, with the types and constants it uses. |
| `src/reference_proof.rs` | It behaves as develop's `load_proof`, `pairing_points` and `G1Point::try_from_xy`. It is a rewrite by hand, not a copy: [this table](#how-the-reference-differs-from-develop) lists each difference. |
| `src/verify_checks.rs` | `check_verify` runs both verifiers on the same input, each on its own log: load the key, store it, reload it, verify. It returns `true` only if the calls are equal and both accept or both give the error of the same name, or, after a wrong inverse, if the optimised side rejects the proof. Its only exception is more than 2^31 public-input bytes. |
| `src/reference_verify.rs` | It is develop's `UltraHonkVerifier::verify` up to the last stage listed at the top of this file: the same stages in the same order with the same errors. Its module doc says which `reference_*` module holds each develop file, and `// differs:` marks each other change. |
| `src/reference_vk.rs` | It is develop's `load_vk`, and the reload of a stored key. |
| `src/reference_shplemini.rs` | It is develop's `verify_shplemini` and the functions it calls, except `check_evals_consistency`. |
| `src/reference_error.rs` | `VerifyError` has develop's variants. |
| `src/host_log.rs` | `HostLog` appends one `Call` with every input for each hash, MSM, addition, multiplication and pairing check, and returns the next answer of that kind. `inverse_words` appends to `hints` instead, because the two verifiers ask for different inverses: the references compute each one with crypto-bigint, and the core checks each answer. `Host::g1_msm` panics on lengths that `SorobanHost` or the host refuses. Curve checks are not logged: `Curve::point` and `CurveCheck::is_on_curve` reject exactly the points in `bad`; `same_calls` compares every input of every call. |
| `crates/ultrahonk-core/src/host.rs` | The `Host` trait: declarations only, no code. |
| `crates/ultrahonk-core/src/`, except `host.rs` | Not trusted: `check_verify` runs this code, and the proof covers what it runs. |
| crypto-bigint 0.5.5 | Its source is translated, not trusted; the reference computes with it. |
| `check.sh`, `gen_challenge.sh`, jq 1.7 or later | The gate, and the statement of each claim, as [The gate](#the-gate) says. |
| `lean/lakefile.toml` | The build. It decides what `Challenge` and `FieldProof` are. |
| Charon `nightly-2026.12.15`, Aeneas `nightly-2026.12.22-6aaefc2` | The translation of Rust to Lean. |
| Lean 4.36.0: `lake comparator`, the kernel and nanoda | Compare the statements and check every proof. |

When the Aeneas version changes, compare the prebuilt Lean library from the release once with a build from source (`lake build` in `backends/lean`): all `.olean` files must be identical.

## The gate

`check.sh` runs these steps in order and stops at the first failure. `lake comparator` (step 4)
is the check that counts. The other steps make sure that its input is the reviewed Rust.

1. **Inputs.** It fails if a file under `formal/` or `crates/ultrahonk-core/` is not on its
   allowlist (for example `lean/lakefile.lean`, `build.rs`, a committed `lean/.lake/build`,
   `Extraction/FunsExternal.lean` or a script in `lean/scripts/`), or if a file is a symlink.
   It fails if `formal/` or the repository root has a Cargo config file (`.cargo/config.toml` or
   `.cargo/config`) or a toolchain file (`rust-toolchain` or `rust-toolchain.toml`), or if
   `lean/.lake/package-overrides.json` exists. It clears every `CARGO*`, `RUST*` and `CHARON_*`
   variable of the caller, such as `RUSTFLAGS` and `CARGO_BUILD_RUSTFLAGS`, except the tools' home
   folders and Cargo's network settings, because such a variable can change the translated code.
   It fails if `src/main.rs` exists, because Charon
   could translate a `check_verify` in it instead of the real one. It fails if `src/` or
   `crates/ultrahonk-core/src/` uses `cfg`, `cfg_attr`, `cfg_select`, `path`, `include`,
   `include_str`, `include_bytes`, `env`, `option_env`, `charon`, `aeneas` or `Drop`, with the
   exceptions in [Banned words](#banned-words). It fails if `Cargo.toml` or
   `crates/ultrahonk-core/Cargo.toml` uses `patch`, `replace`, `metadata`, `build`, `path`,
   `target` or `cfg`, except the `path` of `ultrahonk-core` in `Cargo.toml`. Then
   it deletes `lean/.lake/build`, so no earlier build is reused.
2. **Dependencies.** `cargo metadata --locked` must show one crate of ours (`field_proof`), plus
   `ultrahonk-core` from `crates/ultrahonk-core`. Every other crate must come from crates.io.
   Every cargo command runs with `--locked`, so `Cargo.lock` is used as committed.
   `ultrahonk-core` may have dev-dependencies only. Each Lean package in `lean/.lake/packages`
   must be at the commit in `lean/lake-manifest.json`, with no local edit.
3. **Generated files.** Charon (`target/f.llbc`) and Aeneas (`lean/FieldProof/Extraction`)
   translate the crate again, and the `Source:` paths in the generated comments become relative
   to the repository root. `gen_challenge.sh` reads `target/f.llbc` with `jq`. A claim module
   is a module whose name ends in `_checks`: today only `verify_checks`. For each function
   `field_proof::M::check_*` of a claim module `M`, `lean/Challenge.lean` states
   `theorem check_*_holds : ∀ x0 …, @field_proof.M.check_* x0 … = Aeneas.Std.Result.ok true`
   with one argument per Rust input, and `lean/comparator.json` names the theorem. The script
   fails if there is no claim, if two claim modules have a function of the same name, or if a
   `check_*` anywhere in `field_proof` (a reference module, a nested module, an `impl` or a
   trait included) is not a direct item of a claim module, has no translated body, is generic
   or does not return `bool`. Aeneas writes a loop as separate `_loop` functions; Charon's
   output has no such functions, so they are not claims. Then `check.sh` fails if `git status`
   shows a file under `formal/` or `crates/ultrahonk-core/` that is new or differs from the
   index: the regenerated files must equal the committed ones, and no step may write another
   file. It also fails if a `fn check_*` in the text of a claim module is not a claim.
4. **Proofs.** `lake comparator` builds `Challenge` and the solution `FieldProof` and exports
   both. It fails unless, for each named theorem, the solution's statement is the same term as
   the challenge's, every constant the statement uses is the same in both, the proof uses no
   axiom outside `propext`, `Quot.sound` and `Classical.choice`, and both the Lean kernel and
   nanoda accept the export. A `sorry` adds the axiom `sorryAx` and `native_decide` adds
   `Lean.ofReduceBool`, so the gate rejects both.

At the end, `check.sh` prints the proven claim as `module::function`. `lean/Challenge.lean` states it.

A diff of `lean/Challenge.lean` shows every change to what is proven. A removed line is a
dropped claim, and the change needs a stated reason.

### Banned words

Charon translates for the build machine, not for wasm32: there, crypto-bigint has 32-bit words.
So `cfg` could give the Wasm build a body that Charon never saw. `path` and `include` could
compile a file that nobody reads, `env` could read a value from the build machine, and a
`charon` or `aeneas` attribute could hide or rename a claim. Aeneas leaves out the `drop` call of an
`impl Drop` without a warning, so a panic there would go unseen.

`formal/src/` has no exception. `crates/ultrahonk-core/src/` has three, each matched as a whole line:

- `#![cfg_attr(not(test), no_std)]` as line 1 of `lib.rs`. Charon and the contract build both
  compile without `test`, so both see `no_std`.
- `#[cfg(test)]`. Neither Charon nor the contract build compiles the item it marks, so both
  see the same code.
- The `$f:path` fragment of the operator macros in `field.rs`. It is a macro argument kind,
  not an attribute.

Not covered for `crates/ultrahonk-core`:

- Code under `#[cfg(test)]`. It is not translated and not proven. It runs only in
  `cargo test`.
- The contract build itself: `crates/ultrahonk-soroban-verifier` and the contracts, which will
  call the core, the root `Cargo.toml` profiles and the flags that the build scripts pass to `rustc`.
- The compiler. Charon reads the MIR of its own nightly `rustc` for the build machine; the
  contract build uses its own `rustc` for `wasm32v1-none`, then `wasm-opt` with `--optimize`. The source is the same, because no
  other `cfg` is allowed. Aeneas leaves the width of `usize` open (32 or 64 bits), so the
  proofs hold for both, with one exception: it computes constant array lengths for 64 bits. An array
  length that depends on the size of `usize` would be wrong for wasm32, and the code has none.

### Sandbox and clean checkout

`lake comparator` builds the code in a `bwrap` sandbox, which needs Linux with unprivileged user
namespaces. On other systems `check.sh` runs it with `--inadvisably-no-sandbox`. Without the
sandbox, code in a proof file runs with the user's rights while it compiles, so only the CI run
on Linux (`.github/workflows/formal.yml`) is authoritative.

### What the gate does not check

- A `sorry`, an axiom or a `native_decide` in a lemma that the claim does not use. These do not
  change what the claim proves.
- The compiled files inside `lean/.lake/packages`, which Git ignores. The note under the
  [trusted base](#trusted-base) says how to check the prebuilt Aeneas library.
- A Cargo config file in the caller's Cargo home folder or above the repository. Such a file can
  hold compiler flags, and CI has none.
- That a crates.io dependency is the right crate. A person reads `Cargo.toml` and `Cargo.lock`
  when they change.

## Files a person reads

| File | When |
|---|---|
| `src/verify_checks.rs`, `src/host_log.rs` | Every change. `check_verify` must say what its doc comment says. |
| `src/reference*.rs` | Every change. Each must be the develop code or the crypto-bigint call it names. |
| `crates/ultrahonk-core/src/*.rs`, `crates/ultrahonk-core/src/field/mont.rs` | When they change. `check_verify` covers this code, so `check.sh` fails until the proof fits the change. |
| `Cargo.toml`, `Cargo.lock`, `src/lib.rs`, `crates/ultrahonk-core/Cargo.toml` | When they change. |
| `check.sh`, `gen_challenge.sh` | When they change. |
| `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain` | When they change. |
| `.github/workflows/formal.yml` (Charon and Aeneas versions and hashes) | When it changes. |

No person reads the other files. The proofs and the `gen_*.py` helpers are
checked by the gate. The generated files are compared with what the tools generate. There are no Rust tests in `formal/`:
only the proofs count as evidence.

## Reproduce

Run from this directory (`formal/`). `charon` and `aeneas` must be on `PATH`, or set `CHARON`
and `AENEAS` to their paths. `check.sh` also needs `git`, `perl`, jq 1.7 or later and `lake`.

```sh
bash check.sh
```

The first run needs `lake exe cache get` in `lean/` to download Mathlib. On Linux, `bwrap` must
be on `PATH` (`apt-get install bubblewrap`), and Ubuntu 24.04 needs
`sysctl kernel.apparmor_restrict_unprivileged_userns=0`.
