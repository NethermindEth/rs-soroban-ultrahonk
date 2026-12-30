# formal: the optimised code equals the reference

One claim, `check_mul` (`src/field_checks.rs`), says that our multiplication of BN254 scalar-field
elements equals crypto-bigint's, for every two 32-byte inputs. `check_mul_holds`
(`lean/FieldProof/ClaimsField.lean`) proves it.

`ultrahonk-core` also holds the other parts of the optimised verifier, and `src/host_log.rs` the host that
both verifiers will run on. No claim covers them yet.

Charon and Aeneas translate this crate and `ultrahonk-core` to Lean. The gate ([The gate](#the-gate))
writes the statement `∀ inputs, field_checks.check_mul inputs = ok true`, and `lake comparator`
fails unless `check_mul_holds` proves exactly that with no axiom outside the three standard
ones. `ok` also means that the code does not panic.

`lean/gen_products.py` and `lean/gen_steps.py` write the `Products*` files after a change to the
kernel. Lean checks those files like any other proof, so neither script is trusted. `check.sh`
does not run them.

## Trusted base

A reviewer reads these files and trusts these tools. Every other Lean file is checked by Lean.

| Item | What to check |
|---|---|
| `src/field_checks.rs` | `check_mul` says what its doc comment says. |
| `src/reference.rs` | Each wrapper is the crypto-bigint call it names. |
| `src/reference_transcript.rs` | `decode` reads 32 big-endian bytes as a number modulo r. |
| `src/reference_proof.rs` | The point readers behave as the ones that develop's `load_proof` uses. |
| `src/reference_verify.rs` | `word_at` returns the 32 bytes from `start`. |
| `src/reference_shplemini.rs` | `P` is the BN254 base-field modulus. |
| `src/reference_error.rs` | `VerifyError` has develop's variants. |
| `src/host_log.rs` | `HostLog` appends one `Call` with every input for each hash, MSM, addition, multiplication and pairing check, and returns the next answer of that kind. `inverse_words` appends to `hints` instead, because the two verifiers ask for different inverses: the references compute each one with crypto-bigint, and the core checks each answer. `Host::g1_msm` panics on lengths that `SorobanHost` or the host refuses. Curve checks are not logged: `Curve::point` and `CurveCheck::is_on_curve` reject exactly the points in `bad`; `same_calls` compares every input of every call. |
| `crates/ultrahonk-core/src/host.rs` | The `Host` trait: declarations only, no code. |
| `crates/ultrahonk-core/src/`, except `host.rs` | `check_mul` covers the multiplication in `field.rs`. No claim covers the rest yet. |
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
   could translate a `check_mul` in it instead of the real one. It fails if `src/` or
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
   is a module whose name ends in `_checks`: today only `field_checks`. For each function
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
| `src/field_checks.rs` | Every change. `check_mul` must say what its doc comment says. |
| `src/reference*.rs` | Every change. Each must be the develop code or the crypto-bigint call it names. |
| `crates/ultrahonk-core/src/*.rs`, `crates/ultrahonk-core/src/field/mont.rs` | When they change. |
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
