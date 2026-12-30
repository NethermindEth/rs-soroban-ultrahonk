# field_proof: a BN254 Fr addition, proven equal to crypto-bigint in Lean

`src/fr_add.rs` adds two BN254 scalar-field elements (`add`). An element is four 64-bit words,
least significant first, with a value below the modulus r.

`src/claim.rs` holds the claim `check_add`, a Rust function that returns `bool`. For `a` and
`b` below r, it compares the words of `add(a, b)` with the words of crypto-bigint's `add_mod`.
For other inputs it returns `true`. The modulus in the claim comes from arkworks (`ark-bn254`),
not from `fr_add.rs`.

Charon and Aeneas translate the crate to Lean, with crypto-bigint and the arkworks modulus
(`lean/FieldProof/Extraction`). `lean/FieldProof/Claim.lean` proves this theorem about the
translation:

```lean
theorem check_add_holds : ∀ x0 x1, @field_proof.claim.check_add x0 x1 = Aeneas.Std.Result.ok true
```

## Reading order

1. `src/fr_add.rs`: the addition.
2. `src/claim.rs`: the claim.
3. `lean/FieldProof/Extraction/Funs.lean`, the last two definitions: `fr_add.add` and
   `claim.check_add` in Lean.
4. `lean/Challenge.lean`: the statement that each claim must satisfy, written by
   `gen_challenge.sh`.
5. `lean/FieldProof/Claim.lean`: `check_add_holds` and its proof.
6. `lean/FieldProof/Add.lean`: `fr_add.add` returns `(a + b) mod r`.
7. `lean/FieldProof/Library.lean`: crypto-bigint's `add_mod` returns `(x + y) mod p`.

## Files

| File | Written by | What it is |
|---|---|---|
| `src/fr_add.rs` | hand | The addition. Proven for the 64-bit build. |
| `src/claim.rs` | hand | The claim. Trusted: it must say what its doc comment says. |
| `lean/FieldProof/Extraction/*.lean` | Aeneas | The crate and its dependencies in Lean. |
| `gen_challenge.sh` | hand | Writes `Challenge.lean` and `comparator.json` from Charon's output. |
| `lean/Challenge.lean` | `gen_challenge.sh` | The statements, proven by `sorry`. The one committed file allowed to contain `sorry`. |
| `lean/comparator.json` | `gen_challenge.sh` | The `lake comparator` configuration. |
| `lean/FieldProof.lean` | hand | The solution: imports every `check_*_holds`. |
| `lean/FieldProof/Claim.lean` | hand | `check_add_holds`. |
| `lean/FieldProof/Add.lean` | hand | Proof about `fr_add.add`. |
| `lean/FieldProof/Library.lean` | hand | Proofs about the crypto-bigint calls. |
| `lean/FieldProof/Words.lean` | hand | The number that an array of words holds. |
| `check.sh` | hand | Runs every gate. |

## The gate

`check.sh` runs these steps in order and stops at the first failure. `lake comparator` (step 4)
is the check that counts. The other steps make sure that its input is the reviewed Rust.

1. **Inputs.** It fails if any file under `formal/` is not on its allowlist (for example
   `lean/lakefile.lean`, `build.rs`, a committed `lean/.lake/build`, or
   `Extraction/FunsExternal.lean`), if a file is a symlink, or if `.cargo/config.toml`,
   `rust-toolchain` or `rust-toolchain.toml` (in `formal/` or at the repository root) or
   `lean/.lake/package-overrides.json` exists. It fails
   if `src/` uses `cfg`, `cfg_attr`, `path`, `include`, `env`, `charon` or `aeneas` (see below),
   or if `Cargo.toml` uses `patch`, `replace`, `metadata`, `build`, `path`, `target` or `cfg`.
   Then it deletes `lean/.lake/build`, so no earlier build is reused.
2. **Dependencies.** `cargo metadata --locked` must show one crate of ours, and every other crate
   must come from crates.io. Every cargo command that resolves dependencies runs with
   `--locked`, so `Cargo.lock` is used as committed.
3. **Generated files.** Charon (`target/f.llbc`) and Aeneas (`lean/FieldProof/Extraction`)
   translate the crate again. `gen_challenge.sh` reads `target/f.llbc` with `jq`. For each
   function `field_proof::claim::check_*`, `lean/Challenge.lean` states
   `theorem check_*_holds : ∀ x0 …, @field_proof.claim.check_* x0 … = Aeneas.Std.Result.ok true`
   with one argument per Rust input, and `lean/comparator.json` names the theorem. The script
   fails if there is no claim, or if a `check_*` anywhere in the crate (a nested module, an
   `impl` or a trait included) is not a direct item of `claim`, has no translated body, is
   generic or does not return `bool`. Then `check.sh` fails if any file under `formal/`, other
   than the ignored `target/` and `lean/.lake`, differs from the index, or if a `fn check_*` in
   the text of `claim.rs` is not a claim. So a file that a tool writes or changes is caught too.
4. **Proofs.** `lake comparator` builds `Challenge` and the solution `FieldProof` and exports
   both. It fails unless, for each named theorem, the solution's statement is the same term as
   the challenge's, every constant the statement uses is the same in both, the proof uses no
   axiom outside `propext`, `Quot.sound` and `Classical.choice`, and both the Lean kernel and
   nanoda accept the export. A `sorry` adds the axiom `sorryAx` and `native_decide` adds
   `Lean.ofReduceBool`, so the gate rejects both. This is the only step that compiles proof
   files.

At the end, `check.sh` prints the names of the proven claims.

Charon translates for the build machine, not for wasm32: there, crypto-bigint has 32-bit words
and the claim does not compile. So `src/` must not contain `cfg`, which could give the Wasm
build a different body. `path` and `include` could compile a file that nobody reads, and a
`charon` or `aeneas` attribute could hide or rename a claim.

### Sandbox and clean checkout

`lake comparator` builds the code in a `bwrap` sandbox, which needs Linux with unprivileged user
namespaces. On other systems `check.sh` runs it with `--inadvisably-no-sandbox`. Without the
sandbox, code in a proof file runs with the user's rights while it compiles, so only the CI run
on Linux is authoritative.

A proof file can also write to `lean/.lake`, for example to change the Aeneas library in
`lean/.lake/packages`, and a later run then uses the changed copy. CI uses no cache, so each run
starts from a fresh download. Locally, delete `lean/.lake` after you run proof files you do not
trust, and before a run whose result you rely on.

### What the gate does not check

- A `sorry`, an axiom or a `native_decide` in a lemma that no claim uses. These do not change
  what the claims prove.
- That a crates.io dependency is the right crate. A person reads `Cargo.toml` and `Cargo.lock`
  when they change.

## Trusted base

| Item | What to check |
|---|---|
| `src/claim.rs` | Each `check_*` says what its doc comment says. |
| crypto-bigint 0.5.5 | The reference. Translated, not trusted to be correct. |
| ark-bn254 0.5.0 | Supplies the modulus. The proof shows it equals `fr_add::R`. |
| Charon `nightly-2026.12.15`, Aeneas `nightly-2026.12.22-6aaefc2` | The translation of Rust to Lean. |
| `check.sh`, `gen_challenge.sh`, jq 1.7 or later | The gate and the statements. |
| Lean 4.36.0: `lake comparator`, the kernel and nanoda | Compare the statements and check every proof. |

When the Aeneas version changes, compare the prebuilt Lean library from the release once with a build from source (`lake build` in `backends/lean`): all `.olean` files must be identical.

## Files a person reads

| File | When |
|---|---|
| `src/claim.rs` | Every change to the crate. Each `check_*` must say what its doc comment says. |
| `src/fr_add.rs` | When it changes. The proof covers the 64-bit build only, so look for code that depends on the target, such as `cfg_select!` or `#[no_mangle]`. |
| `Cargo.toml`, `Cargo.lock`, `src/lib.rs` | When they change. |
| `check.sh`, `gen_challenge.sh` | When they change. |
| `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain` | When they change. |
| `.github/workflows/formal.yml` (Charon and Aeneas versions and hashes) | When it changes. |

No person reads the other files. The proofs are checked by the gate, and the generated files are
compared with what the tools generate.

## How this example differs from the optimised verifier

The optimised verifier, which later pull requests add, keeps nine 29-bit limbs in `u32` and lets
values grow to `2r` between operations. This example uses four 64-bit words, the word size of
crypto-bigint, and keeps every value below r. The method is the same; the limb layout and the
value range are not.

## Reproduce

Run from this directory (`formal/`). `charon` and `aeneas` must be on `PATH`, or set `CHARON` and
`AENEAS` to their paths. `gen_challenge.sh` needs jq 1.7 or later.

```sh
git add -A . && bash check.sh
```

`check.sh` checks the files as staged: an unstaged change under `formal/` fails step 3.

The first run needs `lake exe cache get` in `lean/` to download Mathlib. On Linux, `bwrap` must
be on `PATH` (`apt-get install bubblewrap`), and Ubuntu 24.04 needs
`sysctl kernel.apparmor_restrict_unprivileged_userns=0`.
