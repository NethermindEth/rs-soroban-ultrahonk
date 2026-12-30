#!/usr/bin/env bash
# Runs every gate of the formal crate. Exits non-zero on the first failure.
# Needs git, cargo, charon, aeneas, jq 1.7 or later and lake.
# CHARON and AENEAS override the charon and aeneas on PATH.
set -euo pipefail
cd "$(dirname "$0")"
CHARON=${CHARON:-charon}
AENEAS=${AENEAS:-aeneas}

fail() {
  echo "check.sh: $1" >&2
  exit 1
}

[ $# -eq 0 ] || fail "usage: check.sh"

# Step 1: inputs. Any other file under formal/ can change what is checked, so none may exist.
# README.md says which of these files a person reads, and when.
allowed='^(\.gitignore|README\.md|check\.sh|gen_challenge\.sh|Cargo\.(toml|lock)'
allowed+='|src/(lib|claim|fr_add)\.rs|lean/(lakefile\.toml|lake-manifest\.json|lean-toolchain'
allowed+='|Challenge\.lean|comparator\.json|FieldProof\.lean|FieldProof/[A-Za-z]+\.lean'
allowed+='|FieldProof/Extraction/(Types|Funs)\.lean))$'
extra=$(git ls-files --cached --others --exclude-standard . | grep -vE "$allowed" || true)
[ -z "$extra" ] || fail "files outside the allowlist: $(echo $extra)"
# Mode 100644 or 100755 only: a symlink or a submodule could point outside the list.
links=$(git ls-files --stage . | awk '$1 != "100644" && $1 != "100755" { print $4 }')
[ -z "$links" ] || fail "symlinks or submodules: $(echo $links)"

# Cargo, rustup and Lake also read these files. Each can replace a dependency or the toolchain.
root=$(git rev-parse --show-toplevel)
for f in {.,"$root"}/{.cargo/config.toml,.cargo/config,rust-toolchain,rust-toolchain.toml} \
  lean/.lake/package-overrides.json; do
  [ ! -e "$f" ] && [ ! -L "$f" ] || fail "$f must not exist: it can replace a dependency or tool"
done

# Rust that builds differently for another target, reads another file or hides an item from
# Charon. Charon cannot translate for wasm32 here: crypto-bigint has 32-bit words there.
if grep -nwE 'cfg|cfg_attr|path|include|include_str|include_bytes|env|option_env|charon|aeneas' \
  src/*.rs; then
  fail "src/ uses a word that is not allowed (line above)"
fi
# Cargo.toml keys that replace a dependency, run a build script, move a source file or pass
# options to Charon.
if grep -nwE 'patch|replace|metadata|build|path|target|cfg' Cargo.toml; then
  fail "Cargo.toml uses a word that is not allowed (line above)"
fi

# Our own Lean build output. A committed or earlier build could replace a compiled proof.
# Dependency builds in lean/.lake/packages stay.
rm -rf lean/.lake/build

# Step 2: dependencies. Cargo.lock as committed, one crate of ours, every other from crates.io.
meta=$(cargo metadata --locked --format-version 1)
[ "$(jq '.workspace_members | length' <<<"$meta")" = 1 ] || fail "formal/ must hold one crate"
bad=$(jq -r '.workspace_members as $ours | .packages[] | select(.id as $id | $ours | index($id) | not)
  | select(.source != "registry+https://github.com/rust-lang/crates.io-index") | .id' <<<"$meta")
[ -z "$bad" ] || fail "dependencies not from crates.io: $bad"

cargo fmt --check
cargo clippy --locked --all-targets -- -D warnings

# Step 3: the committed generated files must be what the tools generate from the Rust now.
"$CHARON" cargo --preset=aeneas --include 'crypto_bigint::_' --include 'ark_bn254::_' \
  --include 'ark_ff::biginteger::BigInt' --dest-file target/f.llbc -- --locked
"$AENEAS" -backend lean -split-files -no-progress-bar target/f.llbc \
  -dest lean -subdir FieldProof/Extraction
# Writes lean/Challenge.lean and lean/comparator.json from the claim.check_* in target/f.llbc.
bash gen_challenge.sh
# Every file under formal/ must equal the index, which equals HEAD on a clean checkout and holds
# what a commit takes. A line "X " differs only between HEAD and the index; any other line is a
# new or changed file, also one that a tool wrote. Ignored files (target/, lean/.lake) are exempt.
changed=$(git status --porcelain --untracked-files=all -- . | grep -v '^. ' || true)
[ -z "$changed" ] || fail "a file differs from the committed one: $(echo $changed)"
# Each `fn check_*` in the text of claim.rs must be a claim: Charon must not have skipped one.
for f in $(grep -oE 'fn[[:space:]]+check_[A-Za-z0-9_]+' src/claim.rs | awk '{ print $2 }'); do
  jq -e --arg t "${f}_holds" '.theorem_names | index($t)' lean/comparator.json >/dev/null ||
    fail "src/claim.rs has fn $f, but it is not a claim"
done

# Step 4: the proofs.
cd lean
# Fails unless each theorem in comparator.json proves the Challenge.lean statement, with no axiom
# outside propext, Quot.sound and Classical.choice, and both the Lean kernel and nanoda accept it.
# `lake env` puts the toolchain's nanoda_bin on PATH. The bwrap sandbox needs Linux; elsewhere
# the run is unsandboxed and not authoritative.
args=()
[ "$(uname -s)" = Linux ] || args+=(--inadvisably-no-sandbox)
lake env lake comparator "${args[@]}"

echo "check.sh: passed. Proven for every input:"
jq -r '.theorem_names[] | "  claim::" + sub("_holds$"; "")' comparator.json
