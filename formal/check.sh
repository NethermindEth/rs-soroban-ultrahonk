#!/usr/bin/env bash
# Runs every gate of the formal crate. Exits non-zero on the first failure.
# Needs git, cargo, charon, aeneas, perl, jq 1.7 or later and lake.
# CHARON and AENEAS override the charon and aeneas on PATH.
set -euo pipefail
cd "$(dirname "$0")"
CHARON=${CHARON:-charon}
AENEAS=${AENEAS:-aeneas}
root=$(git rev-parse --show-toplevel)
core=../crates/ultrahonk-core # The verifier crate that the claims translate and call.
c='\.\./crates/ultrahonk-core' # $core as a regex.

fail() {
  echo "check.sh: $1" >&2
  exit 1
}

# Prints each line of the files $3... that uses a word of the regex $1, unless the line,
# written as "file:number:text", matches the regex $2.
banned() {
  local words=$1 allow=$2
  shift 2
  grep -HnwE "$words" "$@" | grep -vE "$allow" || true
}

[ $# -eq 0 ] || fail "usage: check.sh"

# Step 1: inputs. Any other file under formal/ or $core can change what is checked, so none may
# exist. README.md says which of these files a person reads, and when.
allowed='^(\.gitignore|README\.md|check\.sh|gen_challenge\.sh|Cargo\.(toml|lock)|src/[a-z_]+\.rs'
allowed+='|lean/(lakefile\.toml|lake-manifest\.json'
allowed+='|lean-toolchain|gen_[a-z]+\.py|Challenge\.lean|comparator\.json|FieldProof\.lean'
allowed+='|FieldProof/[A-Za-z]+\.lean|FieldProof/Extraction/(Types|Funs)\.lean))$'
core_allowed='^(Cargo\.toml|LICENSE-(APACHE|MIT)|src/[a-z_]+\.rs|src/field/[a-z_]+\.rs)$'
for d in . "$core"; do
  a=$allowed
  [ "$d" = . ] || a=$core_allowed
  extra=$(git -C "$d" ls-files --cached --others --exclude-standard . | grep -vE "$a" || true)
  [ -z "$extra" ] || fail "files outside the allowlist of $d: ${extra//$'\n'/ }"
  # Mode 100644 or 100755 only: a symlink or a submodule could point outside the list.
  links=$(git -C "$d" ls-files --stage . | awk '$1 != "100644" && $1 != "100755" { print $4 }')
  [ -z "$links" ] || fail "symlinks or submodules in $d: ${links//$'\n'/ }"
done

# Cargo, rustup and Lake also read these files. Each can replace a dependency, the compiler or,
# for src/main.rs, the crate that holds the claim.
for f in {.,"$root"}/{.cargo/config.toml,.cargo/config,rust-toolchain,rust-toolchain.toml} \
  lean/.lake/package-overrides.json src/main.rs; do
  [ ! -e "$f" ] && [ ! -L "$f" ] || fail "$f must not exist: it can replace what is checked"
done
# Cargo and Charon also take settings from the caller's environment. RUSTFLAGS, for example, can
# change the translated code. Keep only where the tools live and how they reach the network.
for v in $(compgen -e | grep -E '^(CARGO|RUST|CHARON_)' |
  grep -vE '^(CARGO_HOME|RUSTUP_HOME|CARGO_HTTP_.*|CARGO_NET_.*)$'); do
  unset "$v"
done

# Rust that builds differently for another target, reads another file, hides an item from
# Charon, or runs where Aeneas shows no call (an `impl Drop`). Charon cannot translate for
# wasm32 here: crypto-bigint has 32-bit words there.
words='cfg|cfg_attr|cfg_select|path|include|include_str|include_bytes|env|option_env|charon|aeneas|Drop'
bad=$(banned "$words" '^$' src/*.rs)
[ -z "$bad" ] || fail "src/ uses a word that is not allowed: $bad"
# In $core: test-only code, which neither Charon nor the contract build compiles, the no_std
# switch that holds for both, and the `path` fragment of the operator macros in field.rs.
allow="^$c/src/lib\.rs:1:#!\[cfg_attr\(not\(test\), no_std\)\]$"
allow+="|^$c/src/[a-z_/]+\.rs:[0-9]+:#\[cfg\(test\)\]$"
allow+="|^$c/src/field\.rs:[0-9]+: +\((@impl )?\\\$trait:ident, \\\$method:ident, \\\$f:path,"
allow+=" \\\$lhs:(ident|ty), \\\$rhs:(ident|ty) => \\\$out:ident\) => \{$"
bad=$(banned "$words" "$allow" "$core"/src/*.rs "$core"/src/field/*.rs)
[ -z "$bad" ] || fail "$core/src uses a word that is not allowed: $bad"
# Cargo.toml keys that replace a dependency, run a build script, move a source file or pass
# options to Charon. Allowed: the path of $core.
words='patch|replace|metadata|build|path|target|cfg'
bad=$(banned "$words" "^Cargo\.toml:[0-9]+:ultrahonk-core = \{ path = \"$c\" \}$" Cargo.toml
  banned "$words" '^$' "$core/Cargo.toml")
[ -z "$bad" ] || fail "a Cargo.toml uses a word that is not allowed: $bad"

# Our own Lean build output. A committed or earlier build could replace a compiled proof.
# Dependency builds in lean/.lake/packages stay.
rm -rf lean/.lake/build

# Step 2: dependencies. Cargo.lock as committed, one crate of ours plus $core, every other from
# crates.io.
meta=$(cargo metadata --locked --format-version 1)
[ "$(jq '.workspace_members | length' <<<"$meta")" = 1 ] || fail "formal/ must hold one crate"
bad=$(jq -r --arg core "$(cd "$core" && pwd)/Cargo.toml" '.workspace_members as $ours
  | .packages[] | select((.id as $id | $ours | index($id)) or .manifest_path == $core | not)
  | select(.source != "registry+https://github.com/rust-lang/crates.io-index") | .id' <<<"$meta")
[ -z "$bad" ] || fail "dependencies not from crates.io: $bad"
# A dependency of $core could behave differently on wasm32, where Charon does not see it.
bad=$(jq -r --arg core "$(cd "$core" && pwd)/Cargo.toml" '.packages[]
  | select(.manifest_path == $core) | .dependencies[] | select(.kind != "dev") | .name' <<<"$meta")
[ -z "$bad" ] || fail "$core may have dev-dependencies only, not: ${bad//$'\n'/ }"
# Each downloaded Lean package: the commit in lake-manifest.json, with no local edit. Lake
# downloads a missing one at that commit.
packages=$(jq -r '.packages[] | "\(.name) \(.rev)"' lean/lake-manifest.json)
while read -r name rev; do
  p=lean/.lake/packages/$name
  [ -e "$p" ] || continue
  [ "$(git -C "$p" rev-parse HEAD)" = "$rev" ] || fail "$p is not at commit $rev"
  [ -z "$(git -C "$p" status --porcelain)" ] || fail "$p has local edits"
done <<<"$packages"

cargo fmt --check
cargo clippy --locked --all-targets -- -D warnings

# Step 3: the committed generated files must be what the tools generate from the Rust now.
# Charon translates what this crate reaches.
"$CHARON" cargo --preset=aeneas --include 'crypto_bigint::_' --include 'ultrahonk_core::_' \
  --include 'core::num::_::wrapping_neg' --include 'core::num::_::unsigned_abs' \
  --include 'core::num::_::wrapping_abs' --include 'core::num::_::is_negative' \
  --dest-file target/f.llbc -- --locked
"$AENEAS" -backend lean -split-files -no-progress-bar target/f.llbc \
  -dest lean -subdir FieldProof/Extraction
# Source paths in the generated comments: relative to the repository root.
ROOT="$root/" perl -pi -e 's/\Q$ENV{ROOT}\E//g' lean/FieldProof/Extraction/*.lean
# Writes lean/Challenge.lean and lean/comparator.json from the claims in target/f.llbc.
bash gen_challenge.sh
# Every file, generated or not, must equal the index, which equals HEAD on a clean checkout and
# holds what a commit takes. A line "X " differs only between HEAD and the index; any other line
# is a new or changed file.
changed=$(git status --porcelain -- . "$core" | grep -v '^. ' || true)
[ -z "$changed" ] || fail "a file differs from the committed one: ${changed//$'\n'/ }"
# Each `fn check_*` in the text of a claim module must be a claim: Charon must not have
# skipped one.
while read -r f; do
  jq -e --arg t "${f}_holds" '.theorem_names | index($t)' lean/comparator.json >/dev/null ||
    fail "a claim module has fn $f, but it is not a claim"
done < <(grep -ohE 'fn[[:space:]]+check_[A-Za-z0-9_]+' src/*_checks.rs |
  awk '{ print $2 }')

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
sed -nE 's/^theorem .* @field_proof\.([a-z0-9_]+)\.([a-z0-9_]+) .*/  \1::\2/p' Challenge.lean
