#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
REPO_ROOT="$(cd "${ROOT}/.." && pwd)"

# Pinned NOIR_VERSION and BB_VERSION (and download hashes) live in noir-toolchain.
# shellcheck source=SCRIPTDIR/../../noir-toolchain
source "${REPO_ROOT}/noir-toolchain"

export PATH="$HOME/.nargo/bin:$HOME/.bb/bin:$PATH"

# Resolve the binaries that will actually be used for every circuit, honouring the
# NARGO/BB overrides, and export them so build_circuit cannot select anything else.
# Asserting against `command -v` alone would be bypassable: a machine can carry the
# expected versions on PATH and still build with an overridden binary.
resolve_toolchain() {
  NARGO_BIN="${NARGO:-$(command -v nargo || true)}"
  BB_BIN="${BB:-$(command -v bb || true)}"
  if [[ -z "${NARGO_BIN}" || -z "${BB_BIN}" ]]; then
    echo "missing nargo or bb (set NARGO/BB or put them on PATH)" >&2; exit 1
  fi
  export NARGO_BIN BB_BIN
}

# Exact match on the full version string, so a nightly or prerelease of the same
# x.y.z is rejected too.
assert_versions() {
  local nv bv
  nv="$("${NARGO_BIN}" --version 2>/dev/null | sed -n '1s/^nargo version = //p' || true)"
  bv="$("${BB_BIN}" --version 2>/dev/null | sed -n 1p || true)"
  if [[ "${nv}" != "${NOIR_VERSION}" ]]; then
    echo "nargo version mismatch at '${NARGO_BIN}': found '${nv}', require '${NOIR_VERSION}'" >&2; exit 1
  fi
  if [[ "${bv}" != "${BB_VERSION}" ]]; then
    echo "bb version mismatch at '${BB_BIN}': found '${bv}', require '${BB_VERSION}'" >&2; exit 1
  fi
  echo "• toolchain verified: nargo ${nv} (${NARGO_BIN}), bb ${bv} (${BB_BIN})"
}

run_tornado_public_inputs_generation() {
  local manifest_path="${REPO_ROOT}/contracts/tornado_classic/contracts/Cargo.toml"
  if [[ ! -f "${manifest_path}" ]]; then
    echo "skip tornado public input generation (missing ${manifest_path})"
    return
  fi

  echo "[tornado] generating Prover.toml inputs (seed=${TORNADO_SEED:-1})"
  (
    cd "${REPO_ROOT}"
    TORNADO_GENERATE=1 TORNADO_SEED="${TORNADO_SEED:-1}" \
      cargo run \
      --example populate_publics \
      --manifest-path contracts/tornado_classic/contracts/Cargo.toml \
      --features std
  )
}

build_circuit() {
  local name="$1"
  local dir="${ROOT}/${name}"
  local nargo_bin bb_bin project_name json gz

  [[ -f "${dir}/Nargo.toml" ]] || {
    echo "skip ${name} (no Nargo.toml)"
    return
  }

  echo "=== Building ${name} ==="
  pushd "${dir}" >/dev/null

  if [[ "${name}" == "tornado" && "${GENERATE_PROVER:-1}" != "0" ]]; then
    run_tornado_public_inputs_generation
  fi

  # Use the binaries resolved and version-asserted by resolve_toolchain /
  # assert_versions. Do not re-resolve here: that is what allowed an overridden
  # binary to pass the assertion and then build the artifacts.
  nargo_bin="${NARGO_BIN}"
  bb_bin="${BB_BIN}"

  if [[ ! -f Prover.toml ]]; then
    "${nargo_bin}" check --overwrite
  fi

  "${nargo_bin}" compile
  "${nargo_bin}" execute

  project_name=$(grep -E '^name\s*=\s*"' Nargo.toml | head -n1 | sed -E 's/.*"([^"]+)".*/\1/')
  json="target/${project_name}.json"
  gz="target/${project_name}.gz"

  if [[ ! -f "${json}" || ! -f "${gz}" ]]; then
    echo "missing ACIR (${json}) or witness (${gz})"
    popd >/dev/null
    exit 1
  fi

  "${bb_bin}" prove \
    --scheme ultra_honk \
    --oracle_hash keccak \
    --bytecode_path "${json}" \
    --witness_path "${gz}" \
    --output_path target \
    --output_format bytes_and_fields

  "${bb_bin}" write_vk \
    --scheme ultra_honk \
    --oracle_hash keccak \
    --bytecode_path "${json}" \
    --output_path target \
    --output_format bytes_and_fields

  if [[ "${name}" == "tornado" && "${GENERATE_PROVER:-1}" != "0" ]]; then
    echo "=== Generating E2E artifacts for tornado ==="
    (
      cd "${REPO_ROOT}"
      TORNADO_EMPTY_TREE=1 cargo run \
        --example populate_publics \
        --manifest-path contracts/tornado_classic/contracts/Cargo.toml \
        --features std
    )
    "${nargo_bin}" execute
    "${bb_bin}" prove \
      --scheme ultra_honk \
      --oracle_hash keccak \
      --bytecode_path "${json}" \
      --witness_path "${gz}" \
      --output_path target/e2e \
      --output_format bytes_and_fields
  fi

  if [[ -d target/vk_fields.json && -f target/vk_fields.json/vk_fields.json ]]; then
    mv target/vk_fields.json/vk_fields.json target/vk_fields.json.tmp
    rmdir target/vk_fields.json
    mv target/vk_fields.json.tmp target/vk_fields.json
  fi

  if [[ -d target/vk && -f target/vk/vk ]]; then
    mv target/vk/vk target/vk.tmp
    rmdir target/vk
    mv target/vk.tmp target/vk
  fi

  popd >/dev/null
}

# Install the pinned nargo/bb only if they are missing (existing ones are
# version-checked below, not replaced).
"${SCRIPT_DIR}/install_toolchain.sh"
resolve_toolchain
assert_versions

if [[ "$#" -gt 0 ]]; then
  TARGETS=("$@")
else
  TARGETS=()
  while IFS= read -r line; do
    TARGETS+=("$line")
  done < <(
    find "$ROOT" -mindepth 1 -maxdepth 1 -type d \
        ! -name scripts \
        -exec sh -c '[ -f "$1/Nargo.toml" ] && basename "$1"' _ {} \;
    )
fi

for name in "${TARGETS[@]}"; do
  build_circuit "$name"
done