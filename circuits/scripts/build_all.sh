#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
REPO_ROOT="$(cd "${ROOT}/.." && pwd)"

# nargo and bb are used from PATH; install_toolchain.sh (run below, before any
# build) installs them if missing and fails unless both are exactly the versions
# pinned in noir-toolchain.
export PATH="$HOME/.nargo/bin:$HOME/.bb/bin:$PATH"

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

# Proves simple_circuit with the Poseidon2 transcript the in-circuit verifier uses,
# and writes its VK, proof and public inputs as fields into recursive/Prover.toml.
run_recursive_inner_proof() {
  local out="target/poseidon2"
  echo "[recursive] proving simple_circuit as the inner proof"
  (
    cd "${ROOT}/simple_circuit"
    nargo compile
    nargo execute
    bb prove \
      --scheme ultra_honk \
      --oracle_hash poseidon2 \
      --bytecode_path target/simple_circuit.json \
      --witness_path target/simple_circuit.gz \
      --output_path "${out}" \
      --output_format fields
    bb write_vk \
      --scheme ultra_honk \
      --oracle_hash poseidon2 \
      --bytecode_path target/simple_circuit.json \
      --output_path "${out}" \
      --output_format fields
    # A JSON array of strings is also a valid TOML array.
    {
      echo "verification_key = $(cat "${out}/vk_fields.json")"
      echo "proof = $(cat "${out}/proof_fields.json")"
      echo "public_inputs = $(cat "${out}/public_inputs_fields.json")"
    } > "${ROOT}/recursive/Prover.toml"
  )
}

build_circuit() {
  local name="$1"
  local dir="${ROOT}/${name}"
  local project_name json gz

  [[ -f "${dir}/Nargo.toml" ]] || {
    echo "skip ${name} (no Nargo.toml)"
    return
  }

  echo "=== Building ${name} ==="
  pushd "${dir}" >/dev/null

  if [[ "${name}" == "tornado" && "${GENERATE_PROVER:-1}" != "0" ]]; then
    run_tornado_public_inputs_generation
  fi

  if [[ "${name}" == "recursive" ]]; then
    run_recursive_inner_proof
  fi

  if [[ ! -f Prover.toml ]]; then
    nargo check --overwrite
  fi

  nargo compile
  nargo execute

  project_name=$(grep -E '^name\s*=\s*"' Nargo.toml | head -n1 | sed -E 's/.*"([^"]+)".*/\1/')
  json="target/${project_name}.json"
  gz="target/${project_name}.gz"

  if [[ ! -f "${json}" || ! -f "${gz}" ]]; then
    echo "missing ACIR (${json}) or witness (${gz})"
    popd >/dev/null
    exit 1
  fi

  bb prove \
    --scheme ultra_honk \
    --oracle_hash keccak \
    --bytecode_path "${json}" \
    --witness_path "${gz}" \
    --output_path target \
    --output_format bytes_and_fields

  bb write_vk \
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
    nargo execute
    bb prove \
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

  # The committed copy that tests read; CI fails if a fresh build changes it.
  rm -rf fixtures
  mkdir fixtures
  cp target/vk target/public_inputs fixtures/
  cp target/proof fixtures/non_zk.proof
  if [[ "${name}" == "tornado" && "${GENERATE_PROVER:-1}" != "0" ]]; then
    mkdir fixtures/e2e
    cp target/e2e/public_inputs target/e2e/commitment fixtures/e2e/
    cp target/e2e/proof fixtures/e2e/non_zk.proof
  fi

  popd >/dev/null
}

"${SCRIPT_DIR}/install_toolchain.sh"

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