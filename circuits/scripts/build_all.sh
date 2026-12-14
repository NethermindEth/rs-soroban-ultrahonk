#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
REPO_ROOT="$(cd "${ROOT}/.." && pwd)"

# nargo and bb are used from PATH; install_toolchain.sh (run below, before any
# build) installs them if missing and fails unless both are exactly the versions
# pinned in noir-toolchain.
export PATH="$HOME/.nargo/bin:$HOME/.bb/bin:$PATH"

# Writes the reference values of one proof. It needs Foundry's `forge`;
# GENERATE_REFERENCE=0 skips it and leaves the committed files as they are.
REFERENCE_TOOL="${REPO_ROOT}/tools/bb-reference/run.sh"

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

# Writes recursive/Prover.toml from a simple_circuit proof with the Poseidon2 transcript
# (bb -t noir-recursive-no-zk): bb's in-circuit verifier cannot take a Keccak proof.
write_recursive_inputs() {
  local out="target/noir-recursive-no-zk"
  echo "[recursive] proving simple_circuit with the Poseidon2 transcript"
  (
    cd "${ROOT}/simple_circuit"
    nargo compile
    nargo execute
    rm -rf "${out}"
    bb prove -t noir-recursive-no-zk -b target/simple_circuit.json -w target/simple_circuit.gz \
      --write_vk --output_format json -o "${out}"
    # A JSON array of strings is also a valid TOML array.
    {
      echo "verification_key = $(jq -c .vk "${out}/vk.json")"
      echo "proof = $(jq -c .proof "${out}/proof.json")"
      echo "public_inputs = $(jq -c .public_inputs "${out}/public_inputs.json")"
      echo "key_hash = $(jq .hash "${out}/vk.json")"
    } > "${ROOT}/recursive/Prover.toml"
  )
}

# prove_and_verify <bb-target> <acir.json> <witness.gz> <out-dir> <vk>
prove_and_verify() {
  local target="$1" json="$2" gz="$3" out="$4" vk="$5"
  bb prove -t "${target}" -b "${json}" -w "${gz}" -k "${vk}" -o "${out}"
  if ! bb verify -t "${target}" -k "${vk}" -p "${out}/proof" -i "${out}/public_inputs"; then
    echo "bb verify rejected ${PWD}/${out}/proof (-t ${target})" >&2; exit 1
  fi
}

# keep_verified_proof <bb-target> <fresh> <kept>: copies <fresh> to <kept> unless <kept>
# passes bb verify against fixtures/vk and fixtures/public_inputs.
keep_verified_proof() {
  local target="$1" fresh="$2" kept="$3"
  if [[ ! -f "${kept}" ]] || ! bb verify -t "${target}" -k fixtures/vk \
      -p "${kept}" -i fixtures/public_inputs >/dev/null 2>&1; then
    cp "${fresh}" "${kept}"
  fi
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
    write_recursive_inputs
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

  # Both proof flavours, each with the Keccak transcript:
  #   target/non_zk/  bb -t evm-no-zk
  #   target/zk/      bb -t evm
  # each holding vk, vk_hash, proof and public_inputs. Every proof is checked with
  # bb verify straight away, so a build never leaves behind one bb rejects.
  rm -rf target/non_zk target/zk target/e2e
  bb write_vk -t evm-no-zk -b "${json}" -o target/non_zk
  bb write_vk -t evm -b "${json}" -o target/zk
  if ! cmp -s target/zk/vk target/non_zk/vk; then
    echo "${name}: the zk and non_zk vk differ" >&2; exit 1
  fi
  prove_and_verify evm-no-zk "${json}" "${gz}" target/non_zk target/non_zk/vk
  prove_and_verify evm "${json}" "${gz}" target/zk target/zk/vk

  # The committed copy that tests read; CI fails if a fresh build changes it.
  # ZK proofs are randomized, so zk.proof is only replaced when it is missing or
  # no longer verifies against the fresh vk. bb randomizes a proof of an in-circuit
  # verifier even without ZK, so recursive's non_zk.proof is kept the same way.
  mkdir -p fixtures
  cp target/non_zk/vk target/non_zk/public_inputs fixtures/
  if [[ "${name}" == "recursive" ]]; then
    keep_verified_proof evm-no-zk target/non_zk/proof fixtures/non_zk.proof
  else
    cp target/non_zk/proof fixtures/non_zk.proof
  fi
  keep_verified_proof evm target/zk/proof fixtures/zk.proof

  # The values bb's own verifier computes for each committed proof, which the
  # stage tests compare against. They are made from the fixtures, not from
  # target/, so the ZK values belong to the zk.proof that was kept.
  if [[ "${GENERATE_REFERENCE:-1}" != "0" ]]; then
    "${REFERENCE_TOOL}" evm-no-zk "${name}" fixtures/vk fixtures/non_zk.proof \
      fixtures/public_inputs fixtures/non_zk.reference.json
    "${REFERENCE_TOOL}" evm "${name}" fixtures/vk fixtures/zk.proof \
      fixtures/public_inputs fixtures/zk.reference.json
  fi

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
    # A second witness for the same circuit, so it proves against the same vk.
    prove_and_verify evm-no-zk "${json}" "${gz}" target/e2e/non_zk target/non_zk/vk
    prove_and_verify evm "${json}" "${gz}" target/e2e/zk target/zk/vk
    mkdir -p fixtures/e2e
    cp target/e2e/commitment target/e2e/non_zk/public_inputs fixtures/e2e/
    cp target/e2e/non_zk/proof fixtures/e2e/non_zk.proof
  fi

  popd >/dev/null
}

"${SCRIPT_DIR}/install_toolchain.sh"

if ! command -v jq >/dev/null 2>&1; then
  echo "jq not found: write_recursive_inputs reads bb's JSON output with it." >&2
  exit 1
fi
if [[ "${GENERATE_REFERENCE:-1}" != "0" ]] && ! command -v "${FORGE:-forge}" >/dev/null 2>&1; then
  echo "forge not found: the reference values are made with Foundry (https://getfoundry.sh)." >&2
  echo "Set GENERATE_REFERENCE=0 to build the circuits without them." >&2
  exit 1
fi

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