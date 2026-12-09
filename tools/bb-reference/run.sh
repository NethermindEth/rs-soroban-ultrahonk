#!/usr/bin/env bash
# Writes bb's step-by-step reference values for a circuit's two proofs.
#
#   run.sh <circuit-name> <fixtures-dir>
#
# Reads vk, public_inputs, non_zk.proof and zk.proof from <fixtures-dir> and
# writes non_zk.reference.json and zk.reference.json next to them. BB and FORGE,
# when set, are the paths of the bb and forge pinned in toolchain; otherwise the
# script gets them from scripts/install_toolchain.sh.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
# shellcheck source-path=SCRIPTDIR/../..
# shellcheck source=toolchain
source "${REPO_ROOT}/toolchain"

if [[ "$#" -ne 2 ]]; then
  echo "usage: $0 <circuit-name> <fixtures-dir>" >&2
  exit 2
fi
circuit="$1"
fixtures="$2"

if [[ -z "${BB:-}" || -z "${FORGE:-}" ]]; then
  # Assigned first: `eval "$(cmd)"` would hide a failure of cmd from `set -e`.
  TOOL_ENV="$(bash "${REPO_ROOT}/scripts/install_toolchain.sh" env bb forge)"
  eval "${TOOL_ENV}"
fi

# dump <flavour> <bb-target> <harness>
# Writes <fixtures>/<flavour>.reference.json for <fixtures>/<flavour>.proof.
dump() {
  local flavour="$1" target="$2" harness="$3"
  local build="${SCRIPT_DIR}/.build/${flavour}"
  rm -rf "${build}/src" "${build}/test" "${build}/in" "${build}/out"
  mkdir -p "${build}/src" "${build}/test" "${build}/in" "${build}/out"
  # The verifier has the vk compiled in, so it is generated again on every run.
  "${BB}" write_solidity_verifier -t "${target}" -k "${fixtures}/vk" \
    -o "${build}/src/HonkVerifier.sol" >/dev/null
  cp "${SCRIPT_DIR}/foundry.toml" "${build}/"
  cp "${SCRIPT_DIR}/harness/Common.sol" "${SCRIPT_DIR}/harness/${harness}" "${build}/test/"
  cp "${fixtures}/vk" "${fixtures}/public_inputs" "${build}/in/"
  cp "${fixtures}/${flavour}.proof" "${build}/in/proof"
  REF_CIRCUIT="${circuit}" REF_BB_VERSION="${BB_VERSION}" \
    "${FORGE}" test --root "${build}" --match-test testDumpReference
  cp "${build}/out/reference.json" "${fixtures}/${flavour}.reference.json"
  echo "wrote ${fixtures}/${flavour}.reference.json"
}

dump non_zk evm-no-zk Reference.t.sol
dump zk evm ReferenceZK.t.sol
