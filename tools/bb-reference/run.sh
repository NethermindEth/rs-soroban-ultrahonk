#!/usr/bin/env bash
# Writes bb's reference values for a circuit's two proofs.
#
#   run.sh <circuit-name> <fixtures-dir>
#
# Reads vk, public_inputs, non_zk.proof and zk.proof from <fixtures-dir> and
# writes non_zk.reference.json and zk.reference.json next to them.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "${here}/../.." && pwd)"
# shellcheck source-path=SCRIPTDIR/../..
# shellcheck source=noir-toolchain
source "${repo}/noir-toolchain"

if [[ "$#" -ne 2 ]]; then
  echo "usage: $0 <circuit-name> <fixtures-dir>" >&2
  exit 1
fi
circuit="$1"; dir="$2"

bb="$("${repo}/circuits/scripts/install_toolchain.sh" --path bb)"
forge="$("${repo}/circuits/scripts/install_toolchain.sh" --path forge)"

# dump <flavour> <bb-target> <harness>
dump() {
  local flavour="$1" target="$2" harness="$3" build="${here}/.build/$1"
  rm -rf "${build}/src" "${build}/test" "${build}/in" "${build}/out"
  mkdir -p "${build}/src" "${build}/test" "${build}/in" "${build}/out"
  # The verifier has the vk compiled in, so it is generated again on every run.
  "${bb}" write_solidity_verifier -t "${target}" -k "${dir}/vk" \
    -o "${build}/src/HonkVerifier.sol" >/dev/null
  cp "${here}/foundry.toml" "${build}/"
  cp "${here}/harness/Common.sol" "${here}/harness/${harness}" "${build}/test/"
  cp "${dir}/vk" "${dir}/public_inputs" "${build}/in/"
  cp "${dir}/${flavour}.proof" "${build}/in/proof"
  REF_CIRCUIT="${circuit}" REF_BB_VERSION="${BB_VERSION}" \
    "${forge}" test --root "${build}" --match-test testDumpReference
  cp "${build}/out/reference.json" "${dir}/${flavour}.reference.json"
  echo "wrote ${dir}/${flavour}.reference.json"
}

dump non_zk evm-no-zk Reference.t.sol
dump zk evm ReferenceZK.t.sol
