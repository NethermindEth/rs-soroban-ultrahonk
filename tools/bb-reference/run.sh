#!/usr/bin/env bash
# Produce bb's step-by-step reference values for one proof.
#
#   run.sh <flavour> <circuit-name> <vk> <proof> <public_inputs> <out.json>
#
# <flavour> is a bb verifier target: `evm` (ZK) or `evm-no-zk`. BB and FORGE, when
# set, are the paths of the bb and forge pinned in toolchain; otherwise the script
# gets them from scripts/install_toolchain.sh.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "${here}/../.." && pwd)"
# shellcheck source-path=SCRIPTDIR/../..
# shellcheck source=toolchain
source "${repo}/toolchain"

if [[ "$#" -ne 6 ]]; then
  echo "usage: $0 <evm|evm-no-zk> <circuit-name> <vk> <proof> <public_inputs> <out.json>" >&2
  exit 1
fi
flavour="$1"; circuit="$2"; vk="$3"; proof="$4"; public_inputs="$5"; out="$6"

case "${flavour}" in
  evm)       harness="ReferenceZK.t.sol" ;;
  evm-no-zk) harness="Reference.t.sol" ;;
  *) echo "unknown flavour '${flavour}' (expected evm or evm-no-zk)" >&2; exit 1 ;;
esac

if [[ -z "${BB:-}" || -z "${FORGE:-}" ]]; then
  tool_env="$(bash "${repo}/scripts/install_toolchain.sh" env bb forge)"
  eval "${tool_env}"
fi
BB_BIN="${BB}"
FORGE_BIN="${FORGE}"

build="${here}/.build/${flavour}"
rm -rf "${build}/src" "${build}/test" "${build}/in" "${build}/out"
mkdir -p "${build}/src" "${build}/test" "${build}/in" "${build}/out"

# A generated verifier has its verification key compiled in, so it is
# generated again for every key. The harness around it does not change.
"${BB_BIN}" write_solidity_verifier -t "${flavour}" -k "${vk}" -o "${build}/src/HonkVerifier.sol" >/dev/null

cp "${here}/foundry.toml" "${build}/foundry.toml"
cp "${here}/harness/Common.sol" "${here}/harness/${harness}" "${build}/test/"
cp "${vk}" "${build}/in/vk"
cp "${proof}" "${build}/in/proof"
cp "${public_inputs}" "${build}/in/public_inputs"

REF_CIRCUIT="${circuit}" REF_BB_VERSION="${BB_VERSION}" \
  "${FORGE_BIN}" test --root "${build}" --match-test testDumpReference

mkdir -p "$(dirname "${out}")"
cp "${build}/out/reference.json" "${out}"
echo "wrote ${out}"
