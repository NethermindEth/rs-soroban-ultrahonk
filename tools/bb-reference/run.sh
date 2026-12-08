#!/usr/bin/env bash
# Produce bb's step-by-step reference values for one proof.
#
#   run.sh <flavour> <circuit-name> <vk> <proof> <public_inputs> <out.json>
#
# <flavour> is a bb verifier target: `evm` (ZK) or `evm-no-zk`.
# bb is the version pinned in noir-toolchain, installed if missing.
# FORGE selects the forge binary; it defaults to `forge` on PATH.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "${here}/../.." && pwd)"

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

bb="$("${repo}/circuits/scripts/install_toolchain.sh" --path bb)"
bb_version="$("${bb}" --version | head -n1)"
FORGE_BIN="${FORGE:-forge}"

build="${here}/.build/${flavour}"
rm -rf "${build}/src" "${build}/test" "${build}/in" "${build}/out"
mkdir -p "${build}/src" "${build}/test" "${build}/in" "${build}/out"

# A generated verifier has its verification key compiled in, so it is
# generated again for every key. The harness around it does not change.
"${bb}" write_solidity_verifier -t "${flavour}" -k "${vk}" -o "${build}/src/HonkVerifier.sol" >/dev/null

cp "${here}/foundry.toml" "${build}/foundry.toml"
cp "${here}/harness/Common.sol" "${here}/harness/${harness}" "${build}/test/"
cp "${vk}" "${build}/in/vk"
cp "${proof}" "${build}/in/proof"
cp "${public_inputs}" "${build}/in/public_inputs"

REF_CIRCUIT="${circuit}" REF_BB_VERSION="${bb_version}" \
  "${FORGE_BIN}" test --root "${build}" --match-test testDumpReference

mkdir -p "$(dirname "${out}")"
cp "${build}/out/reference.json" "${out}"
echo "wrote ${out}"
