#!/usr/bin/env bash
# Produce bb's step-by-step reference values for one proof.
#
#   run.sh <flavour> <circuit-name> <vk> <proof> <public_inputs> <out.json>
#
# <flavour> is a bb verifier target: `evm` (ZK) or `evm-no-zk`.
# BB and FORGE select the binaries; they default to `bb` and `forge` on PATH.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# BB_VERSION comes from noir-toolchain, the one place the bb version is pinned.
source "${here}/../../noir-toolchain"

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

BB_BIN="${BB:-bb}"
FORGE_BIN="${FORGE:-forge}"
# Compare the whole version string, so that a pre-release such as 6.1.0-rc.1
# is not taken for 6.1.0. The harness is written against the verifier that
# version generates, so any other bb is refused.
found="$("${BB_BIN}" --version 2>/dev/null | head -n1 | tr -d '[:space:]' || true)"
if [[ "${found}" != "${BB_VERSION}" ]]; then
  echo "bb version mismatch at '${BB_BIN}': found '${found}', require '${BB_VERSION}'" >&2
  exit 1
fi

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
