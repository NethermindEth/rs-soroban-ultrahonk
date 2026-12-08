#!/usr/bin/env bash
# Make sure the nargo, bb and forge this repository uses are exactly the versions
# pinned in toolchain (repo root). Run it before using any of them.
#
#   install_toolchain.sh [tool...]     ensure each listed tool; default: nargo bb
#   install_toolchain.sh which <tool>  ensure one tool; print its absolute path
#
# A tool is nargo, bb or forge.
#
# Each tool lives in ~/.cache/ultrahonk-toolchain/<name>-<version>/bin, where
# <name> is nargo, bb or foundry. PATH, ~/.nargo and ~/.bb are neither read nor
# changed. A missing tool is installed there: its release archive is checked
# against the pinned SHA-256 first, and nothing is extracted on a mismatch. The
# installed binary must then report exactly the pinned version. Exits non-zero
# on any failure. To put a tool on your own PATH, use `which`.
#
# Progress goes to stderr, so `which` leaves only the path on stdout.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
source "${REPO_ROOT}/toolchain"

case "$(uname -s)_$(uname -m)" in
  Linux_x86_64)
    PLATFORM=LINUX_X64; NOIR_ASSET=x86_64-unknown-linux-gnu
    BB_ASSET=amd64-linux; FOUNDRY_ASSET=linux_amd64 ;;
  Darwin_arm64)
    PLATFORM=DARWIN_ARM64; NOIR_ASSET=aarch64-apple-darwin
    BB_ASSET=arm64-darwin; FOUNDRY_ASSET=darwin_arm64 ;;
  Darwin_x86_64)
    PLATFORM=DARWIN_X64; NOIR_ASSET=x86_64-apple-darwin
    BB_ASSET=amd64-darwin; FOUNDRY_ASSET=darwin_amd64 ;;
  *) echo "unsupported platform: $(uname -s) $(uname -m)" >&2; exit 1 ;;
esac

usage() {
  echo "usage: $0 [nargo|bb|forge...] | which nargo|bb|forge" >&2
  exit 1
}

is_tool() { [[ "$1" == nargo || "$1" == bb || "$1" == forge ]]; }

print_path=false
if [[ "${1:-}" == which ]]; then
  if [[ "$#" -ne 2 ]] || ! is_tool "$2"; then usage; fi
  tools=("$2"); print_path=true
elif [[ "$#" -eq 0 ]]; then
  tools=(nargo bb)
else
  for t in "$@"; do is_tool "${t}" || usage; done
  tools=("$@")
fi

CACHE="${HOME}/.cache/ultrahonk-toolchain"

# ensure_tool <tool> <version> <sed-expr printing its version> <url> <sha256> <dir>
# Sets TOOL_BIN to <dir>/bin/<tool>, installing it there first if missing.
ensure_tool() {
  local tool="$1" version="$2" parse="$3" url="$4" sha="$5" dir="$6"
  local dest="${dir}/bin" tmp stage f found
  TOOL_BIN="${dest}/${tool}"
  if [[ ! -x "${TOOL_BIN}" ]]; then
    echo "• installing ${tool} ${version} from ${url}" >&2
    tmp="$(mktemp)"
    if ! curl -fsSL "${url}" -o "${tmp}"; then
      rm -f "${tmp}"; echo "download failed: ${url}" >&2; exit 1
    fi
    if ! echo "${sha}  ${tmp}" | shasum -a 256 -c - >/dev/null; then
      rm -f "${tmp}"; echo "sha256 mismatch for ${url} (expected ${sha})" >&2; exit 1
    fi
    # Staged on the same filesystem, so each mv is an atomic rename and an
    # interrupted install never leaves a partial binary at ${TOOL_BIN}.
    mkdir -p "${dest}"
    stage="$(mktemp -d "${dest}/.install.XXXXXX")"
    if ! tar -xzf "${tmp}" -C "${stage}"; then
      rm -rf "${tmp}" "${stage}"; echo "extracting ${url} failed" >&2; exit 1
    fi
    rm -f "${tmp}"
    if [[ ! -f "${stage}/${tool}" ]]; then
      rm -rf "${stage}"; echo "${url} did not provide ${tool}" >&2; exit 1
    fi
    for f in "${stage}"/*; do
      [[ "${f}" == "${stage}/${tool}" ]] || mv -f "${f}" "${dest}/"
    done
    mv -f "${stage}/${tool}" "${TOOL_BIN}"
    rm -rf "${stage}"
  fi
  found="$("${TOOL_BIN}" --version | sed -n "${parse}" || true)"
  if [[ -z "${found}" ]]; then
    echo "${tool} at '${TOOL_BIN}' does not run on this machine." >&2
    exit 1
  fi
  if [[ "${found}" != "${version}" ]]; then
    echo "${tool} at '${TOOL_BIN}' reports '${found}', not '${version}'." >&2
    echo "Delete ${dir} and run this script again." >&2
    exit 1
  fi
  echo "• ${tool} ${found} (${TOOL_BIN})" >&2
}

ensure_nargo() {
  local sha="NOIR_SHA256_${PLATFORM}" v="${NOIR_VERSION}"
  local url="https://github.com/noir-lang/noir/releases/download/v${v}"
  : "${!sha:?missing ${sha} in toolchain}"
  ensure_tool nargo "${v}" '1s/^nargo version = //p' \
    "${url}/noir-${NOIR_ASSET}.tar.gz" "${!sha}" "${CACHE}/nargo-${v}"
}

ensure_bb() {
  local sha="BB_SHA256_${PLATFORM}" v="${BB_VERSION}"
  local url="https://github.com/AztecProtocol/aztec-packages/releases/download/v${v}"
  : "${!sha:?missing ${sha} in toolchain}"
  ensure_tool bb "${v}" '1p' \
    "${url}/barretenberg-${BB_ASSET}.tar.gz" "${!sha}" "${CACHE}/bb-${v}"
}

ensure_forge() {
  local sha="FOUNDRY_SHA256_${PLATFORM}" v="${FOUNDRY_VERSION}"
  local url="https://github.com/foundry-rs/foundry/releases/download/v${v}"
  : "${!sha:?missing ${sha} in toolchain}"
  ensure_tool forge "${v}" '1s/^forge Version: //p' \
    "${url}/foundry_v${v}_${FOUNDRY_ASSET}.tar.gz" "${!sha}" "${CACHE}/foundry-${v}"
}

for tool in "${tools[@]}"; do
  "ensure_${tool}"
done
if [[ "${print_path}" == true ]]; then
  echo "${TOOL_BIN}"
fi
