#!/usr/bin/env bash
# Make sure the nargo and bb on PATH are exactly the versions pinned in
# noir-toolchain (repo root). Run it before using either tool.
#
# A missing tool is installed into ~/.nargo/bin or ~/.bb/bin (also appended to
# $GITHUB_PATH in GitHub Actions); its release archive is checked against the
# pinned SHA-256 first, and nothing is extracted on a mismatch. A tool already on
# PATH is kept only if its version matches exactly, so a nightly or prerelease of
# the same version is rejected too. Exits non-zero on any mismatch.
#
#   install_toolchain.sh               ensure nargo and bb
#   install_toolchain.sh --path <tool> ensure <tool> only; print its absolute path
#
# Progress goes to stderr, so `--path` leaves only the path on stdout.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
source "${REPO_ROOT}/noir-toolchain"

case "$(uname -s)_$(uname -m)" in
  Linux_x86_64)  PLATFORM=LINUX_X64;    NOIR_ASSET=x86_64-unknown-linux-gnu; BB_ASSET=amd64-linux ;;
  Darwin_arm64)  PLATFORM=DARWIN_ARM64; NOIR_ASSET=aarch64-apple-darwin;     BB_ASSET=arm64-darwin ;;
  Darwin_x86_64) PLATFORM=DARWIN_X64;   NOIR_ASSET=x86_64-apple-darwin;      BB_ASSET=amd64-darwin ;;
  *) echo "unsupported platform: $(uname -s) $(uname -m)" >&2; exit 1 ;;
esac

case "$*" in
  "")                         tools=(nargo bb); print_path=false ;;
  "--path nargo"|"--path bb") tools=("$2");     print_path=true ;;
  *) echo "usage: $0 [--path nargo|bb]" >&2; exit 1 ;;
esac

export PATH="${HOME}/.nargo/bin:${HOME}/.bb/bin:${PATH}"

# ensure_tool <tool> <version> <sed-expr printing its version> <url> <sha256> <dest-dir>
ensure_tool() {
  local tool="$1" version="$2" parse="$3" url="$4" sha="$5" dest="$6" tmp found
  if ! command -v "${tool}" >/dev/null 2>&1; then
    echo "• installing ${tool} ${version} from ${url}" >&2
    tmp="$(mktemp)"
    if ! curl -fsSL "${url}" -o "${tmp}"; then
      rm -f "${tmp}"; echo "download failed: ${url}" >&2; exit 1
    fi
    if ! echo "${sha}  ${tmp}" | shasum -a 256 -c - >/dev/null; then
      rm -f "${tmp}"; echo "sha256 mismatch for ${url} (expected ${sha})" >&2; exit 1
    fi
    mkdir -p "${dest}"
    if ! tar -xzf "${tmp}" -C "${dest}"; then
      rm -f "${tmp}"; echo "extracting ${url} failed" >&2; exit 1
    fi
    rm -f "${tmp}"
    if [[ -n "${GITHUB_PATH:-}" ]]; then echo "${dest}" >> "${GITHUB_PATH}"; fi
  fi
  found="$("${tool}" --version 2>/dev/null | sed -n "${parse}" || true)"
  if [[ "${found}" != "${version}" ]]; then
    echo "${tool} version mismatch at '$(command -v "${tool}")': found '${found}', require '${version}'" >&2
    exit 1
  fi
  echo "• ${tool} ${found} ($(command -v "${tool}"))" >&2
}

# ensure_nargo and ensure_bb install and check one pinned tool each.
ensure_nargo() {
  local sha="NOIR_SHA256_${PLATFORM}"
  : "${!sha:?missing ${sha} in noir-toolchain}"
  ensure_tool nargo "${NOIR_VERSION}" '1s/^nargo version = //p' \
    "https://github.com/noir-lang/noir/releases/download/v${NOIR_VERSION}/noir-${NOIR_ASSET}.tar.gz" \
    "${!sha}" "${HOME}/.nargo/bin"
}

ensure_bb() {
  local sha="BB_SHA256_${PLATFORM}"
  : "${!sha:?missing ${sha} in noir-toolchain}"
  ensure_tool bb "${BB_VERSION}" '1p' \
    "https://github.com/AztecProtocol/aztec-packages/releases/download/v${BB_VERSION}/barretenberg-${BB_ASSET}.tar.gz" \
    "${!sha}" "${HOME}/.bb/bin"
}

for tool in "${tools[@]}"; do
  "ensure_${tool}"
done
if [[ "${print_path}" == true ]]; then
  command -v "${tools[0]}"
fi
