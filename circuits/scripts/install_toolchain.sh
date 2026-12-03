#!/usr/bin/env bash
# Make sure the nargo and bb on PATH are exactly the versions pinned in
# noir-toolchain (repo root). Run it before using either tool.
#
# A missing tool is installed into ~/.nargo/bin or ~/.bb/bin (also appended to
# $GITHUB_PATH in GitHub Actions); its release archive is checked against the
# pinned SHA-256 first, and nothing is extracted on a mismatch. A tool already on
# PATH is kept only if its version matches exactly, so a nightly or prerelease of
# the same version is rejected too. Exits non-zero on any mismatch.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
source "${REPO_ROOT}/noir-toolchain"

case "$(uname -s)_$(uname -m)" in
  Linux_x86_64)  PLATFORM=LINUX_X64;    NOIR_ASSET=x86_64-unknown-linux-gnu; BB_ASSET=amd64-linux ;;
  Darwin_arm64)  PLATFORM=DARWIN_ARM64; NOIR_ASSET=aarch64-apple-darwin;     BB_ASSET=arm64-darwin ;;
  Darwin_x86_64) PLATFORM=DARWIN_X64;   NOIR_ASSET=x86_64-apple-darwin;      BB_ASSET=amd64-darwin ;;
  *) echo "unsupported platform: $(uname -s) $(uname -m)" >&2; exit 1 ;;
esac

export PATH="${HOME}/.nargo/bin:${HOME}/.bb/bin:${PATH}"

# ensure_tool <tool> <version> <sed-expr printing its version> <url> <sha256> <dest-dir>
ensure_tool() {
  local tool="$1" version="$2" parse="$3" url="$4" sha="$5" dest="$6" tmp found
  if ! command -v "${tool}" >/dev/null 2>&1; then
    echo "• installing ${tool} ${version} from ${url}"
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
  echo "• ${tool} ${found} ($(command -v "${tool}"))"
}

noir_sha="NOIR_SHA256_${PLATFORM}"
bb_sha="BB_SHA256_${PLATFORM}"
: "${!noir_sha:?missing ${noir_sha} in noir-toolchain}" "${!bb_sha:?missing ${bb_sha} in noir-toolchain}"
ensure_tool nargo "${NOIR_VERSION}" '1s/^nargo version = //p' \
  "https://github.com/noir-lang/noir/releases/download/v${NOIR_VERSION}/noir-${NOIR_ASSET}.tar.gz" \
  "${!noir_sha}" "${HOME}/.nargo/bin"
ensure_tool bb "${BB_VERSION}" '1p' \
  "https://github.com/AztecProtocol/aztec-packages/releases/download/v${BB_VERSION}/barretenberg-${BB_ASSET}.tar.gz" \
  "${!bb_sha}" "${HOME}/.bb/bin"
