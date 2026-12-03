#!/usr/bin/env bash
# Install the nargo and bb pinned in noir-toolchain (repo root), if missing.
#
# Each release archive is checked against its pinned SHA-256 before it is
# extracted; on a mismatch nothing is installed and the script exits non-zero.
# A nargo or bb already on PATH is left alone: build_all.sh then refuses to build
# unless its version is exactly the pinned one. Installs go to ~/.nargo/bin and
# ~/.bb/bin, which are also appended to $GITHUB_PATH when run in GitHub Actions.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
# shellcheck source=SCRIPTDIR/../../noir-toolchain
source "${REPO_ROOT}/noir-toolchain"

case "$(uname -s)_$(uname -m)" in
  Linux_x86_64)  PLATFORM=LINUX_X64;    NOIR_ASSET=x86_64-unknown-linux-gnu; BB_ASSET=amd64-linux ;;
  Darwin_arm64)  PLATFORM=DARWIN_ARM64; NOIR_ASSET=aarch64-apple-darwin;     BB_ASSET=arm64-darwin ;;
  Darwin_x86_64) PLATFORM=DARWIN_X64;   NOIR_ASSET=x86_64-apple-darwin;      BB_ASSET=amd64-darwin ;;
  *) echo "unsupported platform: $(uname -s) $(uname -m)" >&2; exit 1 ;;
esac

# install_tool <tool> <url> <sha256> <dest-dir>
install_tool() {
  local tool="$1" url="$2" sha="$3" dest="$4" tmp
  if command -v "${tool}" >/dev/null 2>&1; then
    echo "• ${tool} already on PATH ($(command -v "${tool}")); not replacing it"
    return
  fi
  echo "• installing ${tool} from ${url}"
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
}

noir_sha="NOIR_SHA256_${PLATFORM}"
bb_sha="BB_SHA256_${PLATFORM}"
: "${!noir_sha:?missing ${noir_sha} in noir-toolchain}" "${!bb_sha:?missing ${bb_sha} in noir-toolchain}"
install_tool nargo \
  "https://github.com/noir-lang/noir/releases/download/v${NOIR_VERSION}/noir-${NOIR_ASSET}.tar.gz" \
  "${!noir_sha}" "${HOME}/.nargo/bin"
install_tool bb \
  "https://github.com/AztecProtocol/aztec-packages/releases/download/v${BB_VERSION}/barretenberg-${BB_ASSET}.tar.gz" \
  "${!bb_sha}" "${HOME}/.bb/bin"
