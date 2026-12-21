#!/usr/bin/env bash
# Installs the nargo, bb and forge versions pinned in toolchain (repo root).
#
#   install_toolchain.sh [tool...]      install each tool; default: nargo bb
#   install_toolchain.sh env <tool>...  install each tool, then print one
#                                       `export NAME=<path>` line per tool
#
# NAME is NARGO, BB or FORGE. A tool lives in
# ~/.cache/ultrahonk-toolchain/<tool>-<version>-<first 12 digits of its SHA-256>/bin.
# PATH is neither read nor changed. A missing tool is downloaded, checked against
# its pinned SHA-256 before extraction, and renamed into place atomically.
# Progress goes to stderr, so `env` prints only export lines on stdout:
#   eval "$(bash scripts/install_toolchain.sh env nargo bb)"
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source-path=SCRIPTDIR/..
# shellcheck source=toolchain
source "${REPO_ROOT}/toolchain"
CACHE="${HOME}/.cache/ultrahonk-toolchain"

die() { echo "install_toolchain.sh: $*" >&2; exit 1; }
usage() { echo "usage: $0 [nargo|bb|forge]... | $0 env nargo|bb|forge..." >&2; exit 2; }

case "$(uname -s)_$(uname -m)" in
  Linux_x86_64)
    PLATFORM=LINUX_X64 NOIR=x86_64-unknown-linux-gnu BB_OS=amd64-linux FOUNDRY=linux_amd64 ;;
  Darwin_arm64)
    PLATFORM=DARWIN_ARM64 NOIR=aarch64-apple-darwin BB_OS=arm64-darwin FOUNDRY=darwin_arm64 ;;
  Darwin_x86_64)
    PLATFORM=DARWIN_X64 NOIR=x86_64-apple-darwin BB_OS=amd64-darwin FOUNDRY=darwin_amd64 ;;
  *) die "unsupported platform: $(uname -s) $(uname -m)" ;;
esac

# Staging directory of the install in progress; removed on exit.
STAGE=""
trap '[[ -z "${STAGE}" ]] || rm -rf "${STAGE}"' EXIT

# ensure <nargo|bb|forge>
# Sets TOOL_BIN to the pinned tool, downloading it first if missing.
ensure() {
  local tool="$1" pin v parse url sha_var sha dir found
  local gh="https://github.com"
  case "${tool}" in
    nargo) pin=NOIR; v="${NOIR_VERSION}"; parse='1s/^nargo version = //p'
      url="${gh}/noir-lang/noir/releases/download/v${v}/noir-${NOIR}.tar.gz" ;;
    bb) pin=BB; v="${BB_VERSION}"; parse='1p'
      url="${gh}/AztecProtocol/aztec-packages/releases/download/v${v}"
      url+="/barretenberg-${BB_OS}.tar.gz" ;;
    forge) pin=FOUNDRY; v="${FOUNDRY_VERSION}"; parse='1s/^forge Version: //p'
      url="${gh}/foundry-rs/foundry/releases/download/v${v}/foundry_v${v}_${FOUNDRY}.tar.gz" ;;
  esac
  sha_var="${pin}_SHA256_${PLATFORM}"
  sha="${!sha_var:-}"
  [[ -n "${sha}" ]] || die "toolchain has no ${sha_var}"
  dir="${CACHE}/${tool}-${v}-${sha:0:12}"
  TOOL_BIN="${dir}/bin/${tool}"

  if [[ ! -x "${TOOL_BIN}" ]]; then
    echo "• installing ${tool} from ${url}" >&2
    mkdir -p "${CACHE}"
    STAGE="$(mktemp -d "${CACHE}/.install.XXXXXX")"
    curl -fsSL "${url}" -o "${STAGE}/archive" || die "download failed: ${url}"
    echo "${sha}  ${STAGE}/archive" | shasum -a 256 -c - >/dev/null \
      || die "sha256 mismatch for ${url} (expected ${sha})"
    mkdir "${STAGE}/bin"
    tar -xzf "${STAGE}/archive" -C "${STAGE}/bin" || die "extracting ${url} failed"
    [[ -f "${STAGE}/bin/${tool}" ]] || die "${url} does not contain ${tool}"
    rm "${STAGE}/archive"
    mv "${STAGE}" "${dir}"
  fi

  found="$("${TOOL_BIN}" --version 2>/dev/null | sed -n "${parse}")" || found=""
  [[ -n "${found}" ]] || die "${TOOL_BIN} does not run on this machine"
  [[ "${found}" == "${v}" ]] \
    || die "${TOOL_BIN} reports '${found}', not '${v}'; delete ${dir} and run again"
  echo "• ${tool} ${found} (${TOOL_BIN})" >&2
}

# Nargo pins git dependencies only by tag; fails if poseidon's tag has moved.
check_poseidon() {
  local url="https://github.com/noir-lang/poseidon" tag found
  tag="$(sed -n 's/^poseidon *=.*tag *= *"\([^"]*\)".*/\1/p' \
    "${REPO_ROOT}"/circuits/*/Nargo.toml | sort -u)"
  found="$(git ls-remote "${url}" "${tag}" | cut -f1)" || die "git ls-remote ${url} failed"
  [[ "${found}" == "${POSEIDON_COMMIT}" ]] \
    || die "poseidon tag '${tag}' is at '${found}', not '${POSEIDON_COMMIT}'"
}

mode=install
if [[ "${1:-}" == env ]]; then
  mode="env"; shift
  [[ "$#" -gt 0 ]] || usage
fi
[[ "$#" -gt 0 ]] || set -- nargo bb
for tool in "$@"; do
  [[ "${tool}" == nargo || "${tool}" == bb || "${tool}" == forge ]] || usage
done

# Printed only after every tool installed, so a failure leaves stdout empty.
exports=""
for tool in "$@"; do
  ensure "${tool}"
  if [[ "${tool}" == nargo ]]; then check_poseidon; fi
  name="$(tr '[:lower:]' '[:upper:]' <<<"${tool}")"
  exports+="$(printf 'export %s=%q\n' "${name}" "${TOOL_BIN}")"$'\n'
done
if [[ "${mode}" == env ]]; then printf '%s' "${exports}"; fi
