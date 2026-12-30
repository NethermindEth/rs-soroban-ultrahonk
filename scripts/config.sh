#!/usr/bin/env bash
set -e

# Load local overrides if they exist
ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [ -f "$ROOT_DIR/.env" ]; then
  # Use set -a to export all variables from .env
  set -a
  # shellcheck disable=SC1091 # .env is local and untracked
  source "$ROOT_DIR/.env"
  set +a
fi

# Network Configuration
# STELLAR_NETWORK_NAME selects the network profile. Recognized values:
#   local   (default) - Standalone Network in a local Docker container
#   testnet           - Stellar public testnet
#   mainnet           - Stellar public network
# RPC URL and passphrase are auto-filled for known networks but can be
# overridden by exporting STELLAR_RPC_URL / STELLAR_NETWORK_PASSPHRASE.
export STELLAR_NETWORK_NAME="${STELLAR_NETWORK_NAME:-local}"

case "$STELLAR_NETWORK_NAME" in
  testnet)
    export STELLAR_RPC_URL="${STELLAR_RPC_URL:-https://soroban-testnet.stellar.org}"
    export STELLAR_NETWORK_PASSPHRASE="${STELLAR_NETWORK_PASSPHRASE:-Test SDF Network ; September 2015}"
    ;;
  mainnet)
    export STELLAR_RPC_URL="${STELLAR_RPC_URL:-https://mainnet.sorobanrpc.com}"
    export STELLAR_NETWORK_PASSPHRASE="${STELLAR_NETWORK_PASSPHRASE:-Public Global Stellar Network ; September 2015}"
    ;;
  *)
    export STELLAR_RPC_URL="${STELLAR_RPC_URL:-http://localhost:8000/soroban/rpc}"
    export STELLAR_NETWORK_PASSPHRASE="${STELLAR_NETWORK_PASSPHRASE:-Standalone Network ; February 2017}"
    ;;
esac

# Deployment & Health Configuration
if [[ "${GITHUB_ACTIONS:-false}" == "true" ]]; then
  # CI environment: 5-minute window for robustness
  export STELLAR_DEPLOY_RETRIES="${STELLAR_DEPLOY_RETRIES:-90}"
  export STELLAR_DEPLOY_RETRY_INTERVAL="${STELLAR_DEPLOY_RETRY_INTERVAL:-10}"
  export STELLAR_HEALTH_RETRIES="${STELLAR_HEALTH_RETRIES:-150}"
  export STELLAR_HEALTH_RETRY_INTERVAL="${STELLAR_HEALTH_RETRY_INTERVAL:-2}"
else
  # Local environment: 2-minute window for friendbot to initialize
  export STELLAR_DEPLOY_RETRIES="${STELLAR_DEPLOY_RETRIES:-24}"
  export STELLAR_DEPLOY_RETRY_INTERVAL="${STELLAR_DEPLOY_RETRY_INTERVAL:-10}"
  export STELLAR_HEALTH_RETRIES="${STELLAR_HEALTH_RETRIES:-120}"
  export STELLAR_HEALTH_RETRY_INTERVAL="${STELLAR_HEALTH_RETRY_INTERVAL:-1}"
fi

# Account Configuration
export STELLAR_SOURCE_ACCOUNT="${STELLAR_SOURCE_ACCOUNT:-alice}"

# Container Configuration
export STELLAR_CONTAINER_NAME="${STELLAR_CONTAINER_NAME:-stellar-local}"
# stellar/quickstart tag. A fixed build, because the floating `future` tag can change and break E2E.
export STELLAR_IMAGE_TAG="${STELLAR_IMAGE_TAG:-v697-b1725.1-future}"

# Paths
ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export CONTRACT_WASM="$ROOT_DIR/target/wasm32v1-none/release/rs_soroban_ultrahonk.wasm"
export CONTRACT_ID_FILE="$ROOT_DIR/.contract_id"
export DATASET_DIR="$ROOT_DIR/circuits/simple_circuit/fixtures"
# Pass as CARGO_BUILD_RUSTFLAGS to each contract build, which the justfile also does.
# `stellar contract build` adds its path-hiding flag to that variable.
export WASM_RUSTFLAGS="-Ctarget-feature=+bulk-memory"

# Proof flavour the verifier contract is deployed with and checked against:
#   non_zk (default) - fixtures/non_zk.proof
#   zk               - fixtures/zk.proof
export PROOF_FLAVOUR="${PROOF_FLAVOUR:-non_zk}"
# The constructor takes the flavour as its u32 value: 0 is NonZk, 1 is Zk.
case "$PROOF_FLAVOUR" in
  non_zk) export CONTRACT_FLAVOUR=0 ;;
  zk)     export CONTRACT_FLAVOUR=1 ;;
  *)
    echo "PROOF_FLAVOUR must be non_zk or zk, not '$PROOF_FLAVOUR'" >&2
    exit 1
    ;;
esac

# Colors for output
export RED='\033[0;31m'
export GREEN='\033[0;32m'
export BLUE='\033[0;34m'
export NC='\033[0m'
