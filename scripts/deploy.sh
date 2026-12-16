#!/usr/bin/env bash
set -euo pipefail

# shellcheck source=scripts/config.sh
source "$(dirname "${BASH_SOURCE[0]}")/config.sh"

# Deploys with the committed fixtures; the circuit is not rebuilt.
for file in vk public_inputs "$PROOF_FLAVOUR.proof"; do
  if [[ ! -f "$DATASET_DIR/$file" ]]; then
    echo -e "${RED}Missing $DATASET_DIR/$file.${NC}" >&2
    echo "Run bash circuits/scripts/build_all.sh $(basename "$(dirname "$DATASET_DIR")")" >&2
    exit 1
  fi
done

echo -e "${BLUE}1. Ensuring $STELLAR_SOURCE_ACCOUNT account is set up...${NC}"
./scripts/fund_account.sh

echo -e "${BLUE}2. Building the Soroban contract...${NC}"
BUILD_ARGS=(--package rs-soroban-ultrahonk)
if [[ "$PROOF_FLAVOUR" == "zk" ]]; then
  BUILD_ARGS+=(--features zk)
fi
stellar contract build "${BUILD_ARGS[@]}"

echo -e "${BLUE}3. Deploying the contract ($CONTRACT_FLAVOUR) to $STELLAR_NETWORK_NAME...${NC}"
DEPLOY_OK=0
for attempt in $(seq 1 "$STELLAR_DEPLOY_RETRIES"); do
  echo "Deployment attempt $attempt/$STELLAR_DEPLOY_RETRIES..."
  if CONTRACT_ID=$(stellar contract deploy \
    --wasm "$CONTRACT_WASM" \
    --source "$STELLAR_SOURCE_ACCOUNT" \
    --network "$STELLAR_NETWORK_NAME" \
    -- \
    --vk_bytes-file-path "$DATASET_DIR/vk" \
    --flavour "$CONTRACT_FLAVOUR"); then
    DEPLOY_OK=1
    break
  fi
  echo -e "${RED}  Deployment failed (attempt $attempt), retrying in ${STELLAR_DEPLOY_RETRY_INTERVAL} seconds...${NC}"
  sleep "$STELLAR_DEPLOY_RETRY_INTERVAL"
done

if [[ "$DEPLOY_OK" -ne 1 ]]; then
  echo -e "${RED}Failed to deploy contract after $STELLAR_DEPLOY_RETRIES attempts.${NC}"
  exit 1
fi

echo "$CONTRACT_ID" > "$CONTRACT_ID_FILE"

echo -e "\n${GREEN}Contract deployed successfully! Contract ID:${NC}"
echo -e "${BLUE}$CONTRACT_ID (saved to $(basename "$CONTRACT_ID_FILE"))${NC}"
