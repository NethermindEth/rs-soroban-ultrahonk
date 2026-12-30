#!/usr/bin/env bash
# Fails when a contract Wasm is larger than the network's limit.
# Usage: bash scripts/check_wasm_size.sh FILE.wasm...
set -euo pipefail

# Mainnet `max_contract_code_entry_size_bytes` in soroban-sdk 30's `InvocationResourceLimits`.
limit=131072

[ $# -gt 0 ] || { echo "usage: $0 FILE.wasm..." >&2; exit 2; }
status=0
for f in "$@"; do
  size=$(($(wc -c <"$f")))
  echo "$f: $size of $limit bytes"
  if [ "$size" -gt "$limit" ]; then
    echo "error: $f is $size bytes, over the $limit-byte contract limit; reduce its size" >&2
    status=1
  fi
done
exit "$status"
