# Measure proof verification costs

[measure_ultrahonk_costs.ts](measure_ultrahonk_costs.ts) measures one call to a
deployed contract over Soroban RPC. Use it for the costs on a real network: the
minimum resource fee, the transaction size and the fee charged on the ledger.

A Rust test already measures the instructions and memory of every circuit. It runs
the same Wasm locally and needs no network:

```bash
cargo test -p rs-soroban-ultrahonk --locked --test integration_tests \
  verify_proof_costs -- --exact --ignored --nocapture
```

**Use a dedicated test account.** The script needs its secret key even for a
simulation, because it signs the transaction to measure its size. The key is a
command-line argument, so process listings and logs can show it.

## Run it

Follow the [quickstart](../../README.md) through `just deploy` and leave the
network running. `just verify` submits a proof and then runs this script:

| Command | Result |
| --- | --- |
| `just verify` | Measures on localnet, but not on testnet |
| `MEASURE_COSTS=0 just verify` | Does not measure |
| `MEASURE_COSTS=1 just verify` | Measures on testnet too |
| `MEASURE_COSTS=1 MEASURE_SUBMIT=1 just verify` | Also sends a second transaction and reports the fee charged |

To measure another contract or method, run the script directly. From the repository
root, this example measures a deployed
[identity contract](../../contracts/identity/README.md):

```bash
cd scripts/measure_ultrahonk_costs
npm ci
npm run measure -- \
  --contract-id "$(cat ../../.identity_contract_id)" \
  --source-secret "$(stellar keys secret alice | tail -n 1 | tr -d '[:space:]')" \
  --method prove_identity --dataset ../../circuits/identity/fixtures
```

## Options

| Option | Use |
| --- | --- |
| `--contract-id` | Address of the deployed contract. Required. |
| `--source-secret` | Secret key of a funded account on the network. Required. |
| `--method` | Method that takes the public inputs, then the proof. The default is `verify_proof`. |
| `--dataset` | Directory with `public_inputs` and the proof. The default is the `simple_circuit` fixtures. |
| `--flavour` | `non_zk` (default) sends `non_zk.proof`. `zk` sends `zk.proof`. |
| `--rpc-url`, `--network-passphrase` | The default is localnet. Change both together. |
| `--submit` | Sends the transaction after the simulation and reports the fee charged. |

## Read the report

- The CPU percentage compares with the transaction limit of the network that you
  measure on. The script reads it over RPC. `just start` gives localnet testnet's limits.
- The ledger read and write bytes measure storage traffic. The report does not show
  memory.
- The minimum resource fee comes from the simulation. The fee charged needs
  `--submit`. A failed transaction also pays a fee, so check its status first.
