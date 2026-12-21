# Measure proof verification costs

[measure_ultrahonk_costs.ts](measure_ultrahonk_costs.ts) simulates a
contract call over Soroban RPC. It reports CPU instructions, ledger bytes
read and written, the minimum resource fee, and the sizes of the proof,
public inputs and signed transaction envelope.

**Use a dedicated test account.** The helper needs a secret even for
simulation because it signs the assembled transaction locally to measure
the envelope size. It submits that transaction only with `--submit`.
The secret passes through a command-line argument and may be visible in
process listings or logs. Keep shell tracing off and never paste a secret
into a command you save or share.

## Simulate a local verification

Follow the [local quickstart](../../README.md) through `just deploy`.
Leave the network running. The example assumes the funded local account
is `alice` and the deployment uses the default non-ZK proof. From the
repository root, run

```bash
cd scripts/measure_ultrahonk_costs
npm ci
npx ts-node measure_ultrahonk_costs.ts \
  --contract-id "$(cat ../../.contract_id)" \
  --source-secret "$(stellar keys secret alice | tail -n 1 | tr -d '[:space:]')"
```

The command reads the [simple circuit fixtures](../../circuits/simple_circuit/fixtures).
For a ZK deployment, add `--flavour zk`. The [pinned toolchain](../../toolchain)
uses Noir 1.0.0 and Barretenberg 6.1.0.

| Option | Value |
| --- | --- |
| `--contract-id` | Required address of the deployed contract |
| `--source-secret` | Required secret of a funded account on the selected network |
| `--method` | Defaults to `verify_proof`. The method must accept public inputs followed by proof bytes. |
| `--dataset` | Directory containing `public_inputs` and the selected proof. Defaults to `circuits/simple_circuit/fixtures` in the repository. |
| `--flavour` | `non_zk` selects `non_zk.proof` (`UltraKeccakFlavor`, default). `zk` selects `zk.proof` (`UltraKeccakZKFlavor`). |
| `--rpc-url` | Defaults to `http://localhost:8000/soroban/rpc` |
| `--network-passphrase` | Defaults to the standalone network passphrase. Change it together with the RPC URL. |
| `--submit` | Sends the signed transaction after simulation and waits for the ledger result |

To measure [identity verification](../../contracts/identity/README.md),
use the address in `../../.identity_contract_id`, pass `--method prove_identity`
and select `--dataset ../../circuits/identity/fixtures`. Keep the default
non-ZK flavour.

## Read the report

The CPU percentage uses a fixed reference of 100 million instructions.
The helper does not query the network limit. Ledger read and write bytes
measure storage traffic. The report does not include peak memory use.

The minimum resource fee comes from simulation. Add `--submit` to see the
fee charged on the ledger, including for a failed transaction. The report
also shows a fee breakdown when the helper can decode it. Check the
transaction status before treating a fee as the cost of a successful call.

The repository's [verify script](../verify.sh) already submits a proof
before it runs this helper. On localnet it measures by default. On testnet
set `MEASURE_COSTS=1` to enable measurement. Setting `MEASURE_SUBMIT=1`
with measurement enabled sends a **second transaction**.
