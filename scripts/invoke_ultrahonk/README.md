# Invoke the UltraHonk verifier

[invoke_ultrahonk.ts](invoke_ultrahonk.ts) calls `verify_proof` on a deployed
verifier contract. `just verify` makes the same call for `simple_circuit`. Use this
script to send other proof files.

## Run it

Follow the [quickstart](../../README.md) through `just deploy` and leave the
network running. Then run these commands from the repository root:

```bash
cd scripts/invoke_ultrahonk
npm ci
npx ts-node invoke_ultrahonk.ts invoke \
  --contract-id "$(cat ../../.contract_id)" \
  --network local --source-account alice --send yes
```

**Always pass `--contract-id`.** The default is a fixed address, not your deployment.

To print the size of the inputs and the proof without a network, run
`npx ts-node invoke_ultrahonk.ts prepare`.

## Options

| Option | Use |
| --- | --- |
| `--dataset` | Directory with `public_inputs` and the proof. The default is the `simple_circuit` fixtures. |
| `--flavour` | `non_zk` (default) sends `non_zk.proof`. `zk` sends `zk.proof`. |
| `--public-inputs`, `--proof` | Replace one file from the dataset. |
| `--dry-run` | Prints the command without running it. |

Add `--help` after `invoke` or `prepare` for the full list.

The flavour must match the contract's. If it does not, the call fails with
`ProofLength`. Check `flavour()` on the contract.
