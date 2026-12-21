# Invoke the UltraHonk verifier

Use [invoke_ultrahonk.ts](invoke_ultrahonk.ts) to inspect a proof and
its public inputs or call `verify_proof` on a deployed Soroban contract.
The contract already holds the key and proof flavour.

## Inspect committed fixtures

With Node.js and npm installed, run these commands from the repository root.

```bash
cd scripts/invoke_ultrahonk
npm ci
npx ts-node invoke_ultrahonk.ts prepare
npx ts-node invoke_ultrahonk.ts prepare --flavour zk
```

`prepare` prints byte and field counts without contacting a network. It
does not verify the proof. By default it reads the
[`simple_circuit` fixtures](../../circuits/simple_circuit/fixtures).
The repository uses [Noir 1.0.0 and Barretenberg 6.1.0](../../toolchain).

| `--flavour` | Proof file | Verifier flavour |
| --- | --- | --- |
| `non_zk` (default) | `non_zk.proof` | `UltraKeccakFlavor` |
| `zk` | `zk.proof` | `UltraKeccakZKFlavor` |

Both commands accept `--dataset` for a directory containing `public_inputs`
and the selected proof. Pass `--public-inputs` or `--proof` to override
either file. Relative paths start at the working directory. An explicit
`--proof` takes precedence over the filename selected by `--flavour`.

## Call a local deployment

Use the [local quickstart](../../README.md) to start the network and deploy
the verifier. Leave the network running. From `scripts/invoke_ultrahonk`,
preview the command for the default non-ZK deployment.

```bash
npx ts-node invoke_ultrahonk.ts invoke --contract-id "$(cat ../../.contract_id)" --dry-run
```

**Pass the address explicitly.** If you omit `--contract-id`, the helper
uses a hardcoded address. It does not read `.contract_id` itself. Check the
address and network before submitting. For a ZK deployment, add
`--flavour zk` to both the preview and the actual call.

```bash
npx ts-node invoke_ultrahonk.ts invoke \
  --contract-id "$(cat ../../.contract_id)" \
  --network local --source-account alice --send yes
```

The helper writes the inputs and proof to temporary files, passes their
paths to `stellar contract invoke` and removes them on exit. A dry run
prints the command and skips the CLI call. The printed paths expire when
the helper finishes, so rerun the helper to submit.

| Invocation option | Behaviour |
| --- | --- |
| `--network` | Stellar CLI network profile, default `local` |
| `--source-account` or `--source` | Signing identity, default `alice` |
| `--send` | `yes` submits, `no` skips submission, `default` leaves the choice to the CLI |
| `--cost` | Forwards the Stellar CLI cost flag |
| `--dry-run` | Reads the files and prints the command without invoking the CLI |

If a proof from the same circuit fails with `ProofLength`, check the
contract's `flavour()`. Both flavours use the same verification key, but
their proof lengths differ. Changing `--flavour` only selects a file.
