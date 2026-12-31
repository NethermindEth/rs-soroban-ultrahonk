# rs-soroban-ultrahonk

Verify Noir UltraHonk proofs on Stellar with the
[Rust library](crates/ultrahonk-soroban-verifier/README.md) or deploy the
[Soroban contract](contracts/rs-soroban-ultrahonk) and call `verify_proof`.
This checkout targets [Noir 1.0.0 and Barretenberg 6.1.0](toolchain) and
uses Soroban SDK 30.0.0. The contracts require Stellar protocol 30 or newer.

| Proof flavour | bb target | Deployment setting | Hides the witness |
| --- | --- | --- | --- |
| `UltraKeccakFlavor` | `evm-no-zk` | `PROOF_FLAVOUR=non_zk` (default) | No |
| `UltraKeccakZKFlavor` | `evm` | `PROOF_FLAVOUR=zk` | Yes |

Both flavours support recursive proofs. The library's `verify_batch` always
folds each proof's carried pairing points into its opening. The
[experimental method](crates/ultrahonk-soroban-verifier/README.md#recursive-batches)
`verify_batch_separate_pairs` weights them separately and awaits independent
review. The contract selects this method only when built with its own
`experimental-recursive-batch` feature.

**The default proof does not hide the witness.** A private circuit input can
still influence data visible in the proof on-chain. Use `zk` when the witness
must stay private. Public inputs are visible with either flavour.

The [OpenZeppelin audit](audits/README.md) covers version 0.1 only. Moving from
0.1? See the [migration guide](MIGRATION.md) and the [changelog](CHANGELOG.md).

## Verify a proof locally

The quickstart deploys the contract with the verification key for
[`simple_circuit`](circuits/simple_circuit) and submits a proof from the
same checkout. The key, public inputs and proofs are committed, so you can
run it without installing Noir, Barretenberg or Foundry.

Install [Rust](https://rustup.rs/) 1.92.0 or newer, Docker, [Node.js](https://nodejs.org/)
with npm, and curl. Start Docker, then run these commands from the repository root.

```bash
cargo install --locked stellar-cli@30.0.1
cargo install just
just setup
```

`just setup` adds the `wasm32v1-none` target and installs the Node dependencies
for the helper scripts. To start a local network, deploy, verify and stop the
network in one run, use `just e2e`. You can also run each step separately.

```bash
just start
just deploy
just verify
```

`just deploy` funds the local `alice` account, builds the contract and saves
its address in `.contract_id`. By default, `just verify` submits `non_zk.proof`
to that address. Pass `just verify <CONTRACT_ID>` to use another instance.

### Verify a ZK proof

Each contract instance accepts one flavour for its lifetime. To switch to
ZK proofs, deploy a new instance and select the same flavour when verifying.

```bash
PROOF_FLAVOUR=zk just deploy
PROOF_FLAVOUR=zk just verify
```

Run `just stop` when you finish. Use `just --list` to see all available tasks.

### Before trusting a deployment

Anyone can deploy a contract with a key and flavour of their choice. The
constructor fixes both at deployment. Check `vk_bytes()` against the key
for your circuit and check `flavour()` separately. Both flavours share the
same key. Sending the other flavour's proof fails with `ProofLength`.

The contract lets anyone call `verify_proof`. A successful call does not
authenticate the submitter or prevent replay. An application that authorizes
an action must enforce those checks itself.

## Quickstart (testnet)

Run `just testnet` to fund the account, deploy and verify on the public
testnet. This skips the local Docker container. To run each step separately,
select the network in your shell first.

```bash
export STELLAR_NETWORK_NAME=testnet
just fund
just deploy
just verify
```

The [network configuration](scripts/config.sh) sets the RPC URL and network
passphrase. Override them with `STELLAR_RPC_URL` and
`STELLAR_NETWORK_PASSPHRASE` when using a custom endpoint.

Run `unset STELLAR_NETWORK_NAME` to return to localnet. Deploy again or pass
the local contract ID to `just verify`, since each deployment overwrites
`.contract_id`.

### Measure verification costs

On localnet, `just verify` also prints a cost report. On testnet, set
`MEASURE_COSTS=1` to get one. The report reads the source account's secret key,
so use a test account. See the
[cost script](scripts/measure_ultrahonk_costs/README.md) for the options.

## Verify your own circuit

`just deploy` always uses `simple_circuit`. For your own circuit, install the
[pinned](toolchain) `nargo` and `bb` from this repository's root. Then create the key
and a ZK proof in the circuit's directory:

```bash
eval "$(bash scripts/install_toolchain.sh env nargo bb)"
cd <circuit>
"$NARGO" execute
"$BB" prove -t evm -b target/<name>.json -w target/<name>.gz --write_vk -o target
```

Return to this repository's root for the remaining steps. Run `just setup` if you
skipped the quickstart. Start the local network with `just start` and fund `alice`
with `just fund`. Then build the contract, deploy it with your key and submit the
proof:

```bash
just build-contract --package rs-soroban-ultrahonk
stellar contract deploy \
  --wasm target/wasm32v1-none/release/rs_soroban_ultrahonk.wasm \
  --source alice --network local \
  -- --vk_bytes-file-path <circuit>/target/vk --flavour 1
stellar contract invoke --id <CONTRACT_ID> \
  --source alice --network local --send yes \
  -- verify_proof \
  --public_inputs-file-path <circuit>/target/public_inputs \
  --proof_bytes-file-path <circuit>/target/proof
```

For a non-ZK proof, use `-t evm-no-zk` and `--flavour 0`. To call the contract
from TypeScript, see the [invocation helper](scripts/invoke_ultrahonk/README.md).

## Rebuild circuit fixtures

Install `jq`, then run `just build-circuits` when you change a circuit or the
proving toolchain.
Pass a name, such as `just build-circuits simple_circuit`, to build only one.
The [circuit guide](circuits/README.md) covers the tools, the fixture layout and
how to add a circuit.

## Tests

The tests read the committed fixtures and build the contract Wasm, so they need
the setup from the quickstart but no proving tools or network.

```bash
cargo test --workspace --locked
cargo test -p tornado_classic_contracts --locked --features testutils
```

To test only the verifier, run `cargo test -p ultrahonk_soroban_verifier --locked`.
To exercise the experimental recursive schedule in both the verifier and
contract, run `cargo test --workspace --locked --features experimental-recursive-batch`.

## Publishing the verifier library

See [PUBLISHING.md](PUBLISHING.md) for the release steps of `ultrahonk_soroban_verifier`.

## Acknowledgements

This repository is maintained under the NethermindEth organization. The project originated in [`yugocabrio/rs-soroban-ultrahonk`](https://github.com/yugocabrio/rs-soroban-ultrahonk), and we gratefully acknowledge Yugo Cabrio and Changmin Cho (`indextree`) for the original work this repository builds on.

## License

Licensed under either [MIT](LICENSE-MIT) or [Apache License 2.0](LICENSE-APACHE),
at your option (`MIT OR Apache-2.0`). Existing copyright notices are retained
in the MIT license files. Third-party dependencies and vendored code retain
their own licenses and notice requirements.
