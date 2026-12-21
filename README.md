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

Both flavours support recursive proofs. When a circuit verifies another proof,
the verifier folds the pairing points carried by the outer proof into the
final pairing check.

**The default proof does not hide the witness.** A private circuit input can
still influence data visible in the proof on-chain. Use `zk` when the witness
must stay private. Public inputs are visible with either flavour.

**Audit scope.** [OpenZeppelin reviewed the 0.1 code](#audit-status).
The Barretenberg 6.1 port, ZK verification and the recursive pairing-point
fold have not been audited by OpenZeppelin.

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

The deployment script enables the wrapper contract's `zk` Cargo feature.
Without it, the constructor rejects `Zk` with `ZkNotEnabled`. The verifier
library itself supports both flavours without a feature flag.

Run `just stop` when you finish. Use `just --list` to see all available tasks.

### Before trusting a deployment

Anyone can deploy a contract with a key and flavour of their choice. The
constructor fixes both at deployment. Check `vk_bytes()` against the key
for your circuit and check `flavour()` separately. Both flavours share the
same key. Sending the other flavour's proof fails with `ProofLength`.

The contract lets anyone call `verify_proof`. A successful call does not
authenticate the submitter or prevent replay. An application that authorizes
an action must enforce those checks itself.

## Available `just` commands

| Command                     | Description                                                     |
|-----------------------------|-----------------------------------------------------------------|
| `just setup`                | Check dependencies, install Node packages, add Rust target      |
| `just start`                | Start the Stellar localnet container                            |
| `just stop`                 | Stop the Stellar localnet container                             |
| `just fund`                 | Generate and fund the `alice` test account                      |
| `just build-circuits`       | Compile Noir circuits and generate proof, VK, and public inputs |
| `just build-contract`       | Build the Soroban contract WASM                                 |
| `just deploy`               | Build contract and deploy it with the committed VK              |
| `just verify [CONTRACT_ID]` | Verify proof on-chain (reads `.contract_id` if no arg given)    |
| `just e2e`                  | Run the full localnet pipeline in one shot                      |
| `just testnet`              | Run the full testnet pipeline (fund → deploy → verify)          |
| `just clean`                | Stop container and remove `.contract_id`                        |

The underlying shell scripts in `scripts/` are still available if you prefer to use them directly.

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

`just verify` submits the proof, then runs a separate
[cost simulation](scripts/measure_ultrahonk_costs/README.md) by default on
localnet. The script reads the source account's secret key for the report,
so measurement is opt-in on testnet. Use a test account.

- `MEASURE_COSTS=0 just verify` skips the report.
- `MEASURE_COSTS=1 just verify` enables the simulation.
- `MEASURE_COSTS=1 MEASURE_SUBMIT=1 just verify` also submits a second
  transaction to measure the fee charged on the ledger.

## Rebuild circuit fixtures

Rebuild the fixtures when you change a circuit or the proving toolchain.
Install `jq` first. The build uses [pinned versions](toolchain) of Nargo,
Barretenberg and Foundry's `forge` to generate proofs and record the
intermediate values from the Solidity verifier for the Rust tests.

```bash
just build-circuits simple_circuit
just build-circuits                   # all circuits
```

The [installer](scripts/install_toolchain.sh) checks archive hashes and
caches the tools in `~/.cache/ultrahonk-toolchain/`. To install Nargo and bb
separately or locate a pinned binary, use the installer directly.

```bash
bash scripts/install_toolchain.sh
bash scripts/install_toolchain.sh env nargo
```

See the [circuit guide](circuits/README.md) for the fixture layout and
instructions for adding a circuit.

## Invoke the contract from TypeScript

The [invocation helper](scripts/invoke_ultrahonk/README.md) reads the public
inputs and proof from a fixture directory. This example uses the local
non-ZK deployment. Add `--flavour zk` for a ZK instance.

```bash
cd scripts/invoke_ultrahonk
npm install
npx ts-node invoke_ultrahonk.ts invoke \
  --dataset ../../circuits/simple_circuit/fixtures \
  --contract-id $(cat ../../.contract_id) \
  --network local \
  --source-account alice \
  --send yes
```

## Tests

The Rust tests read the committed fixtures. To test the verifier alone,
run `cargo test -p ultrahonk_soroban_verifier --locked`.

The contract integration tests also build Wasm with `stellar contract build`.
Install the Stellar CLI and the `wasm32v1-none` target as in the quickstart.
CI runs the workspace with default features and tests additional features
per package.

```bash
cargo test --workspace --locked
cargo test -p ultrahonk_soroban_verifier --locked --all-features
cargo test -p rs-soroban-ultrahonk --locked --features zk
cargo test -p tornado_classic_contracts --locked --features testutils
```

## Moving to a new bb version

1. Pin the new version in [`toolchain`](toolchain) and rebuild the fixtures and their reference
   values with `circuits/scripts/build_all.sh`.
2. Compare `honk_contract.hpp` and `honk_zk_contract.hpp` between the two versions. Port each
   change, constants included, into `crates/ultrahonk-soroban-verifier`: a function goes into
   the Rust function whose `// bb v6.1.0:` line names it, a constant into `src/types.rs`. Check
   every row of [`DEVIATIONS.md`](crates/ultrahonk-soroban-verifier/DEVIATIONS.md) again. Then
   update references to the current version in the documentation and source
   comments. Keep historical version numbers in audit and release records.
3. The transcript must absorb the same values as bb, in the same order and encoding. A changed
   order is a soundness bug even when every test passes.
4. Run `cargo test -p ultrahonk_soroban_verifier --all-features`. The stage tests compare each
   value with bb's reference values.

## References

- Noir language: https://noir-lang.org/
- Barretenberg (bb): https://github.com/AztecProtocol/aztec-packages
- rs-soroban-ultrahonk: https://github.com/yugocabrio/rs-soroban-ultrahonk
- Soroban documentation: https://developers.stellar.org/docs/build/smart-contracts
- Soroban SDK (Rust): https://github.com/stellar/rs-soroban-sdk

## Audit status

OpenZeppelin reviewed selected files at
[`661db07`](https://github.com/NethermindEth/rs-soroban-ultrahonk/tree/661db07200f890b1bd9a7349ed787c70a706dd12)
in August 2026. The review covered the 0.1 verifier, the verifier and identity
contracts, and selected circuits. It included the Tornado circuit and excluded
the mixer contract.

The [audit report](audits/2026-09-18-openzeppelin-ultrahonk-verifier-audit.pdf)
records five low-severity findings and six notes. All eleven were resolved by
[`15703c1`](https://github.com/NethermindEth/rs-soroban-ultrahonk/commit/15703c16a8ec69df27f9e14a9069b3f8d9896f5b).
The [audit record](audits/README.md) lists the dates, report checksum and
internal reviews.

## Publishing the verifier library

See [PUBLISHING.md](PUBLISHING.md) for release checks and the manual crates.io
publishing steps for `ultrahonk_soroban_verifier`. The example contracts and test
utilities are private workspace packages.

## Acknowledgements

This repository is maintained under the NethermindEth organization. The project originated in [`yugocabrio/rs-soroban-ultrahonk`](https://github.com/yugocabrio/rs-soroban-ultrahonk), and we gratefully acknowledge Yugo Cabrio and Changmin Cho (`indextree`) for the original work this repository builds on.

## License

Licensed under either [MIT](LICENSE-MIT) or [Apache License 2.0](LICENSE-APACHE),
at your option (`MIT OR Apache-2.0`). Existing copyright notices are retained
in the MIT license files. Third-party dependencies and vendored code retain
their own licenses and notice requirements.
