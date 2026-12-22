# rs-soroban-ultrahonk

Soroban contract wrapper around the Noir(UltraHonk) verifier. The VK and the proof flavour are set at deploy time; proofs are verified with `public_inputs` and `proof`.

## Acknowledgements

This repository is maintained under the NethermindEth organization. The project originated in [`yugocabrio/rs-soroban-ultrahonk`](https://github.com/yugocabrio/rs-soroban-ultrahonk), and we gratefully acknowledge Yugo Cabrio and Changmin Cho (`indextree`) for the original work this repository builds on.

## Requirements Installation

Before you begin, ensure you have the following tools installed:

### 1. Rust and WASM target
Install Rust 1.92.0 or newer using [rustup](https://rustup.rs/):
```bash
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh
rustup target add wasm32v1-none
```

### 2. Stellar CLI
Install Stellar CLI 30.0.1 (also used in CI):
```bash
cargo install --locked stellar-cli@30.0.1
```

Contracts use Soroban SDK 30.0.0 and require a network running protocol 30 or newer.

### 3. Noir and Barretenberg
The versions are pinned in [`toolchain`](toolchain), together with the SHA-256 of every release archive. `scripts/install_toolchain.sh` installs each into `~/.cache/ultrahonk-toolchain/` when missing; a `nargo` or `bb` on `PATH` is not used. `build_all.sh` runs it first. To run the installer on its own:
```bash
bash scripts/install_toolchain.sh             # nargo and bb
bash scripts/install_toolchain.sh env nargo   # install, then print `export NARGO=<path>` (nargo, bb or forge)
```

### 4. Foundry
`just build-circuits` does more than build the circuits. It also writes the reference values the tests compare the verifier against, and those come from the Solidity verifier bb generates, which is run with `forge` from [Foundry](https://getfoundry.sh). You do not install it: `forge` is pinned in `toolchain` like `nargo` and `bb`, and the build installs it into the same cache.

Deploying and the end-to-end runs use the committed fixtures and do not rebuild the circuits, so they need none of these tools. A missing fixture stops them with the `build_all.sh` command that makes it.

### 5. Node.js
For the helper scripts used to invoke verified transactions (`scripts/invoke_ultrahonk`), ensure you have Node.js and npm installed:
- [Install Node.js](https://nodejs.org/)

### 6. Docker
Docker is required to run the local Standalone Network container (`stellar container start`).
- [Install Docker Desktop](https://www.docker.com/products/docker-desktop/) or Docker Engine depending on your system.

### 7. `just` (task runner)
We use [`just`](https://github.com/casey/just) as a convenient task runner for discoverability. Install it via cargo:
```bash
cargo install just
```
Once installed, run `just --list` to see all available commands.

## Quickstart (localnet)

Run `just --list` at any time to see available commands. The common workflow is:

### 1. Start the Network
Start a local Stellar network in a Docker container and configure your environment:
```bash
just start
```
*Optional: pass extra args to `stellar container start`, e.g. `just start --limits unlimited`*

### 2. Deploy the Contract
This funds your `alice` test account, builds the Soroban contract, and deploys it to the localnet with the committed key of `simple_circuit`:
```bash
just deploy
```
*(The generated `CONTRACT_ID` is saved locally to `.contract_id`)*

### 3. Verify a Proof
To send `simple_circuit`'s committed proof to the deployed contract:
```bash
just verify
```
*This automatically reads from `.contract_id` and executes `verify_proof` against your deployed contract. You can also pass a contract ID explicitly: `just verify <CONTRACT_ID>`*

### Choose the proof flavour
An instance accepts either non-ZK or ZK proofs, and the choice is fixed at deployment. `PROOF_FLAVOUR` sets it for the scripts. The default, `non_zk`, deploys a non-ZK instance and sends it `non_zk.proof`. To use ZK proofs, set it for both steps:
```bash
PROOF_FLAVOUR=zk just deploy
PROOF_FLAVOUR=zk just verify
```
Both flavours use the same contract build. The [audit](#audit-status) covered the 0.1 code. It predates the bb 6.1 port, recursive proofs and the ZK flavour, so none of these has been audited.

### Stop the Network
When you're done, tear down the container:
```bash
just stop
```

### One-shot E2E
To run the full pipeline (start → fund → deploy → verify) in one command:
```bash
just e2e
```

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

The same flow runs against the Stellar public testnet — there is no Docker container to start or stop. Either run the orchestrator:

```bash
just testnet
```

or invoke the steps individually after selecting the network:

```bash
export STELLAR_NETWORK_NAME=testnet
just fund    # registers testnet profile + friendbot funds 'alice'
just deploy  # builds + deploys to testnet (CONTRACT_ID saved to .contract_id)
just verify  # invokes verify_proof on testnet
```

Notes:
- `STELLAR_NETWORK_NAME` accepts `local` (default), `testnet`, or `mainnet`. RPC URL and network passphrase are auto-filled — override with `STELLAR_RPC_URL` / `STELLAR_NETWORK_PASSPHRASE` if needed.
- Cost measurement (the JS report) is skipped on testnet by default because it extracts the source-account secret. Re-enable with `MEASURE_COSTS=1 just verify`. The default report is simulation-only; add `MEASURE_SUBMIT=1` to also submit a separate measurement transaction and print the actual `feeCharged` from the ledger (real cost, costs ~0.014 XLM per run).
- `mainnet` is supported by config but `just fund` will refuse to call friendbot — fund the source account out-of-band before running `just deploy`.

## Circuits

All Noir circuits live under `/circuits/`. Each circuit keeps its source files and generated artifacts together, with build outputs under `circuits/<name>/target/`.

See [`circuits/README.md`](circuits/README.md) for the circuit layout, rebuild commands, and how to add a new circuit.

## Advanced usage

### Use the JS helper script

Expects a dataset folder with `public_inputs` and the proofs (the VK is already on-chain from deploy). It sends `non_zk.proof`; add `--flavour zk` for a contract deployed with the ZK flavour:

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

## VK and flavour policy (important)

This contract does not enforce access control:
- `__constructor` stores the VK and the proof flavour once at deploy time (immutable after first set).
- `verify_proof` always uses the stored VK and flavour. A proof of the other flavour has a different length and fails with `ProofLength`.
- Anyone can deploy an instance with any VK and either flavour, so check both `vk_bytes()` and `flavour()` before you trust an instance. Both flavours of a circuit share one key, so the VK alone does not tell you whether the instance accepts ZK proofs.

## Tests

> **Note:** Integration tests include circuit artifacts (VK, proof, public inputs) via `include_bytes!`. You must build the circuits first before running tests:
> ```bash
> just build-circuits
> ```
> This also installs the pinned `forge`; see Foundry above.
>
> The `rs-soroban-ultrahonk` integration tests build the contract with `stellar contract build`, so the Stellar CLI must be on `PATH`.

Run all unit and integration tests across the Cargo workspace (including `rs-soroban-ultrahonk` and `tornado_classic`):

```bash
cargo test --workspace --all-features --release
```

## Moving to a new bb version

1. Pin the new version in [`toolchain`](toolchain) and rebuild the fixtures and their reference
   values with `circuits/scripts/build_all.sh`.
2. Compare `honk_contract.hpp` and `honk_zk_contract.hpp` between the two versions. Port each
   change, constants included, into `crates/ultrahonk-soroban-verifier`: a function goes into
   the Rust function whose `// bb v6.1.0:` line names it, a constant into `src/types.rs`. Check
   every row of [`DEVIATIONS.md`](crates/ultrahonk-soroban-verifier/DEVIATIONS.md) again. Then
   replace both spellings of bb's version, 6.1.0 and 6.1, everywhere `git grep -n '6\.1'` finds
   them, including the top of `DEVIATIONS.md`, `src/lib.rs`, every `// bb v6.1.0:` line and this
   step.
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

OpenZeppelin audited this repository at commit
[`661db07`](https://github.com/NethermindEth/rs-soroban-ultrahonk/tree/661db07200f890b1bd9a7349ed787c70a706dd12)
between 10 and 28 August 2026 (UltraHonk Verifier Audit, report dated
18 September 2026): 5 Low severity findings and 6 notes, with no Critical, High or
Medium issues, and no soundness divergence identified in the core verification
equations. Every finding is accepted and resolved; the fixes are present from
commit [`15703c1`](https://github.com/NethermindEth/rs-soroban-ultrahonk/commit/15703c16a8ec69df27f9e14a9069b3f8d9896f5b)
onwards, which is on the release line.

The report is committed as
[`audits/2026-09-18-openzeppelin-ultrahonk-verifier-audit.pdf`](audits/2026-09-18-openzeppelin-ultrahonk-verifier-audit.pdf);
[`audits/README.md`](audits/README.md) records its checksum and the audited revision.

## Publishing the verifier library

See [PUBLISHING.md](PUBLISHING.md) for release checks and the manual crates.io
publishing steps for `ultrahonk_soroban_verifier`. The example contracts and test
utilities are private workspace packages.

## License

Licensed under either [MIT](LICENSE-MIT) or [Apache License 2.0](LICENSE-APACHE),
at your option (`MIT OR Apache-2.0`). Existing copyright notices are retained
in the MIT license files. Third-party dependencies and vendored code retain
their own licenses and notice requirements.
