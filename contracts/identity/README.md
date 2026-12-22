# Identity contract

This example proves knowledge of a field element whose Poseidon2 hash is the
public input. The [contract](src/lib.rs) stores the verification key for the
[identity circuit](../../circuits/identity/src/main.nr) and checks one proof per call.

**A valid proof does not identify the caller.** Anyone can copy a successful
call and repeat it. An application must bind the proof to an authenticated
caller and add a nonce to prevent replay.

**The proofs are non-ZK**, so they can reveal information about the preimage.
Use only test values.

## Run it

Run all commands from the repository root. The tests need no network:

```bash
cargo test -p identity --locked
```

For a local network, install the tools in the [quickstart](../../README.md) and start
Docker.

```bash
just setup
just start
just deploy-identity
just verify-identity
```

`just deploy-identity` saves the contract address in `.identity_contract_id`.
To deploy and verify on the public testnet, run `just identity-e2e testnet`.
Run `just stop` when you finish with the local network.

The [TypeScript client](../../scripts/invoke_identity/invoke_identity.ts) makes
the same call. Remove `--dry-run` to submit it.

```bash
cd scripts/invoke_identity
npm install
npm run invoke -- prove --contract-id "$(cat ../../.identity_contract_id)" --dry-run
```

## Interface

| Call | Behaviour |
| --- | --- |
| `__constructor(vk_bytes)` | Checks the key and stores it. The key cannot change afterwards. |
| `vk_bytes()` | Returns the stored key. Compare it with the key for your circuit. |
| `prove_identity(public_inputs, proof_bytes)` | Checks the 32-byte hash and the proof. Returns `VerifyError` if it rejects them. |

If the stored key is missing or invalid, `prove_identity` panics instead of
returning a `VerifyError`.

## Change the circuit or its inputs

Install `jq`. Set `preimage` and the matching `hash` in
[`Prover.toml`](../../circuits/identity/Prover.toml), then run
`just build-circuits identity`. If the build changes `vk`, deploy a new contract.
See the [circuit guide](../../circuits/README.md) for the build outputs.
