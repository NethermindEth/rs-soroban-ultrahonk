# Identity contract

The [identity circuit](../../circuits/identity/src/main.nr) proves knowledge
of a field element whose Poseidon2 hash equals the public input. The
[contract](src/lib.rs) stores the verification key. Each call supplies the
hash and proof, and a successful call leaves the contract state unchanged.

**A valid proof does not identify the caller.** Anyone can copy a successful
call and repeat it. The contract checks no caller address and consumes no
nonce. An application that needs authentication must bind the proof to an
authenticated caller. To prevent replay, it also needs a freshness check,
such as a contract-issued nonce consumed on success.

The [verifier](../../crates/ultrahonk-soroban-verifier/README.md) supports
Barretenberg 6.1.0 proofs of both flavours, `UltraKeccakFlavor` and
`UltraKeccakZKFlavor`. This example fixes the flavour to `NonZk`. The
preimage is a private circuit input, but the proof can reveal information
about it. Use only test values you can disclose.

## Run the example

From the repository root, run the in-memory tests with the committed
[fixtures](../../circuits/identity/fixtures). No network or prover is needed.

```bash
cargo test -p identity --locked
```

For a local deployment, follow the [setup instructions](../../README.md)
and start Docker. These steps build the contract, fund the test account,
deploy with the identity key and submit the committed proof.

```bash
just setup
just start
just deploy-identity
just verify-identity
just stop
```

`just deploy-identity` saves the address in `.identity_contract_id`.
Before stopping the network, run `just verify-identity` again to see that
the same proof still verifies.

To run the deployment and verification on public testnet, select the
network before the script reads its RPC settings. This submits transactions.

```bash
STELLAR_NETWORK_NAME=testnet just identity-e2e testnet
```

### Inspect the proof with the TypeScript client

From the repository root, use the [identity client](../../scripts/invoke_identity/invoke_identity.ts)
to inspect the fixture and preview a local call. The client uses `__dirname`,
so run it in CommonJS mode. The subshell keeps this setting local to the example.

```bash
(
  cd scripts/invoke_identity
  npm install
  export TS_NODE_COMPILER_OPTIONS='{"module":"CommonJS"}'
  npm run invoke -- info
  npm run invoke -- prove --contract-id "$(cat ../../.identity_contract_id)" --dry-run
)
```

The preview needs the address saved by a local deployment. Removing
`--dry-run` submits the call by default. Use a running local network and
the address for that network.

## Contract interface

| Call | Behaviour |
| --- | --- |
| `__constructor(vk_bytes)` | Validates the key and stores it once. Invalid keys return `VkLoadError`. A second initialization raises `AlreadyInitialized`. |
| `vk_bytes()` | Returns the stored key or `VkNotSet`. Compare the bytes with the key for the circuit you trust. |
| `prove_identity(public_inputs, proof_bytes)` | Checks a single 32-byte big-endian hash and a non-ZK proof. A rejected proof returns `VerifyError`. |

A missing or malformed stored key causes `prove_identity` to panic with
`VkNotSet` or `VkLoadError`. A typed client sees
`Err(Err(InvokeError::Contract(code)))` for these failures. See the
[verifier errors](../../crates/ultrahonk-soroban-verifier/src/verifier.rs)
for the key and proof error codes.

## Change the example

Install `jq`. Set `preimage` and its matching `hash` in
[`Prover.toml`](../../circuits/identity/Prover.toml), then run
`just build-circuits identity`. The [circuit build](../../circuits/README.md)
uses Noir 1.0.0 and bb 6.1.0 and generates both proof flavours. The identity
contract uses `non_zk.proof` and `public_inputs`. If a circuit change produces
a new `vk`, deploy a new instance. There is no key rotation method.
