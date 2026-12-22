# Tornado Classic mixer

This example shows a deposit and a single-use withdrawal. The
[mixer](contracts/src/mixer.rs) keeps the commitments in a Merkle tree and calls a
deployed verifier contract to check each withdrawal proof.

**Do not use it with funds.** It transfers no tokens, and the
[audit](../../audits/README.md) excluded the mixer contract.

**Deploy the verifier with the ZK flavour**, as the tests do. A non-ZK proof does not
hide the nullifier, the secret or the Merkle path, so it can link a withdrawal to
its deposit.

## Run it

Run all commands from the repository root. The tests need no network:

```bash
cargo test -p tornado_classic_contracts --locked
```

`mixer_withdraw_and_double_spend_rejected` in the
[test suite](contracts/tests/mixer.rs) shows the whole flow. There is no
deployment script.

To print the cost of a deposit and a withdrawal, install the Stellar CLI and run
the ignored cost test:

```bash
cargo test -p tornado_classic_contracts --locked --test mixer \
  mixer_costs -- --exact --ignored --nocapture
```

## Interface

| Call | Behaviour |
| --- | --- |
| `__constructor(verifier)` | Stores the address of the verifier contract. That contract fixes the key and the proof flavour. |
| `deposit(commitment)` | Adds a leaf to the depth-20 Poseidon2 tree and updates the root. Rejects a duplicate commitment. |
| `withdraw(public_inputs, proof_bytes)` | Reads the root and the nullifier hash, 32 bytes each. Rejects a used nullifier or an old root, checks the proof, then marks the nullifier as used. |

The commitment is the hash of `(nullifier, secret)`. The nullifier hash is the
hash of `(nullifier, 0)`. The [circuit](../../circuits/tornado/src/main.nr) proves
that the commitment is in the tree without naming it as a public input.

Each deposit changes the root. A proof made before a new deposit therefore fails
with `RootMismatch`.

## Change the circuit or its inputs

Install `jq`, then run `just build-circuits tornado`. The build reads the inputs
from [`Prover.toml`](../../circuits/tornado/Prover.toml). See the
[circuit guide](../../circuits/README.md) for the build outputs.

If you change the hash or the tree depth, work out new values for `Prover.toml` by
hand. The build or the withdrawal test fails if they are wrong. If you change `nullifier` or
`secret`, change them in the [test suite](contracts/tests/mixer.rs) too.
