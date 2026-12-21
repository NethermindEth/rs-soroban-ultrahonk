# Tornado Classic mixer example

This example demonstrates a deposit and a single-use withdrawal in a
simulated Soroban environment. **Do not use it with funds.** The
[mixer](contracts/src/mixer.rs) transfers no tokens. Its tests use non-ZK
proofs, so the nullifier, secret and Merkle path have no confidentiality
guarantee. The [OpenZeppelin audit](../../audits/README.md) included the
Tornado circuit at the audited revision and excluded the mixer contract.

## Run the tests

From the repository root, use the committed [Tornado fixtures](../../circuits/tornado/fixtures).

```bash
cargo test -p tornado_classic_contracts --locked --features testutils
```

The tests register the verifier with the Tornado key and `Flavour::NonZk`,
then pass its address to the mixer constructor. That address is fixed at
deployment. The verifier supports both `UltraKeccakFlavor` and
`UltraKeccakZKFlavor` from Barretenberg 6.1.0. The mixer delegates proof
verification to the chosen instance, so its address determines which key
and flavour a withdrawal must use.

## Follow a deposit through withdrawal

1. `deposit(commitment)` inserts a new leaf into a depth-20 Poseidon2 Merkle
   tree and updates its root. Duplicate commitments are rejected.
2. The [Noir circuit](../../circuits/tornado/src/main.nr) derives the leaf
   from `(nullifier, secret)` and the nullifier hash from `(nullifier, 0)`.
   It checks that the supplied path leads from the leaf to the public root.
3. `withdraw(public_inputs, proof_bytes)` reads two 32-byte fields in order,
   `root` then `nullifier_hash`. It rejects a spent nullifier or a root that
   differs from the current root. After the verifier accepts the proof,
   the mixer marks the nullifier hash as spent.

A new deposit changes the root. A proof prepared before that deposit can
therefore fail with `RootMismatch` even if nobody has spent the nullifier.

In the [test suite](contracts/tests/mixer.rs),
`deposit_then_withdraw_against_real_root_succeeds` starts with an empty tree
and uses the commitment, public inputs and proof in
[`fixtures/e2e`](../../circuits/tornado/fixtures/e2e). The first deposit
produces the root in those public inputs. Other tests can set the root
directly with `set_root`, which is available only in test builds or with
`testutils` enabled.

## Rebuild the fixtures

Install `jq` and run `just build-circuits tornado` after changing the circuit. The
[build script](../../circuits/scripts/build_all.sh) uses the repository's
[pinned tools](../../toolchain), including Noir 1.0.0 and bb 6.1.0. By
default it runs [populate_publics.rs](contracts/examples/populate_publics.rs)
to generate the prover inputs, then builds a second witness for the first
deposit into an empty tree.

Use `GENERATE_PROVER=0 just build-circuits tornado` to keep your own
`Prover.toml`. This also skips regeneration of `fixtures/e2e`, so those
files can still refer to an earlier circuit.
