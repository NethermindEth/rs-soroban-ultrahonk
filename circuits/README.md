# Circuits

This directory is the canonical home for Noir circuits used by the verifier, example contracts, and integration tests.

## Layout

```text
circuits/
  coverage/        gates that reach every UltraHonk relation
  fib_chain/       ten Fibonacci steps
  identity/        a Poseidon2 preimage; used by the identity contract
  lookup_heavy/    50 rounds of u32 XOR (lookups)
  many_pubs/       18 public inputs
  range_heavy/     100 u64 comparisons (range checks)
  recursive/       verifies a simple_circuit proof (see below)
  simple_circuit/  one inequality between a private and a public input
  small_circuit/   one public input that must equal 1
  tornado/         Tornado-style Merkle membership; used by the mixer contract
  scripts/         build_all.sh
```

Each circuit directory holds `Nargo.toml`, `Prover.toml`, `src/main.nr` and the committed
`fixtures/`; a build adds `target/`. The build scripts discover those directories
automatically and skip anything without a Noir manifest.

## Rebuild Artifacts

Build every circuit, one circuit, or a selected list:

```bash
./circuits/scripts/build_all.sh
./circuits/scripts/build_all.sh simple_circuit
./circuits/scripts/build_all.sh simple_circuit fib_chain
```

The scripts use the Noir, Barretenberg and Foundry versions pinned in `toolchain` at
the repository root. `scripts/install_toolchain.sh` installs them (sha256-checked) into
`~/.cache/ultrahonk-toolchain/`; a `nargo`, `bb` or `forge` on `PATH` is not used. To
call one yourself, run `eval "$(bash scripts/install_toolchain.sh env nargo bb forge)"`: it sets
`NARGO`, `BB` and `FORGE` to their paths.

The reference values in `fixtures/` come from the Solidity verifier bb generates, run
with `forge`. Deploying and the end-to-end scripts read the committed fixtures and do
not rebuild them.

## Target Files

After a successful build, `circuits/<name>/target/` contains `<project>.json` and
`<project>.gz` from `nargo compile` / `nargo execute`, and one directory per proof
flavour, both with the Keccak transcript: `non_zk/` (`bb -t evm-no-zk`) and `zk/`
(`bb -t evm`), each with `vk`, `vk_hash`, `proof` and `public_inputs`. Every proof has
passed `bb verify`.

## Committed Fixtures

`target/` is gitignored, so `build_all.sh` also copies each circuit's outputs into a
committed `fixtures/` directory. Tests and tools can use those without Noir or bb:

```text
circuits/<name>/fixtures/
  vk                     verification key (the same for both flavours)
  public_inputs          32 bytes per public input
  non_zk.proof           bb -t evm-no-zk, Keccak
  non_zk.reference.json  what bb's verifier computes for non_zk.proof
  zk.proof               bb -t evm, Keccak
  zk.reference.json      what bb's verifier computes for zk.proof
```

Non-ZK proving is deterministic, so CI rebuilds every circuit and fails if `fixtures/`
changes or a circuit has none. ZK proofs are randomized, so `build_all.sh` keeps the
committed `zk.proof` while it verifies against the fresh `vk`. A changed `vk` is a
changed on-chain verification key.

Each proof has a reference file beside it. The file holds the values bb's own verifier
computes on the way to accepting that proof: the challenges, the sumcheck targets, the
relation values and the opening check. A test of one verifier stage compares against
them, so a wrong value shows up at the stage that produced it and not at the final
pairing check. [`tools/bb-reference`](../tools/bb-reference/README.md) writes the files
and describes their contents.

The build makes the reference files from the committed proofs, not from the fresh ones
in `target/`. That matters for ZK, where a new proof would have different values. As
long as `zk.proof` is kept, its reference file comes out the same on every build, so the
CI check covers it too.

Rust tests read a proof and its reference values together, through
`Fixture::load(name, flavour)` in `crates/test-utils`. The loader refuses reference
values that do not belong to the proof.

## Add A Circuit

1. Create `circuits/<name>/src/main.nr`.
2. Add `circuits/<name>/Nargo.toml`.
3. Add or generate `circuits/<name>/Prover.toml`.
4. Run `./circuits/scripts/build_all.sh <name>`.
5. Update `CIRCUIT_COUNT` in `crates/test-utils/src/fixture.rs`. The tests that read every
   circuit fail until it matches.
6. Commit `circuits/<name>/fixtures/` and point tests or example contracts at it.

For `tornado`, the build script regenerates `Prover.toml` through `contracts/tornado_classic/contracts/examples/populate_publics.rs` by default.
Set `GENERATE_PROVER=0` to keep existing prover inputs.

`recursive` verifies a `simple_circuit` proof inside the circuit, so its proof carries a
non-default pairing-point object. bb's in-circuit verifier takes only Poseidon2-transcript
proofs, so the build script first proves `simple_circuit` with `bb -t noir-recursive-no-zk`
and writes that proof to `recursive/Prover.toml` with `jq`.
bb randomizes the outer proof even without ZK, so `build_all.sh` keeps the committed
`recursive/fixtures/non_zk.proof` while it verifies, as it does for every `zk.proof`.
