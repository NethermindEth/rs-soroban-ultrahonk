# Circuits

This directory is the canonical home for Noir circuits used by the verifier, example contracts, and integration tests.

## Layout

```text
circuits/
  simple_circuit/  Nargo.toml, Prover.toml, src/main.nr, target/
  fib_chain/       Nargo.toml, Prover.toml, src/main.nr, target/
  tornado/         Nargo.toml, Prover.toml, src/main.nr, target/
  scripts/         build_all.sh
```

Each circuit directory must contain a `Nargo.toml`. The build scripts discover
those directories automatically and skip anything without a Noir manifest.

## Rebuild Artifacts

Build every circuit, one circuit, or a selected list:

```bash
./circuits/scripts/build_all.sh
./circuits/scripts/build_all.sh simple_circuit
./circuits/scripts/build_all.sh simple_circuit fib_chain
```

The scripts use the Noir and Barretenberg versions pinned in `noir-toolchain` at the
repository root, installing them (sha256-checked) when missing from `PATH`.

## Target Files

After a successful build, `circuits/<name>/target/` contains:

- `<project>.json` and `<project>.gz` from `nargo compile` / `nargo execute`
- `proof` and `proof_fields.json`
- `vk` and `vk_fields.json`
- `public_inputs` and `public_inputs_fields.json`

## Committed Fixtures

`target/` is gitignored, so `build_all.sh` also copies each circuit's outputs into a
committed `fixtures/` directory. Tests and tools can use those without Noir or bb:

```text
circuits/<name>/fixtures/
  vk             verification key
  public_inputs  32 bytes per public input
  non_zk.proof   UltraHonk, Keccak transcript
```

Proving is deterministic, so CI rebuilds every circuit and fails if `fixtures/`
changes or a circuit has none. A changed `vk` is a changed on-chain verification key.

## Add A Circuit

1. Create `circuits/<name>/src/main.nr`.
2. Add `circuits/<name>/Nargo.toml`.
3. Add or generate `circuits/<name>/Prover.toml`.
4. Run `./circuits/scripts/build_all.sh <name>`.
5. Commit `circuits/<name>/fixtures/` and point tests or example contracts at it.

For `tornado`, the build script regenerates `Prover.toml` through `contracts/tornado_classic/contracts/examples/populate_publics.rs` by default.
Set `GENERATE_PROVER=0` to keep existing prover inputs.

`recursive` verifies an UltraHonk proof of `simple_circuit` inside the circuit, so its
proof carries a non-default pairing-point object. Its committed `Prover.toml` holds a
`simple_circuit` proof with the Poseidon2 transcript, which the in-circuit verifier
needs. To regenerate it, run in `simple_circuit` after `nargo execute`:

```bash
bb prove --scheme ultra_honk --oracle_hash poseidon2 --output_format fields \
  -b target/simple_circuit.json -w target/simple_circuit.gz -o target/p2
bb write_vk --scheme ultra_honk --oracle_hash poseidon2 --output_format fields \
  -b target/simple_circuit.json -o target/p2
```

Then set `verification_key`, `proof` and `public_inputs` in `recursive/Prover.toml` to
the arrays in `vk_fields.json`, `proof_fields.json` and `public_inputs_fields.json`.
