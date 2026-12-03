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

## Known-Good Hashes

The `target/` directories are gitignored, so `circuits/ARTIFACT_HASHES.txt` records the
SHA-256 of every circuit's `vk` as reviewed. CI rebuilds all circuits and runs
`circuits/scripts/check_artifact_hashes.sh`, which fails on any mismatch or on a circuit
with no entry. Regenerate the manifest with `--update` only after an intentional change
to a circuit, the vendored Poseidon2 source, or the pinned toolchain; each changed entry
is a changed on-chain verification key.

## Target Files

After a successful build, `circuits/<name>/target/` contains:

- `<project>.json` and `<project>.gz` from `nargo compile` / `nargo execute`
- `proof` and `proof_fields.json`
- `vk` and `vk_fields.json`
- `public_inputs` and `public_inputs_fields.json`

## Add A Circuit

1. Create `circuits/<name>/src/main.nr`.
2. Add `circuits/<name>/Nargo.toml`.
3. Add or generate `circuits/<name>/Prover.toml`.
4. Run `./circuits/scripts/build_all.sh <name>`.
5. Point tests or example contracts at `circuits/<name>/target/`.

For `tornado`, the build script regenerates `Prover.toml` through `contracts/tornado_classic/contracts/examples/populate_publics.rs` by default.
Set `GENERATE_PROVER=0` to keep existing prover inputs.
