# Circuits

The verifier tests and example contracts use the committed files in each
circuit's `fixtures/` directory. You can run them without rebuilding the
circuits. Rebuild when you change a circuit, its inputs or the toolchain.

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
`fixtures/`. A build adds `target/`. The build scripts discover those directories
automatically and skip anything without a Noir manifest.

## Rebuild artifacts

Install `jq` before running the build. The script checks for it even when
you select a single circuit. From the repository root, choose one of these
commands to build all circuits or just the ones you need.

```bash
./circuits/scripts/build_all.sh
./circuits/scripts/build_all.sh simple_circuit
./circuits/scripts/build_all.sh simple_circuit fib_chain
```

The [toolchain](../toolchain) pins Noir 1.0.0, Barretenberg 6.1.0 and Foundry.
The [installer](../scripts/install_toolchain.sh) checks archive hashes and
caches binaries in `~/.cache/ultrahonk-toolchain/`. The build uses those
binaries even if other versions are on `PATH`. To use the same tools in
your shell, set `NARGO`, `BB` and `FORGE` to their paths.

```bash
tools=$(bash scripts/install_toolchain.sh env nargo bb forge) && eval "$tools"
```

## Target files

The build writes the compiled circuit and witness to
`circuits/<name>/target/` as `<project>.json` and `<project>.gz`.
It also creates a directory for each Keccak proof flavour.

| Directory | Flavour | bb target |
| --- | --- | --- |
| `non_zk/` | `UltraKeccakFlavor` | `-t evm-no-zk` |
| `zk/` | `UltraKeccakZKFlavor` | `-t evm` |

Each directory contains `vk`, `vk_hash`, `proof` and `public_inputs`.
The build runs `bb verify` on each fresh proof.

## Committed fixtures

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

### Which proofs change on a rebuild?

The [build script](scripts/build_all.sh) checks that the two flavours
produce the same key. It copies the new key and public inputs into
`fixtures/` before deciding which proofs to keep.

| File | What the build does |
| --- | --- |
| `non_zk.proof` outside `recursive/` | Copies the freshly generated proof. With the same inputs and tools the bytes should be reproducible. |
| `recursive/fixtures/non_zk.proof` | Keeps the existing proof if bb accepts it against the new key and public inputs. Otherwise it copies the fresh proof. |
| Every `zk.proof` | Uses the same retention rule as the recursive non-ZK proof. |

ZK proofs and both outer proofs of the recursive circuit can change between
runs. A fresh proof can verify the same statement yet produce different
transcript challenges. For this reason [bb-reference](../tools/bb-reference/README.md)
always regenerates the reference JSON from the proofs in `fixtures/`.
The Rust tests load each proof and its reference values together with
[`Fixture::load`](../crates/test-utils/src/fixture.rs).

After rebuilding all circuits, run the same check as CI. A reproducible
build leaves this command with no output.

```bash
git status --porcelain -- 'circuits/*/fixtures/*' circuits/recursive/Prover.toml
```

### Recursive and Tornado inputs

The [recursive circuit](recursive/src/main.nr) verifies a `simple_circuit`
proof inside Noir. The build generates that inner proof with the Poseidon2
transcript (`-t noir-recursive-no-zk`) and uses `jq` to write
`recursive/Prover.toml`. The two outer proofs use Keccak and carry
pairing points that the Soroban verifier folds into its final check.

For Tornado, the build runs
[populate_publics.rs](../contracts/tornado_classic/contracts/examples/populate_publics.rs)
to generate the inputs. It also creates a second witness for the first
deposit into an empty tree and writes the commitment, public inputs and
non-ZK proof to `tornado/fixtures/e2e/`. Set `GENERATE_PROVER=0` to keep
your existing inputs and skip regeneration of that second fixture.

## Add a circuit

1. Create `circuits/<name>/src/main.nr`.
2. Add `circuits/<name>/Nargo.toml`.
3. Add or generate `circuits/<name>/Prover.toml`.
4. Run `./circuits/scripts/build_all.sh <name>`.
5. Update `CIRCUIT_COUNT` in `crates/test-utils/src/fixture.rs`. The tests that read every
   circuit fail until it matches.
6. Commit `circuits/<name>/fixtures/` and point tests or example contracts at it.
