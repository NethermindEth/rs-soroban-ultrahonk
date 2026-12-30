# proof-corpus

Each circuit has one committed proof per flavour, which is enough for the
regular tests. A change to the verifier's arithmetic, or a feature that
takes several proofs under one key, needs more than that.
[generate.py](generate.py) makes new proofs with the pinned bb and checks each
one with `bb verify`. It never changes the committed fixtures.

It needs Python 3.11 or newer and Git, which the installer and nargo use to
check and fetch the pinned `poseidon` dependency. The [installer](../../scripts/install_toolchain.sh)
supplies the other tools unless `NARGO`, `BB` and `FORGE` point to them. Either
way, their versions must match [toolchain](../../toolchain).

The repository itself can be an exported copy without `.git`. The manifest then
records `null` as the source commit.

## Generate proofs

Proving can keep every core busy, so start with a dry run. It prints the
circuits, the number of proofs and the output directory, then stops.

```bash
tools/proof-corpus/generate.py generate --circuit identity --cases 3 --dry-run
```

Drop `--dry-run` to generate them. Without `--circuit` the script covers every
circuit.

| Option | Effect | Default |
| --- | --- | --- |
| `-c`, `--circuit NAME` | Selects a circuit. Repeat it for more. | all |
| `-f`, `--flavour` | `non_zk`, `zk` or `both` | `both` |
| `-n`, `--cases N` | Cases per circuit. Each case has its own inputs and one proof per flavour. | 3 |
| `--seed N` | Chooses the inputs | a new seed |
| `--random-only` | Skips the edge values | off |
| `--inputs FILE...` | Proves your own `Prover.toml` files, one case each. Needs exactly one `--circuit`. | off |
| `--references` | Adds the values that [bb-reference](../bb-reference/README.md) records. Uses Forge. | off |
| `-o`, `--out DIR` | Output directory, which must not exist yet | `out/seed-<seed>`, or `out/<circuit>-inputs` with `--inputs` |
| `-j`, `--jobs N` | Circuits built at the same time | 1 |
| `--threads N` | Threads for each bb process | bb's own choice |

The first seven values for a circuit are edge cases, such as zero and the
largest allowed value, and the rest are random. A circuit that rejects one of
the edge values skips it. With only a few cases, use `--random-only` if you want
a different seed to give different inputs.

`small_circuit` accepts a single input. Its ZK proofs still differ because bb
randomizes them, but another non-ZK proof would be identical to the committed
one, so the script leaves it out.

## Output

```text
out/seed-<seed>/
  manifest.json            seed, versions, source commit and SHA-256 of every file
  <circuit>/
    vk                     the committed key
    001/
      Prover.toml
      public_inputs
      non_zk.proof
      zk.proof
      <flavour>.reference.json   with --references
```

`out/` is ignored by git. The manifest is written last, so a directory without
one comes from an interrupted run.

When reusing a set, run `generate.py check` to confirm that its files still
match the manifest. It compares paths and SHA-256 checksums and reports
missing, changed or unexpected files. Add `--verify` to run `bb verify` on
every proof as well.

```bash
tools/proof-corpus/generate.py check tools/proof-corpus/out/seed-7 --verify
```

## Run the Rust verifier on a set

To check whether the Rust verifier accepts the generated proofs, pass the
set's directory to the ignored test. A relative path starts at the repository
root.

```bash
PROOF_CORPUS=tools/proof-corpus/out/seed-7 cargo test -p ultrahonk_soroban_verifier --test it generated:: -- --ignored --nocapture
```

The test reports rejected proofs and compares the `non_zk.proof` and
`zk.proof` paths it finds with the proof paths in the manifest. It fails on
missing or unlisted paths. It does not check file contents against the
manifest, so replacing a proof with another valid proof for the same key
and public inputs can go unnoticed. It also skips the intermediate values
recorded by `--references`.

## Check the batch challenge and pairing points

Generate a set with `--references` and at least two distinct proofs for
one key and flavour. For example, from the repository root run

```bash
tools/proof-corpus/generate.py generate --circuit identity --cases 4 --references -o tools/proof-corpus/out/batch
PROOF_CORPUS=tools/proof-corpus/out/batch cargo test -p ultrahonk_soroban_verifier --lib batch_points_match_generated_references -- --ignored --nocapture
```

The test groups proofs by key and flavour and checks up to four at a time
in forward and reverse order. It repeats a lone proof to fill a batch.
For each order it computes the challenge from the files using the encoding
in [DEVIATIONS.md](../../crates/ultrahonk-soroban-verifier/DEVIATIONS.md#batch-challenge-encoding).
It then weights each proof's two reference points separately and compares
both sums with the verifier's points before the pairing check. Distinct
pairs make a change in weight order visible.

## Keep a proof that finds a bug

The seed reproduces the inputs. It does not reproduce a ZK proof or either
`recursive` proof, because bb randomizes them. If a generated proof exposes a
bug, commit that proof with its public inputs as a regression test.

## Add a circuit

`--inputs` works for any circuit that has a committed key. To generate inputs
as well, write a function in `generate.py` that returns the text of a
`Prover.toml`, and add it to `GENERATORS` with the range of values it accepts.
