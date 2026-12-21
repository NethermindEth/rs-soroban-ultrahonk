# bb-reference

A failed pairing check tells you little about where the Rust verifier
first diverged from bb. This tool records intermediate values from the
Solidity verifier that Barretenberg 6.1.0 generates for each circuit. The
Rust tests compare individual stages against those values, from the first
transcript challenge through the final pairing points.

The two Keccak targets are `evm-no-zk` (`UltraKeccakFlavor`) and `evm`
(`UltraKeccakZKFlavor`). Each reference file belongs to one proof, key,
set of public inputs and target.

## What it writes

One JSON file per proof. A field element is `0x` followed by 64 hex digits, big-endian. A curve point is `0x` followed by 128 hex digits: x, then y. The names are the ones bb's Solidity verifier uses.

| Object | Contents |
| --- | --- |
| `meta` | Circuit name, bb version, flavour, `logN`, the number of public inputs as bb counts them, the VK hash, and the SHA-256 of the proof, VK and public inputs files |
| `challenges` | `eta`, `romLogupGamma`, `beta`, `gamma`, the 30 `alphas`, `gateChallenges`, `sumCheckUChallenges`, `rho`, `geminiR`, `shplonkNu`, `shplonkZ`; ZK adds `libraChallenge` |
| `publicInputsDelta` | The public input delta |
| `sumcheck` | `roundTargets`, `powPartialEvaluation`, the 31 `subrelations`, `grandHonkRelationSum`; ZK adds `rowDisablingProduct` and `maskedRelationSum` |
| `shplemini` | The MSM `scalars` and the `commitments` they multiply, in bb's order; the values behind the scalars (`powersOfEvaluationChallenge`, `unshiftedScalar`, `shiftedScalar`, `batchedEvaluation`, `foldPosEvaluations`, `constantTermAccumulator`); the pairing points `P0` and `P1`; `pairingPointsDefault`. ZK adds `denominators`, `batchingScalars` and a `consistency` object |

bb stores the gate and sumcheck challenges in arrays of 25. The file keeps the first `logN` entries, which are the only ones the verifier fills. `roundTargets` has `logN + 1` entries: entry `i` is the target that round `i` is checked against, and the last one is the value the relation sum must equal.

`P0` and `P1` are the points bb passes to the pairing check. A proof from a circuit that verifies another proof carries pairing points of its own, and bb folds them into `P0` and `P1` first. For such a proof `pairingPointsDefault` is `false` and `shplemini` gains a `fold` object with `P0BeforeFold`, `P1BeforeFold`, the proof's points `P0Other` and `P1Other`, and the `recursionSeparator`. The `recursive` circuit's fixtures are such proofs.

The ZK `consistency` object holds what bb's `checkEvalsConsistency` computes before it compares: `vanishingPolyEval`, `challengePolyEval`, `lagrangeFirst` and `lagrangeLast`.

## Running it

From the repository root, run the [circuit build](../../circuits/README.md)
to refresh a circuit's fixtures and both reference files together.

```bash
./circuits/scripts/build_all.sh simple_circuit
```

If the proofs are already in place and only the harness changed, regenerate
just the reference files.

```bash
tools/bb-reference/run.sh simple_circuit circuits/simple_circuit/fixtures
```

The first argument supplies `meta.circuit`. The directory named by the
second argument must contain
`vk`, `public_inputs`, `non_zk.proof` and `zk.proof`. The script writes
`non_zk.reference.json` and `zk.reference.json` alongside them.

[run.sh](run.sh) uses `BB` and `FORGE` when both are set. Otherwise it asks
the [installer](../../scripts/install_toolchain.sh) for both pinned binaries.
When supplying your own paths, check the versions first. The script records
`BB_VERSION` from [toolchain](../../toolchain) in the JSON without checking
the supplied binary. [foundry.toml](foundry.toml) selects solc 0.8.30.

## What the harness checks

Each run generates a Solidity verifier with the circuit's key compiled in.
The [non-ZK harness](harness/Reference.t.sol) and [ZK harness](harness/ReferenceZK.t.sol)
inherit their respective verifiers. Each first calls the generated `verify`
and stops if the proof fails.

Some intermediate values exist only as local variables. To record them
without editing the generated contract, the harness repeats the sumcheck
rounds, batches the 31 subrelations and reconstructs the opening check.
It compares the batched sum with bb's `accumulateRelationEvaluations` and
checks the final round target. For ZK proofs it applies the row-disabling
factor and Libra term before comparing the target.

The harness also checks that the reconstructed pairing points pass bb's
pairing check. This checks the combined result. It cannot certify each
intermediate scalar or commitment independently. When upgrading bb,
compare the copied calculations with the newly generated verifier even
if the harness still passes.

The build happens in `.build/<flavour>/`, which is ignored by git.

## Keeping a proof and its reference values together

The circuit build can retain an existing ZK proof or the non-ZK proof of
the recursive circuit. Both can vary on a fresh run. The harness always
reads the selected proofs from `fixtures/`, so the JSON follows the proof
the Rust tests actually load. See the [fixture retention rules](../../circuits/README.md#which-proofs-change-on-a-rebuild).

[`Fixture::load`](../../crates/test-utils/src/fixture.rs) loads one flavour
and passes its files to [`BbValues::parse`](../../crates/test-utils/src/bb_values.rs).
The loader checks the circuit name, target, recorded bb version and SHA-256
hashes of the proof, key and public inputs. It also checks round counts,
the final sumcheck target and flavour-specific fields. The verifier's
stage tests check additional array lengths and compare the values themselves.

If the pinned bb version changes, old reference files fail the version
check. Rebuild the circuits before running the stage tests again.
