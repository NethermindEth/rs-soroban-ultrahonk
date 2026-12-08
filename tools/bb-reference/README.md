# bb-reference

When a proof fails in our verifier, the only signal is that the final pairing check did not hold. Nothing says whether a challenge, a relation or an MSM scalar was the first value to go wrong. This tool produces the values Barretenberg's own Solidity verifier computes at each step for a given proof, so that a stage of the Rust verifier can be tested against them on its own.

It targets bb 6.1.0 and covers both verifier targets: `evm` (zero-knowledge) and `evm-no-zk`.

The values belong to those two targets and to no other proof format. A proof from an older bb release, or one made for a different target, has another length and another transcript: bb 6.1's Solidity verifier starts its transcript from the VK hash. A verifier can only be compared with these values once it reads bb 6.1 proofs of the same target.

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

`P0` and `P1` are the points bb passes to the pairing check. A proof from a circuit that verifies another proof carries pairing points of its own, and bb folds them into `P0` and `P1` first. For such a proof `pairingPointsDefault` is `false` and `shplemini` gains a `fold` object with `P0BeforeFold`, `P1BeforeFold`, the proof's points `P0Other` and `P1Other`, and the `recursionSeparator`. None of the committed fixtures is such a proof yet, so this part of the harness has not run on real data.

The ZK `consistency` object holds what bb's `checkEvalsConsistency` computes before it compares: `vanishingPolyEval`, `challengePolyEval`, `lagrangeFirst` and `lagrangeLast`.

## Running it

The tool needs Foundry's `forge` and the `bb` version pinned in `noir-toolchain`, which is 6.1.0. It takes the binaries from `PATH`, or from the `BB` and `FORGE` variables, and stops if `bb` reports any other version. On its first run `forge` downloads solc 0.8.30, the compiler bb's own Solidity project uses.

```bash
tools/bb-reference/run.sh <evm|evm-no-zk> <circuit-name> <vk> <proof> <public_inputs> <out.json>
```

The proof, VK and public inputs are the binary files `bb write_vk` and `bb prove` write for the same target. The circuit name is only recorded in `meta`.

### The committed values

`circuits/scripts/build_all.sh` runs the tool for every circuit, once per flavour. It builds the circuit, leaves `vk`, `public_inputs`, `non_zk.proof` and `zk.proof` in `circuits/<name>/fixtures/`, and then writes `non_zk.reference.json` and `zk.reference.json` next to them. To refresh the values of one circuit:

```bash
./circuits/scripts/build_all.sh simple_circuit
```

To run the tool by hand on the same files:

```bash
tools/bb-reference/run.sh evm simple_circuit \
  circuits/simple_circuit/fixtures/vk \
  circuits/simple_circuit/fixtures/zk.proof \
  circuits/simple_circuit/fixtures/public_inputs \
  circuits/simple_circuit/fixtures/zk.reference.json
```

For the non-ZK values, pass `evm-no-zk`, `non_zk.proof` and `non_zk.reference.json`.

## How it works

`bb write_solidity_verifier` emits a verifier with the verification key compiled in, so the script generates a fresh one for every run. The harness in `harness/` is a contract that inherits that verifier. It first calls the unmodified `verify` and stops if bb rejects the proof. It then calls the verifier's internal functions in the order `verify` and `verifySumcheck` call them, and writes down the intermediate values.

The generated verifier is never edited. Where bb keeps results in local variables, the harness has to repeat bb's code to see them, and each repeated part is checked against bb.

The first two parts are short: the sumcheck round loop, and the list of ten relation calls inside `accumulateRelationEvaluations`. The 31 subrelation values must batch to the number bb's `accumulateRelationEvaluations` returns, which is written as `grandHonkRelationSum`. For `evm-no-zk` that number must equal the final round target. For `evm` it is masked first: `maskedRelationSum` is `grandHonkRelationSum * (1 - rowDisablingProduct) + libraEvaluation * libraChallenge`, where `rowDisablingProduct` is the product of `1 - u_i` over the sumcheck challenges from index 2 and `libraEvaluation` is read from the proof. The masked sum is what must equal the final round target. The third part is larger. `verifyShplemini` returns only the pairing result, so its body is copied into the harness, and so is `checkEvalsConsistency` for ZK. The copies differ from bb's functions only at the end, where they record their values and no longer return a boolean. The harness requires that the pairing points it computes satisfy bb's `pairing`, for a proof bb's own `verify` has just accepted. A scalar or commitment that differed from bb's would give different points and fail that check.

If a later bb release changes any of this code, the copies have to be refreshed from the newly generated verifier. Until they are, the run fails instead of writing values that no longer match.

The build happens in `.build/<flavour>/`, which is ignored by git.

## Fixtures and the proofs they belong to

Reference values describe one proof. A ZK proof contains random masking, so proving the same circuit twice gives two different proofs with different challenges; a non-ZK proof is reproducible.

Both proofs are committed in `circuits/<circuit>/fixtures/`, and each has its reference file beside it. `build_all.sh` rebuilds the non-ZK proof to the same bytes on every run. It cannot do that for the ZK proof, so it keeps the committed `zk.proof` for as long as bb accepts it against the fresh key. The reference values are always computed from the proofs in `fixtures/` and never from a proof in `target/`, so a ZK proof that is kept also keeps its values.

CI runs the build and fails if any file in `fixtures/` changes. A reference file goes stale when its proof, the harness or the bb version changes and the build is not run again. In each case the fresh file differs from the committed one, and CI reports it.

Rust tests read the files through `Fixture::load(name, flavour)` in `crates/test-utils`. It loads the proof of that flavour together with its reference file and keeps the values in the fixture's `reference` field. Tests read reference values only through a fixture, so a test does not pair them with another circuit or flavour.

The loader checks the file before it returns. The SHA-256 values in `meta` must match the proof, the key and the public inputs it loaded, and `meta.bbVersion` must equal `BB_VERSION` in `noir-toolchain`. The file must also hold every value of its flavour and no field the loader does not know, in arrays of the lengths the verifier's own constants give. After a bb bump, then, every fixture fails to load until the build has been run again.
