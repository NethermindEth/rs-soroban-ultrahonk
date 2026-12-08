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

The tool needs Foundry's `forge` and the `bb` version pinned in `noir-toolchain`. It gets `bb` from `circuits/scripts/install_toolchain.sh --path bb`, which installs the pinned version when it is missing and fails on any other version. It takes `forge` from `PATH`, or from the `FORGE` variable. On its first run `forge` downloads solc 0.8.30, the compiler bb's own Solidity project uses.

```bash
tools/bb-reference/run.sh <evm|evm-no-zk> <circuit-name> <vk> <proof> <public_inputs> <out.json>
```

The proof, VK and public inputs are the binary files `bb write_vk` and `bb prove` write for the same target. The circuit name is only recorded in `meta`.

### Producing the inputs

`circuits/scripts/build_all.sh` writes the non-ZK inputs. For every circuit it leaves `vk`, `public_inputs` and `non_zk.proof` in `circuits/<name>/fixtures/`, made for the `evm-no-zk` target, and CI fails when a fresh build changes them. The key and the public inputs are the same for both targets, so only the ZK proof has to be made by hand.

From the circuit's directory, solve the witness and prove for the `evm` target with the committed key:

```bash
cd circuits/simple_circuit
nargo execute
bb prove -t evm -b target/simple_circuit.json -w target/simple_circuit.gz -k fixtures/vk -o target/zk
```

`target/zk/proof` is the ZK proof.

### Running the tool on them

The committed non-ZK values for `simple_circuit` were produced with:

```bash
tools/bb-reference/run.sh evm-no-zk simple_circuit \
  circuits/simple_circuit/fixtures/vk \
  circuits/simple_circuit/fixtures/non_zk.proof \
  circuits/simple_circuit/fixtures/public_inputs \
  crates/ultrahonk-soroban-verifier/tests/fixtures/reference/simple_circuit/evm-no-zk/reference.json
```

For the ZK values, pass `evm`, the ZK proof, and `evm/reference.json` as the output.

## How it works

`bb write_solidity_verifier` emits a verifier with the verification key compiled in, so the script generates a fresh one for every run. The harness in `harness/` is a contract that inherits that verifier. It first calls the unmodified `verify` and stops if bb rejects the proof. It then calls the verifier's internal functions in the order `verify` and `verifySumcheck` call them, and writes down the intermediate values.

The generated verifier is never edited. Where bb keeps results in local variables, the harness has to repeat bb's code to see them, and each repeated part is checked against bb.

The first two parts are short: the sumcheck round loop, and the list of ten relation calls inside `accumulateRelationEvaluations`. The 31 subrelation values must batch to the number bb's `accumulateRelationEvaluations` returns, which is written as `grandHonkRelationSum`. For `evm-no-zk` that number must equal the final round target. For `evm` it is masked first: `maskedRelationSum` is `grandHonkRelationSum * (1 - rowDisablingProduct) + libraEvaluation * libraChallenge`, where `rowDisablingProduct` is the product of `1 - u_i` over the sumcheck challenges from index 2 and `libraEvaluation` is read from the proof. The masked sum is what must equal the final round target. The third part is larger. `verifyShplemini` returns only the pairing result, so its body is copied into the harness, and so is `checkEvalsConsistency` for ZK. The copies differ from bb's functions only at the end, where they record their values and no longer return a boolean. The harness requires that the pairing points it computes satisfy bb's `pairing`, for a proof bb's own `verify` has just accepted. A scalar or commitment that differed from bb's would give different points and fail that check.

If a later bb release changes any of this code, the copies have to be refreshed from the newly generated verifier. Until they are, the run fails instead of writing values that no longer match.

The build happens in `.build/<flavour>/`, which is ignored by git.

## Fixtures and the proofs they belong to

Reference values describe one proof. A ZK proof contains random masking, so proving the same circuit twice gives two different proofs with different challenges; a non-ZK proof is reproducible.

That decides where each input lives. The key, the public inputs and the non-ZK proof are the circuit fixtures in `circuits/<circuit>/fixtures/`, which CI rebuilds and compares on every run. The ZK proof cannot be rebuilt to the same bytes, so it is committed next to its values. `crates/ultrahonk-soroban-verifier/tests/fixtures/reference/<circuit>/` holds `evm-no-zk/reference.json`, `evm/reference.json` and `evm/proof`.

The Rust reader in `tests/reference/mod.rs` compares the SHA-256 values in `meta` with the inputs it loads and refuses to load on a mismatch. It also checks that the file holds every value of its flavour, with arrays of the lengths bb gives them. When a circuit fixture changes, the reader fails for both flavours until the values are refreshed.

To refresh the non-ZK values, run the tool on the circuit fixtures. To refresh the ZK values, make a new ZK proof, copy it to `evm/proof`, and run the tool on that copy. Replacing the ZK proof without rerunning the tool leaves the two out of step, and the reader will say so.
