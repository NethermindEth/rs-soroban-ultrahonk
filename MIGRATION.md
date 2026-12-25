# Migrating from 0.1 to 0.2

Rebuild the circuit, regenerate the verification key and proofs, and deploy a
new contract instance. The 0.2 verifier cannot use a 0.1 key, and the example
contract fixes its key at deployment. Keep the old address and client together
if you still need to verify existing proofs.

## Rebuild the proof artifacts

| Dependency or artifact | 0.1.1 | 0.2.0-beta.1 |
| --- | --- | --- |
| Noir | 1.0.0-beta.9 | 1.0.0 |
| Barretenberg (bb) | 0.87.0 | 6.1.0 |
| Soroban SDK | 28 | 30 |
| Minimum Stellar protocol | 28 | 30 |
| Binary verification key | 1,760 bytes | 1,888 bytes |
| Proof length | 14,592 bytes | Depends on the circuit size and flavour |

Choose the proof flavour before generating proofs. Both targets use the
Keccak transcript and produce the same key for a given circuit. If the
witness must stay private, require ZK proofs in the contract. A non-ZK proof
exposes witness-dependent data even when the circuit input is private.

| Flavour | Target for `bb write_vk` and `bb prove` | Rust argument | Deployment script |
| --- | --- | --- | --- |
| `UltraKeccakFlavor` | `-t evm-no-zk` | `Flavour::NonZk` | `PROOF_FLAVOUR=non_zk` (default) |
| `UltraKeccakZKFlavor` | `-t evm` | `Flavour::Zk` | `PROOF_FLAVOUR=zk` |

For a repository circuit, run `just build-circuits simple_circuit` with
your circuit's name in place of `simple_circuit`. The [build script](circuits/scripts/build_all.sh)
uses the [pinned tools](toolchain) and writes both proofs, the shared `vk`
and `public_inputs` to the circuit's [fixtures directory](circuits/README.md).

## Update the Rust integration

Update the verifier dependency and `soroban-sdk` together. Remove the
verifier's `std` and `trace` features from your manifest. The library
includes both flavours without feature flags.

Replace `UltraHonkVerifier::new(env, vk)` with a constructor that specifies
the flavour. For example, this helper accepts only ZK proofs.

```rust
use soroban_sdk::{Bytes, Env};
use ultrahonk_soroban_verifier::{Flavour, UltraHonkVerifier, VkLoadError};

fn load(env: &Env, vk: &Bytes) -> Result<UltraHonkVerifier, VkLoadError> {
    UltraHonkVerifier::new(env, Flavour::Zk, vk)
}
```

Keep calling `verifier.verify(proof, public_inputs)`. Remove checks against
`PROOF_FIELDS` and `PROOF_BYTES`. Both constants are gone, and the verifier
checks the length against the key and flavour. Pass the circuit's public
inputs in order as canonical big-endian 32-byte field elements. The proof
already contains the pairing points. For recursive proofs, the verifier
folds those points into the final pairing check.

Import the public types from the crate root. The implementation modules
are private and `get_vk()` is gone. Use `vk_hash()` to identify the loaded
key, `flavour()` to check the selected flavour and `vk_bytes()` to get the
original key bytes.

To check the key only once, store the `UltraHonkVerifier` itself in the
constructor and read it back to verify. It is not checked again, so read it
only from the contract's own storage and never take one from a caller.

## Redeploy the contract and update clients

The [verifier contract](contracts/rs-soroban-ultrahonk/src/lib.rs) takes
`vk_bytes` **then** `flavour` at deployment. The wire values are `0` for
non-ZK and `1` for ZK. The [identity contract](contracts/identity/src/lib.rs)
still takes just the key and always uses `NonZk`.

Regenerate clients from the new contract interface. `vk_bytes()` now returns
the bytes directly, not a `Result`. Check `vk_bytes()` and
`flavour()` at the new verifier address before switching traffic. The
contract call remains `verify_proof(public_inputs, proof_bytes)`, with
the arguments in the opposite order from the Rust library's `verify`.

## Update error handling

The verifier and identity constructors return `VkLoadError`. Their proof
methods return `VerifyError`. Both enums now have fixed contract codes.

### Contract error codes

If your client calls both old and new deployments, decode errors using
the version at each address.

| 0.1 contract error | 0.2 equivalent |
| --- | --- |
| `VkInvalidLength` (1) | `InvalidLength` (9101) |
| `VkInvalidParameters` (2) | `InvalidParameters` (9102) |
| `ProofParseError` (3) | `ProofLength` (9201) |
| `VerificationFailed` (4) | Codes 9202–9211, depending on which check failed |
| `VkNotSet` (5) | Removed. The constructor always stores the key. |
| `AlreadyInitialized` (6) | Removed. The host runs the constructor only once. |
| `VkInvalidPoint` (7) | `InvalidPoint` (9103) |

### Library errors

| 0.1 library error | 0.2 variants and contract codes |
| --- | --- |
| `VkLoadError::WrongLength` | `InvalidLength` (9101) |
| `VkLoadError::InvalidParameters` | `InvalidParameters` (9102) |
| `VkLoadError::InvalidPoint` | `InvalidPoint` (9103) |
| `VerifyError::InvalidInput` | `ProofLength` (9201), `PublicInputsLength` (9202), `NonCanonicalField` (9203), `LimbOutOfRange` (9204), `InvalidPoint` (9205), `PointAtInfinity` (9206), `InvertOfZero` (9207) |
| `VerifyError::SumcheckFailed` | `SumcheckFailed` (9208) |
| New ZK checks | `GeminiChallengeInSubgroup` (9209), `ConsistencyCheckFailed` (9210) |
| `VerifyError::ShplonkFailed` | `ShpleminiFailed` (9211) |
| New batch API | `InvalidBatch` (9212) |

If you match `VerifyError` exhaustively, add an arm for `InvalidBatch`.
The verifier returns it when the batch is empty or an element cannot be
decoded as a `BatchItem`.

Reserve codes 9101–9103 and 9201–9212 for the verifier when defining your
own contract errors. The identity contract panics during verification if its
stored key is invalid. Handle a panic separately from a returned proof error.

See the [changelog](CHANGELOG.md) for the change in recursive proof handling
and the [audit record](audits/README.md) for the scope of the 0.1 review.
