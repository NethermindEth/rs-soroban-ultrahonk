# UltraHonk Soroban Verifier

This Rust library verifies Noir UltraHonk proofs in Soroban contracts. It supports
Barretenberg **6.1.0** proofs on BN254 with the Keccak transcript, in two flavours.

| Proof flavour | bb target | Rust argument | Hides the witness |
| --- | --- | --- | --- |
| `UltraKeccakFlavor` | `evm-no-zk` | `Flavour::NonZk` | No |
| `UltraKeccakZKFlavor` | `evm` | `Flavour::Zk` | Yes |

Both flavours support recursive proofs.

The [OpenZeppelin audit](../../audits/README.md) covers version 0.1 only.

Moving from 0.1? See the [migration guide](../../MIGRATION.md) and the
[changelog](../../CHANGELOG.md).

## Add the library to a contract

```toml
[dependencies]
ultrahonk_soroban_verifier = "0.2.0-beta.1"
soroban-sdk = { version = "30.0.0", default-features = false }
```

The library is `no_std` and needs Rust 1.92 or newer. Contracts built with this
SDK require Stellar protocol 30 or newer.

## Verify a proof

Choose the verification key and flavour in the contract. Both flavours use
the same key for a given circuit, so the key alone cannot enforce a privacy
requirement. This helper accepts only ZK proofs.

```rust
use soroban_sdk::{Bytes, Env};
use ultrahonk_soroban_verifier::{Flavour, UltraHonkVerifier};

fn verify(
    env: &Env,
    vk: &Bytes,
    proof: &Bytes,
    public_inputs: &Bytes,
) -> Result<(), &'static str> {
    let verifier = UltraHonkVerifier::new(env, Flavour::Zk, vk)
        .map_err(|_| "invalid verification key")?;
    verifier.verify(proof, public_inputs)
        .map_err(|_| "invalid proof")
}
```

All three byte strings must belong to the same `Env`.

- `vk` is the 1,888-byte binary verification key from `bb write_vk`.
- `proof` is the binary proof from `bb prove`. Its length depends on the
  flavour and the circuit size. A mismatch returns `VerifyError::ProofLength`.
- `public_inputs` contains canonical, big-endian 32-byte field elements in
  circuit order. The pairing points are already in the proof.

A contract can return `VkLoadError` (9101–9103) and `VerifyError` (9201–9212)
directly. Both are `#[contracterror]` enums. Reserve those codes when defining
your own errors.

## Verify a batch

`UltraHonkVerifier::verify_batch` takes several proofs for the same key and
flavour, each with its own public inputs, and succeeds only if all of them are
valid. A batch of one calls `verify`. An empty batch or an element that
cannot be decoded as a `BatchItem` returns `VerifyError::InvalidBatch`.

Two or more proofs share a pairing check. If no proof carries pairing
points, they also share the opening multi-scalar multiplication (MSM).
The verifier combines the coefficients for each key commitment and the
generator across proofs. When any proof carries a pair, `verify_batch`
evaluates the openings separately. It uses each recursive proof's
opening to derive its recursion separator before combining the pairs.

The verifier derives the weights for the shared check from the key hash,
flavour, batch size and ordered proofs with their public inputs. Each proof
includes its KZG quotient. A single proof uses no batch weights.

### Recursive batches

The library's `verify_batch` always folds carried pairs into their openings.
A batch of `n` proofs checks `m = n` pairing equations. Enabling
`experimental-recursive-batch` anywhere in the dependency graph leaves
this method unchanged.

To share the opening MSM across recursive and mixed batches, enable the
feature and call `verify_batch_separate_pairs`. For two or more proofs,
each opening is followed by its carried pair, if present. With `k` carried
pairs the batch checks `m = n + k` equations. Both methods call `verify`
for a single proof.

**Batch verification awaits independent cryptographic review.**
The Soroban contract exposes one `verify_batch` entry point. It calls the
experimental method only when the contract's own
`experimental-recursive-batch` feature is enabled, including in an
all-features build.

For `m` fixed equations with at least one invalid equation, a uniform
field challenge gives a false acceptance bound of `(m - 1) / r`, where
`r` is the scalar-field modulus. With Keccak-256 modelled as a random
oracle, reducing the digest gives a bound of `6 * (m - 1) / 2^256` per
distinct root query, assuming no key or item hash collisions. See the
[encoding and assumptions](DEVIATIONS.md#batch-challenge-encoding).

An error does not say which proof was invalid. To find out, verify the proofs
one by one.

## What the application must check

**Use a trusted key.** Embed it in the contract or store it at deployment.
A caller who supplies the key can choose which circuit the proof satisfies.

**Use ZK for private witnesses.** A non-ZK proof contains witness-dependent
data. Anyone who can read the transaction can see the proof, even when the
witness is a private circuit input. Public inputs remain visible with either
flavour.

**Enforce authorization and replay protection.** Verification alone does
not identify the submitter. Someone else can copy a valid proof, and a prover
can produce different proofs for the same statement. Do not use proof bytes
as a nullifier or a deduplication key.

See [DEVIATIONS.md](./DEVIATIONS.md) for differences from Barretenberg's
Solidity verifier and the tests that cover them.

## License

Licensed under either [MIT](./LICENSE-MIT) or
[Apache License 2.0](./LICENSE-APACHE), at your option.
