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
ultrahonk_soroban_verifier = "0.2.0-rc.1"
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

The helper maps errors to strings for illustration. A contract can return
`VkLoadError` (9101–9103) and `VerifyError` (9201–9211) directly. Both are
`#[contracterror]` enums. Reserve those codes when defining your own errors.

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

## Development

The tests run from the repository, not from the published crate. See
[Tests](../../README.md#tests) in the repository README.

## License

Licensed under either [MIT](./LICENSE-MIT) or
[Apache License 2.0](./LICENSE-APACHE), at your option.
