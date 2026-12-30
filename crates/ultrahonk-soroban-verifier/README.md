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

## Build the contract

Build the verifier and its `ultrahonk-core` dependency at `opt-level = 2`, as
this repository does. Cargo reads profiles only from the workspace root's
`Cargo.toml`.

```toml
[profile.release.package.ultrahonk_soroban_verifier]
opt-level = 2

[profile.release.package.ultrahonk-core]
opt-level = 2
```

Enable bulk memory through `CARGO_BUILD_RUSTFLAGS`. Without it the contract
works, but a proof costs about 4 to 5% more CPU instructions (measured at
`opt-level = 3`). Do not set the flag in `.cargo/config.toml`, because Cargo
then ignores the flag with which the Stellar CLI removes local paths from the
Wasm.

```sh
CARGO_BUILD_RUSTFLAGS="-Ctarget-feature=+bulk-memory" stellar contract build
```

With these settings, this repository's verifier contract is 107,440 bytes after
`stellar contract build`, which optimises the Wasm by default in Stellar CLI
30.0.1. The network limit is 131,072 bytes. At
`opt-level = 3` for both crates, the contract is 113,157 bytes, and a proof
costs the same to within 0.02%. At `opt-level = "s"` for both crates, the
contract is 73,363 bytes, and a proof costs 2.7 to 4.7% more CPU instructions.

At `opt-level = 2`, `verify` uses 65,024 bytes (63.5 KiB) of Wasm stack, by a
static count of the stack frames in the contract Wasm. With a 64 KiB stack the
contract passes every test proof, and with 63 KiB it aborts. A contract with a
stack below 64 KiB therefore traps. The linker's default stack is 1 MiB. This
repository's verifier contract sets 128 KiB.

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

A contract can return `VkLoadError` (9101–9103) and `VerifyError` (9201–9211)
directly. Both are `#[contracterror]` enums. Reserve those codes when defining
your own errors.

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
