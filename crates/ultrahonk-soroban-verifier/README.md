# UltraHonk Soroban Verifier

This Rust library verifies Noir UltraHonk proofs on BN254 in Soroban contracts.
The repository pins [Noir 1.0.0 and Barretenberg 6.1.0](../../toolchain).
The verifier accepts Keccak transcripts for two proof flavours.

| Proof flavour | bb target | Rust argument | Hides the witness |
| --- | --- | --- | --- |
| `UltraKeccakFlavor` | `evm-no-zk` | `Flavour::NonZk` | No |
| `UltraKeccakZKFlavor` | `evm` | `Flavour::Zk` | Yes |

Both flavours support recursive proofs. When a circuit verifies another proof,
the outer proof carries a pair of points. The verifier folds them into the
final pairing check. It does not support Mega, rollup IPA or Poseidon2
transcripts for the proof you pass to `verify`.

OpenZeppelin audited the 0.1 code at
[`661db07`](https://github.com/NethermindEth/rs-soroban-ultrahonk/tree/661db07200f890b1bd9a7349ed787c70a706dd12).
**The Barretenberg 6.1 port, ZK verification and the recursive pairing-point
fold have not been audited by OpenZeppelin.**

## Add the library to a contract

This example uses the 0.2 API from a repository checkout. The published
0.1.1 crate has a different constructor and proof format. Adjust the path
relative to your contract's `Cargo.toml`.

```toml
[dependencies]
ultrahonk_soroban_verifier = { path = "../rs-soroban-ultrahonk/crates/ultrahonk-soroban-verifier" }
soroban-sdk = { version = "30.0.0", default-features = false }
```

The library is `no_std` and includes both flavours without Cargo features.
The [example contract](../../contracts/rs-soroban-ultrahonk) has its own
`zk` feature that allows a deployer to choose ZK proofs. Contracts built
with this SDK require Stellar protocol 30 or newer.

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

## Building and testing from the repository

The minimum supported Rust version (MSRV) is **1.92.0**, declared as
`rust-version = "1.92"` in the manifest. CI checks the extracted crate on
Rust 1.92.0 and builds the Soroban contract that embeds it for
`wasm32v1-none`. These checks use the committed dependency lockfile;
dependency updates must continue to pass them. The other CI jobs use stable Rust.

Install the `wasm32v1-none` target and Stellar CLI 30.0.1, then build the example
contract that embeds the verifier. From the repository root:

```bash
rustup target add wasm32v1-none
stellar contract build --package rs-soroban-ultrahonk
```

Run the verifier tests from the repository root. They read the committed
fixtures and use the private `ultrahonk-test-utils` crate. Neither ships
in the package. You only need the proving tools to [rebuild the fixtures](../../circuits/README.md).

```bash
cargo test -p ultrahonk_soroban_verifier --locked
```

## Audit report

The [OpenZeppelin report](../../audits/2026-09-18-openzeppelin-ultrahonk-verifier-audit.pdf)
records five low-severity findings and six notes. All eleven were resolved
by [`15703c1`](https://github.com/NethermindEth/rs-soroban-ultrahonk/commit/15703c16a8ec69df27f9e14a9069b3f8d9896f5b).
The [audit record](../../audits/README.md) lists the scope, dates and checksum.

## Publishing

Maintainers should follow the repository's
[publishing guide](../../PUBLISHING.md).

## References

- [Barretenberg](https://github.com/AztecProtocol/aztec-packages)
- [Noir](https://noir-lang.org/)
- [Nargo](https://github.com/noir-lang/noir#nargo)

## License

Licensed under either
[MIT](./LICENSE-MIT)
or [Apache License 2.0](./LICENSE-APACHE),
at your option (`MIT OR Apache-2.0`). Both license texts are included in the
crate archive. Retain the existing copyright notices in `LICENSE-MIT` when
redistributing the code. Dependencies retain their own licenses and notice
requirements.
