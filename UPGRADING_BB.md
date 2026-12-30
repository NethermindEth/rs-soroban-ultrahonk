# Moving to a new bb version

1. Pin the new version in [`toolchain`](toolchain). Rebuild the fixtures and
   their reference values with `just build-circuits`.
2. Compare `honk_contract.hpp` and `honk_zk_contract.hpp` between the two
   versions. Port each change into `crates/ultrahonk-soroban-verifier`,
   constants included. Port a change to the field, relations, sumcheck or
   ZK consistency check into `crates/ultrahonk-core`. A function goes into the Rust function whose
   `// bb v6.1.0:` line names it. A constant goes into `src/types.rs`.
3. Check that the transcript absorbs the same values as bb, in the same order
   and encoding. A changed order is a soundness bug even when every test passes.
4. Check every row of
   [`DEVIATIONS.md`](crates/ultrahonk-soroban-verifier/DEVIATIONS.md) again.
5. Run `cargo test -p ultrahonk_soroban_verifier --locked`. The stage tests
   compare each value with bb's reference values.
6. Update references to the current version in the documentation and source
   comments. Keep historical version numbers in audit and release records.
