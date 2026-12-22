# Releasing the UltraHonk verifier

Only `ultrahonk_soroban_verifier` goes to crates.io. The three contracts and
`ultrahonk-test-utils` are private workspace packages. A Git tag and a registry
upload are separate release decisions. For a tag-only release, skip the upload
and registry checks and tag the commit that passed the release checks.

Run the commands below from the repository root in the same Bash session.
The testnet check submits transactions. Only the command under **Upload to
crates.io** publishes the crate.

## Prepare the release commit

Update the version in the [verifier manifest](crates/ultrahonk-soroban-verifier/Cargo.toml)
and refresh `Cargo.lock`. Check the [changelog](CHANGELOG.md), [migration
guide](MIGRATION.md) and both READMEs against the release. Date the changelog
entry and check that the crate's installation example selects the intended
version, including any prerelease suffix.

For the 0.2 line, check the [toolchain pins](toolchain) for Noir 1.0.0 and
Barretenberg 6.1.0. The release supports `UltraKeccakFlavor` and
`UltraKeccakZKFlavor`, including recursive proofs. Check that both READMEs
distinguish these changes from the [OpenZeppelin audit](audits/README.md)
of the 0.1 code. Verify the report checksum using the audit record.

Have the release changes reviewed and committed before the final checks.
Start with a clean checkout. Use the manifest to derive the archive name
and tag so the commands work for a prerelease as well as a stable version.

```bash
crate=ultrahonk_soroban_verifier
metadata=$(cargo metadata --locked --format-version 1 --no-deps)
version=$(jq -er --arg name "$crate" '.packages[] | select(.name == $name) | .version' <<< "$metadata")
target=$(jq -er '.target_directory' <<< "$metadata")
archive="$target/package/$crate-$version.crate"
tag="$crate-v$version"
revision=$(git rev-parse HEAD)
git status --short
printf 'Release %s at %s\n' "$tag" "$revision"
git tag --list "$tag"
```

Confirm the version matches the planned release. Stop if the working tree
has changes or the tag already exists. If the commit changes, repeat the
checks on the new revision.

## Check the release

Use the [local setup](README.md) with Stellar CLI 30.0.1, `jq` and
cargo-deny 0.20.2. Install cargo-deny with
`cargo install cargo-deny --version 0.20.2 --locked`. The circuit build
installs the pinned Nargo, bb and Foundry tools.

Check [CI](.github/workflows/ci.yml) on the release commit, including the
Rust 1.92.0 minimum version job. It packages the verifier, compiles its tests
and builds the wrapper for `wasm32v1-none`. Review dependency policy changes
against `deny.toml`, including version-specific license exceptions.

```bash
cargo fmt --all -- --check
cargo deny --locked --all-features check
./circuits/scripts/build_all.sh
git status --porcelain -- 'circuits/*/fixtures/*' circuits/recursive/Prover.toml
cargo test --workspace --locked
cargo test -p "$crate" --locked --all-features
cargo test -p rs-soroban-ultrahonk --locked --features zk
cargo test -p tornado_classic_contracts --locked --features testutils
RUSTDOCFLAGS="-D warnings" cargo doc -p "$crate" --locked --all-features --no-deps
```

The fixture check should print nothing. Investigate any change before
proceeding. Check both [localnet runs](.github/workflows/e2e.yml) for the
release revision. The [bb comparison](.github/workflows/bb-negative.yml)
runs on pull requests only. If the release commit differs from the tested
commit, repeat the comparison with the pinned bb in a subshell.

```bash
(
  set -eo pipefail
  tool_env=$(bash scripts/install_toolchain.sh env bb)
  eval "$tool_env"
  export PATH="$(dirname "$BB"):$PATH"
  log=$(mktemp)
  trap 'rm -f "$log"' EXIT
  cargo test -p "$crate" --locked --test it \
    bb_negative::bb_rejects_every_case -- --ignored --exact | tee "$log"
  grep -q '^test result: ok\. 1 passed;' "$log"
)
```

Cargo can exit successfully when the filter matches no tests. The final
check requires the test summary to report exactly one pass.

The library has no Cargo features. The `zk` feature belongs to the wrapper,
so packaging the library with `--all-features` alone does not exercise a ZK
deployment. Build both wrapper configurations.

```bash
stellar contract build --package rs-soroban-ultrahonk --locked
stellar contract build --package rs-soroban-ultrahonk --locked --features zk
```

### Measure on testnet

Use a dedicated test account. The measurement script reads the source
account secret. Each run deploys a contract, submits a proof and sends a
second verification transaction to measure the actual fee. Record the
revision, flavour, CPU instructions, memory and fee for each run.

```bash
PROOF_FLAVOUR=non_zk MEASURE_COSTS=1 MEASURE_SUBMIT=1 just testnet
PROOF_FLAVOUR=zk MEASURE_COSTS=1 MEASURE_SUBMIT=1 just testnet
```

## Inspect the package

```bash
cargo package -p "$crate" --locked
cargo package -p "$crate" --locked --all-features
tar -tzf "$archive"
tar -xOf "$archive" "$crate-$version/Cargo.toml"
git status --short
```

Both builds should verify the extracted package. Check the source, README,
`LICENSE-MIT`, `LICENSE-APACHE`, retained copyright notices and `DEVIATIONS.md`.
Exclude credentials, generated proofs, build output and unrelated contracts.
Keep applicable third-party notices when distributing bundled dependencies.

The [verifier manifest](crates/ultrahonk-soroban-verifier/Cargo.toml)
uses `ultrahonk-test-utils` as a path-only development dependency. The
normalized manifest in the archive should omit it and list `soroban-sdk`
with a registry version. Run the tests from the checkout because they need
the private helper and committed fixtures.

## Prepare a registry upload

For a tag-only release, go directly to [Tag the checked commit](#tag-the-checked-commit).

Confirm the team approved publication, your account owns the
[crate](https://crates.io/crates/ultrahonk_soroban_verifier) and the version
is unused. Check your verified email and token permissions. If needed, run
`cargo login --registry crates-io` interactively. Keep tokens out of the
repository and shell history.

```bash
cargo publish -p "$crate" --registry crates-io --locked --dry-run
cargo publish -p "$crate" --registry crates-io --locked --dry-run --all-features
```

Both dry runs must succeed. They do not establish upload permissions.
Recheck the package name, version and revision before uploading. A published
version cannot be overwritten.

## Upload to crates.io

Run this manually only for an approved registry release, from the clean
checkout at `$revision`.

```bash
cargo publish -p "$crate" --registry crates-io --locked
```

Confirm the version on crates.io and inspect the corresponding
[docs.rs build](https://docs.rs/ultrahonk_soroban_verifier/versions).
In a fresh consumer project, depend on the exact published version
(`=$version`, substituting the value of `$version`) and Soroban SDK 30. Run `cargo check` and build a consumer contract for `wasm32v1-none`.

```bash
cargo owner --list "$crate" --registry crates-io
```

Repository ownership does not grant registry ownership. If the team needs
access, an authorized individual owner on that team can add it with
`cargo owner --add github:NethermindEth:TEAM_SLUG "$crate" --registry crates-io`
after replacing `TEAM_SLUG` with the approved team.

## Tag the checked commit

For a registry release, wait for the upload to succeed. For a tag-only
release, use the same reviewed revision and version from the package checks.
Confirm the tag is unused on the remote and tag the recorded commit explicitly.

```bash
git ls-remote --tags origin "refs/tags/$tag"
```

A successful lookup with no output means the tag is available. Once the
release is approved, create and push that tag.

```bash
git tag -a "$tag" "$revision" -m "Release $crate $version"
git push origin "refs/tags/$tag"
```

## Official references

- [Publishing on crates.io](https://doc.rust-lang.org/cargo/reference/publishing.html)
- [Cargo package](https://doc.rust-lang.org/cargo/commands/cargo-package.html)
- [Cargo publish and dry-run options](https://doc.rust-lang.org/cargo/commands/cargo-publish.html)
- [Dependency rules](https://doc.rust-lang.org/cargo/reference/specifying-dependencies.html)
- [docs.rs build configuration](https://docs.rs/about/metadata)
