# Releasing the UltraHonk verifier

Only `ultrahonk_soroban_verifier` goes to crates.io. For a tag-only release,
skip steps 4 and 5.

1. **Open a release PR.** Bump the version in the
   [manifest](crates/ultrahonk-soroban-verifier/Cargo.toml), refresh
   `Cargo.lock` and date the [changelog](CHANGELOG.md) entry. Check that the
   install example in the [crate README](crates/ultrahonk-soroban-verifier/README.md)
   selects the new version, or the Git tag for a tag-only release. Check the
   [migration guide](MIGRATION.md) and the audit wording in both READMEs. Merge
   once every check is green. The [bb comparison](.github/workflows/bb-negative.yml)
   runs only on pull requests.

2. **Check the merged commit.** Wait for [CI](.github/workflows/ci.yml) and
   [E2E](.github/workflows/e2e.yml) to pass on it, then check it out with a
   clean working tree. Run the remaining steps from there.

3. **Measure on testnet.** This submits transactions and reads the source
   account's secret key, so use a dedicated test account. Run `just setup`
   first. Record the CPU instructions and the fee for each flavour.

   ```bash
   PROOF_FLAVOUR=non_zk MEASURE_COSTS=1 MEASURE_SUBMIT=1 just testnet
   PROOF_FLAVOUR=zk MEASURE_COSTS=1 MEASURE_SUBMIT=1 just testnet
   ```

4. **Do a dry run.**

   ```bash
   cargo publish -p ultrahonk_soroban_verifier --locked --dry-run
   ```

5. **Publish.** A published version cannot be overwritten.

   ```bash
   cargo publish -p ultrahonk_soroban_verifier --locked
   ```

6. **Tag the same commit.**

   ```bash
   version=$(cargo pkgid -p ultrahonk_soroban_verifier | sed 's/.*[#@]//')
   tag="ultrahonk_soroban_verifier-v$version"
   git tag -a "$tag" -m "Release $tag"
   git push origin "refs/tags/$tag"
   ```
