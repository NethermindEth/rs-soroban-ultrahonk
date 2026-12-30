# Releasing the UltraHonk verifier

Two crates go to crates.io: `ultrahonk-core`, then `ultrahonk_soroban_verifier`,
which depends on it. Publish the core first. For a tag-only release, skip
steps 5 and 6.

1. **Open a release PR.** Bump the version in the verifier's
   [manifest](crates/ultrahonk-soroban-verifier/Cargo.toml). If the core
   changed since its last release, bump the version in the core's
   [manifest](crates/ultrahonk-core/Cargo.toml) and in the verifier's
   `ultrahonk-core` dependency. Refresh `Cargo.lock` and `formal/Cargo.lock`,
   and date the [changelog](CHANGELOG.md) entry. Check that the
   install example in the [crate README](crates/ultrahonk-soroban-verifier/README.md)
   selects the new version, or the Git tag for a tag-only release. Check the
   [migration guide](MIGRATION.md) and the audit wording in both READMEs. Merge
   once every check is green. The [bb comparison](.github/workflows/bb-negative.yml)
   runs only on pull requests.

2. **Check the merged commit.** Wait for [CI](.github/workflows/ci.yml) and
   [E2E](.github/workflows/e2e.yml) to pass on it, then check it out with a
   clean working tree. Run the remaining steps from there, in one shell.

   If its files differ from the last pull request commit that passed the bb
   comparison, run the comparison again. The summary must say `1 passed`.

   ```bash
   eval "$(bash scripts/install_toolchain.sh env bb)"
   PATH="$(dirname "$BB"):$PATH" cargo test -p ultrahonk_soroban_verifier --locked \
     --test it bb_negative::bb_rejects_every_case -- --ignored --exact
   ```

3. **Check that the tag is free.** Both `git` commands must succeed and print
   nothing.

   ```bash
   version=$(cargo pkgid -p ultrahonk_soroban_verifier | sed 's/.*[#@]//')
   tag="ultrahonk_soroban_verifier-v$version"
   git tag --list "$tag"
   git ls-remote --tags origin "refs/tags/$tag"
   ```

4. **Measure on testnet.** This submits transactions and reads the source
   account's secret key, so use a dedicated test account. Run `just setup`
   first. Record the CPU instructions and the fee for each flavour.

   ```bash
   PROOF_FLAVOUR=non_zk MEASURE_COSTS=1 MEASURE_SUBMIT=1 just testnet
   PROOF_FLAVOUR=zk MEASURE_COSTS=1 MEASURE_SUBMIT=1 just testnet
   ```

5. **Do a dry run.** Cargo builds the packaged verifier against the packaged
   core, so the dry run works before the core is on crates.io.

   ```bash
   cargo publish -p ultrahonk-core -p ultrahonk_soroban_verifier --locked --dry-run
   ```

6. **Publish the core, then the verifier.** A published version cannot be
   overwritten. Skip the core if its version is already on crates.io.

   ```bash
   cargo publish -p ultrahonk-core --locked
   cargo publish -p ultrahonk_soroban_verifier --locked
   ```

7. **Tag the same commit.**

   ```bash
   git tag -a "$tag" -m "Release $tag" &&
     git push origin "refs/tags/$tag"
   ```
