# Audits

## OpenZeppelin review of the 0.1 verifier

The report covers the verifier crate, the verifier and identity contracts, and
eight Noir circuits at `661db07` (9 June 2026). It confirms the fixes at `15703c1`
(11 September 2026), first released in
[0.1.0](https://github.com/NethermindEth/rs-soroban-ultrahonk/tree/ultrahonk_soroban_verifier-v0.1.0).

Everything after that is outside the audit: the 0.1.1 fixes, the Barretenberg 6.1
port, ZK verification and the recursive pairing-point fold. So is the mixer contract.

| Field | Value |
| --- | --- |
| Report | [OpenZeppelin UltraHonk Verifier Audit](2026-09-18-openzeppelin-ultrahonk-verifier-audit.pdf) |
| Auditor | OpenZeppelin |
| Engagement | 10 August 2026 to 28 August 2026 |
| Report date | 18 September 2026 |
| Audited commit | [`661db07200f890b1bd9a7349ed787c70a706dd12`](https://github.com/NethermindEth/rs-soroban-ultrahonk/tree/661db07200f890b1bd9a7349ed787c70a706dd12) |
| Fixes present from | [`15703c16a8ec69df27f9e14a9069b3f8d9896f5b`](https://github.com/NethermindEth/rs-soroban-ultrahonk/commit/15703c16a8ec69df27f9e14a9069b3f8d9896f5b) |
| Findings | 5 Low, 6 Notes; no Critical, High or Medium; all 11 resolved |
| SHA-256 | `8b5d491fe4d6f0958a797fccffee12b7a91977c9ab94fe85606f6550bf14c8d8` |

Verify the committed report with:

```bash
shasum -a 256 -c <<< "8b5d491fe4d6f0958a797fccffee12b7a91977c9ab94fe85606f6550bf14c8d8  audits/2026-09-18-openzeppelin-ultrahonk-verifier-audit.pdf"
```

## Internal reviews of the 0.1 verifier

The 0.1 verifier was reviewed line by line against Barretenberg 0.82.2, the version it was ported
from, on 28 May 2026, and against its target, Barretenberg 0.87.0, on 4 September 2026. The second
review found no soundness or completeness difference from bb. The record lists two fixes: the
public-input offset is read from the verification key, and the Shplemini MSM merges each shifted
commitment into its unshifted one, as bb's `remove_repeated_commitments` does.

The full record, with the accepted proof language that follows the audit findings L-01, L-02 and
N-05, is
[`VERIFIER_PROVENANCE.md` in release 0.1.1](https://github.com/NethermindEth/rs-soroban-ultrahonk/blob/ultrahonk_soroban_verifier-v0.1.1/crates/ultrahonk-soroban-verifier/VERIFIER_PROVENANCE.md).
Later versions follow the Barretenberg release named at the top of
[`DEVIATIONS.md`](../crates/ultrahonk-soroban-verifier/DEVIATIONS.md), which lists where they
differ from bb.
