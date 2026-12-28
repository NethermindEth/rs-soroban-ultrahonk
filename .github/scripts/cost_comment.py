"""Renders the contract cost comment of a PR.

Usage: cost_comment.py <head.tsv> [<base.tsv>] [--head-failed] [--base-failed]
Each line: circuit, flavour, result, deploy instructions, verify instructions and the
instructions one more proof adds to a batch, tab-separated. The last may be missing, because
the test of an older base branch does not measure it.
Prints the comment on stdout: one table row per circuit, ZK costs in extra columns.
Exits 1 for a failed or incomplete measurement or a cost rise above LIMIT_PCT.
"""

import argparse
from pathlib import Path

MARKER = "<!-- verify-proof-costs -->"
LIMIT_PCT = 5.0
ASK = "If that is intended, say why in the PR."
COLUMNS = ("deploy", "verify", "batch")
NO_COST = "–"


def load(path):
    rows = {}
    with open(path) as f:
        for line in f:
            circuit, flavour, result, deploy, verify, *batch = line.rstrip("\n").split("\t")
            if len(batch) > 1:
                raise ValueError(f"Too many columns for {circuit} {flavour}")
            if (circuit, flavour) in rows:
                raise ValueError(f"Duplicate measurement for {circuit} {flavour}")
            extra = int(batch[0]) if batch else None
            rows[circuit, flavour] = (result, int(deploy), int(verify), extra)
    return rows


def label(key):
    circuit, flavour = key
    return circuit if flavour == "NonZk" else f"{circuit} ({flavour})"


def millions(value):
    return f"{value / 1e6:.2f}M" if value < 1e7 else f"{value / 1e6:.1f}M"


def signed(pct):
    return f"{pct:+.1f}%"


def changes(head, base):
    """Maps (proof, column index) to its % change, for proofs that verify on both sides."""
    out = {}
    for key, (result, *costs) in head.items():
        old = base.get(key)
        if result != "Ok" or not old or old[0] != "Ok":
            continue
        for i, (new, prev) in enumerate(zip(costs, old[1:])):
            if None not in (new, prev) and new != prev:
                out[key, i] = (new - prev) / prev * 100
    return out


def proof_cells(key, head, base, delta):
    if key not in head:
        return [NO_COST] * len(COLUMNS)
    result, *costs = head[key]
    if result != "Ok":
        old = base.get(key)
        return [millions(costs[0]), f"{old[0] if old else '?'} → {result}", NO_COST]
    cells = [NO_COST if cost is None else millions(cost) for cost in costs]
    for i in range(len(costs)):
        if (key, i) in delta:
            cells[i] += f" ({signed(delta[key, i])})"
    return cells


def table(keys, head, base, delta):
    """One row per circuit of `keys`; ZK columns appear when any head proof is ZK."""
    flavours = ("NonZk", "Zk") if any(f == "Zk" for _, f in head) else ("NonZk",)
    zk = len(flavours) - 1
    lines = [
        "| Circuit | Deploy (Δ) | Verify (Δ) | +1 in batch (Δ) |"
        + " ZK deploy (Δ) | ZK verify (Δ) | ZK +1 in batch (Δ) |" * zk
    ]
    lines.append("|---|" + "--:|" * len(COLUMNS) * len(flavours))

    def verify_cost(circuit):
        return (head.get((circuit, "NonZk")) or head[circuit, "Zk"])[2]

    for circuit in sorted({c for c, _ in keys}, key=lambda c: (verify_cost(c), c)):
        cells = [x for f in flavours for x in proof_cells((circuit, f), head, base, delta)]
        lines.append(f"| {circuit} | {' | '.join(cells)} |")
    return lines


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("head", type=Path)
    parser.add_argument("base", nargs="?", type=Path)
    parser.add_argument("--head-failed", action="store_true")
    parser.add_argument("--base-failed", action="store_true")
    args = parser.parse_args()

    head = load(args.head) if args.head.exists() else {}
    base = load(args.base) if args.base and args.base.exists() else {}
    head_failed = args.head_failed or not head
    base_failed = args.base_failed or (args.base is not None and not base)
    lines = [MARKER]
    if head_failed:
        lines += ["**PR measurement failed.** Check the Costs log.", ""]
    if base_failed:
        lines += ["**Base measurement failed.** Check the Costs log.", ""]
    if not head:
        print("\n".join(lines))
        return 1

    failed = [k for k, row in head.items() if row[0] != "Ok"]
    if not base:
        title = "baseline unavailable" if base_failed else "no baseline on the base branch"
        lines += [f"### Contract cost: {title}", ""]
        lines += table(head, head, {}, {})
        print("\n".join(lines))
        return 1 if failed or head_failed or base_failed else 0

    missing = sorted(base.keys() - head.keys())
    if missing:
        lines += ["**Missing PR measurements:** " + ", ".join(map(label, missing)), ""]

    delta = changes(head, base)
    changed = sorted({key for key, _ in delta})
    title = f"Contract cost: {len(changed)} of {len(head)} changed"
    means = []
    for i, column in enumerate(COLUMNS):
        pcts = [pct for (_, j), pct in delta.items() if j == i]
        if pcts:
            means.append(f"{column} {signed(sum(pcts) / len(pcts))}")
    if means:
        title += f" (mean {', '.join(means)})"
    if failed:
        title += f" + {len(failed)} failed"
    lines += [f"### {title}", ""]
    shown = [*changed, *failed]
    if shown:
        lines += table(shown, head, base, delta) + [""]
    over = sorted({key for (key, _), pct in delta.items() if pct > LIMIT_PCT})
    if over:
        noun = "proof" if len(over) == 1 else "proofs"
        lines += [f"{len(over)} {noun} rose more than {LIMIT_PCT:g}%. {ASK}", ""]
    lines += ["<details><summary>All proofs</summary>", ""]
    lines += table(head, head, base, delta) + ["", "</details>"]
    print("\n".join(lines))
    return 1 if failed or over or missing or head_failed or base_failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
