"""Renders the contract cost comment of a PR.

Usage: cost_comment.py <head.tsv> [<base.tsv>]
Each line: circuit, flavour, result, deploy instructions, verify instructions, tab-separated.
Prints the comment on stdout. Exits 1 when a proof fails or a cost rises more than LIMIT_PCT.
"""

import sys

MARKER = "<!-- verify-proof-costs -->"
LIMIT_PCT = 5.0
ASK = "If that is intended, say why in the PR."
COLUMNS = ("deploy", "verify")


def load(path):
    rows = {}
    with open(path) as f:
        for line in f:
            circuit, flavour, result, deploy, verify = line.rstrip("\n").split("\t")
            rows[circuit, flavour] = (result, int(deploy), int(verify))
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
            if new != prev:
                out[key, i] = (new - prev) / prev * 100
    return out


def table(keys, head, base, delta):
    lines = ["| Proof | Deploy (Δ) | Verify (Δ) |", "|---|--:|--:|"]
    for key in sorted(keys, key=lambda k: head[k][2]):
        result, *costs = head[key]
        if result != "Ok":
            old = base.get(key)
            cells = [millions(costs[0]), f"{old[0] if old else '?'} → {result}"]
        else:
            cells = [millions(cost) for cost in costs]
            for i in range(len(costs)):
                if (key, i) in delta:
                    cells[i] += f" ({signed(delta[key, i])})"
        lines.append(f"| {label(key)} | {' | '.join(cells)} |")
    return lines


def main():
    head = load(sys.argv[1])
    base = load(sys.argv[2]) if len(sys.argv) > 2 else None
    failed = [k for k, row in head.items() if row[0] != "Ok"]
    lines = [MARKER]
    if base is None:
        lines += ["### Contract cost: no baseline on the base branch", ""]
        lines += table(head, head, {}, {})
        print("\n".join(lines))
        return 1 if failed else 0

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
    return 1 if failed or over else 0


sys.exit(main())
