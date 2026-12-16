"""Renders the verify_proof cost comment of a PR.

Usage: cost_comment.py <head.tsv> [<base.tsv>]
Each line: circuit, flavour, result, instructions, tab-separated.
Prints the comment on stdout. Exits 1 when a proof fails or rises more than LIMIT_PCT.
"""

import sys

MARKER = "<!-- verify-proof-costs -->"
LIMIT_PCT = 5.0
ASK = "If that is intended, say why in the PR."


def load(path):
    rows = {}
    with open(path) as f:
        for line in f:
            circuit, flavour, result, instructions = line.rstrip("\n").split("\t")
            rows[circuit, flavour] = (result, int(instructions))
    return rows


def label(key):
    circuit, flavour = key
    return circuit if flavour == "NonZk" else f"{circuit} ({flavour})"


def millions(value):
    return f"{value / 1e6:.1f}M"


def signed(pct):
    return f"{pct:+.1f}%"


def table(keys, head, base):
    lines = ["| Proof | Instructions (Δ) |", "|---|--:|"]
    for key in sorted(keys, key=lambda k: head[k][1]):
        result, cost = head[key]
        old = base.get(key)
        if result != "Ok":
            cell = f"{old[0] if old else '?'} → {result}"
        elif old and old[0] == "Ok" and old[1] != cost:
            cell = f"{millions(cost)} ({signed((cost - old[1]) / old[1] * 100)})"
        else:
            cell = millions(cost)
        lines.append(f"| {label(key)} | {cell} |")
    return lines


def main():
    head = load(sys.argv[1])
    base = load(sys.argv[2]) if len(sys.argv) > 2 else None
    failed = [k for k, (result, _) in head.items() if result != "Ok"]
    lines = [MARKER]
    if base is None:
        lines += ["### verify_proof cost: no baseline on the base branch", ""]
        lines += table(head, head, {})
        print("\n".join(lines))
        return 1 if failed else 0

    changes = {
        k: (cost - base[k][1]) / base[k][1] * 100
        for k, (result, cost) in head.items()
        if result == "Ok" and k in base and base[k][0] == "Ok" and cost != base[k][1]
    }
    over = [k for k, pct in changes.items() if pct > LIMIT_PCT]
    title = f"verify_proof cost: {len(changes)} of {len(head)} changed"
    if changes:
        title += f" (mean {signed(sum(changes.values()) / len(changes))})"
    if failed:
        title += f" + {len(failed)} failed"
    lines += [f"### {title}", ""]
    shown = [*changes, *failed]
    if shown:
        lines += table(shown, head, base) + [""]
    if over:
        noun = "proof" if len(over) == 1 else "proofs"
        lines += [f"{len(over)} {noun} rose more than {LIMIT_PCT:g}%. {ASK}", ""]
    lines += ["<details><summary>All proofs</summary>", ""]
    lines += table(head, head, base) + ["", "</details>"]
    print("\n".join(lines))
    return 1 if failed or over else 0


sys.exit(main())
