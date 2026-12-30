"""Writes the stepping part of a product proof from the extracted Lean body.

Usage: gen_steps.py FUNS_LEAN FUNCTION -> prints the tactic lines and a JSON summary.

Each `let` of the body becomes one `refine spec_bind (<lemma> ...) ?_` and one `rintro` that
names the new variable and its facts after the variable. Lean checks every step; this script
only saves typing.
"""
import json
import re
import sys

LET = re.compile(r"^\s*let (\(?[\w, ]+\)?) ← (.*)$")


def body(path, name):
    lines = open(path).read().split("\n")
    start = next(i for i, l in enumerate(lines) if l.startswith(f"def ultrahonk_core.field.mont.{name}"))
    start = next(i for i in range(start, len(lines)) if lines[i].rstrip().endswith(":= do"))
    out = []
    for l in lines[start + 1:]:
        if not l.strip():
            break
        out.append(l)
    return out


def steps(lines, operands, wide):
    """operands: array param -> bound hyp; wide: wide param -> its column hyp, or None."""
    kind = {}
    arrays = {}  # widened array var -> operand param
    info = {"idx": [], "q": [], "o": [], "eq": [], "M": {}, "d": {}, "cast": None, "out": None,
            "cols": [], "carries": [], "kind": kind, "nprod": {}}
    data = []
    tac = []

    def acc(v):
        return (f"h_{v}", f"hX_{v}" if kind[v] == "acc" else f"hb_{v}")

    for l in lines:
        m = LET.match(l)
        if not m:
            if l.strip().startswith("ok") or info["out"] is not None:
                info["out"] = (info["out"] or "") + " " + l.strip()
                continue
            raise SystemExit(f"unexpected line: {l}")
        lhs, rhs = m.group(1), m.group(2).strip()
        if rhs.startswith("ultrahonk_core.field.mont.widen "):
            p = rhs.split()[1]
            arrays[lhs] = p
            tac.append(f"refine spec_bind (widen_spec {p} {operands[p]}) ?_; intro {lhs} hw_{lhs}")
        elif rhs.startswith("Array.index_usize "):
            _, arr, k = rhs.split()
            k = k.replace("#usize", "")
            hw = f"hw_{arr}" if arr in arrays else wide[arr]
            src = arrays.get(arr, arr)
            tac.append(f"refine spec_bind (idx_spec {arr} {k} _ {hw} (by simp)) ?_; "
                       f"rintro {lhs} ⟨hv_{lhs}, hb_{lhs}, h_{lhs}⟩")
            kind[lhs] = "leaf"
            info["idx"].append([lhs, src, int(k)])
        elif rhs.startswith("lift (core.num.U64.wrapping_mul "):
            x, y = rhs[len("lift (core.num.U64.wrapping_mul "):-1].split()
            tac.append(f"refine spec_bind (wmul_spec hb_{x} hb_{y}) ?_; rintro {lhs} ⟨h_{lhs}, hX_{lhs}⟩")
            data.append(f"{x}.val * {y}.val")
            kind[lhs] = "acc"
        elif rhs.startswith("lift (core.num.U64.wrapping_add "):
            x, y = rhs[len("lift (core.num.U64.wrapping_add "):-1].split()
            h, hx = acc(x)
            tac.append(f"refine spec_bind (wadd_spec {h} {hx} hb_{y}) ?_; rintro {lhs} ⟨h_{lhs}, hX_{lhs}⟩")
            if kind[x] == "leaf":
                data.append(f"{x}.val")
            kind[lhs] = "acc"
        elif rhs.startswith("lift (UScalar.cast .U32 "):
            x = rhs[len("lift (UScalar.cast .U32 "):-1]
            tac.append(f"refine spec_bind (cast32_spec {x}) ?_; intro {lhs} hv_{lhs}")
            info["cast"] = [lhs, x]
        elif rhs.startswith("ultrahonk_core.field.mont.mac "):
            a, x, y = rhs.split()[1:]
            h, hx = acc(a)
            tac.append(f"refine spec_bind (mac_acc {h} {hx} hb_{x} hb_{y}) ?_; rintro {lhs} ⟨h_{lhs}, hX_{lhs}⟩")
            info["nprod"][lhs] = info["nprod"].get(a, 0) + 1
            if x not in info["q"]:
                data.append(f"{x}.val * {y}.val")
            kind[lhs] = "acc"
        elif re.fullmatch(r"ultrahonk_core\.field\.mont\.M[1-8]", rhs):
            tac.append(f"refine spec_bind {rhs.rsplit('.', 1)[1]}_spec ?_; rintro {lhs} ⟨hv_{lhs}, hb_{lhs}⟩")
            info["M"][lhs] = int(rhs[-1])
        elif rhs.startswith("ultrahonk_core.field.mont.reduce_column ") or rhs.startswith("ultrahonk_core.field.mont.split "):
            f, t = rhs.split()
            q, c = [s.strip() for s in lhs.strip("()").split(",")]
            h, hx = acc(t)
            lemma = "reduce_spec" if f == "ultrahonk_core.field.mont.reduce_column" else "split_spec"
            tac.append(f"refine spec_bind ({lemma} {t} {h} {hx} (by norm_num)) ?_; "
                       f"rintro ⟨{q}, {c}⟩ ⟨hb_{q}, h_{c}, hb_{c}, e_{c}⟩")
            if kind[t] == "leaf":
                data.append(f"{t}.val")
            info["cols"].append(data)
            info["carries"].append(c)
            data = []
            kind[c] = "carry"
            info["q" if lemma == "reduce_spec" else "o"].append(q)
            info["eq"].append(f"e_{c}")
            info["last"] = c
        elif re.fullmatch(r"\w+ <<< 1#i32", rhs):
            x = rhs.split()[0]
            tac.append(f"refine spec_bind (shl1_spec {x} hb_{x} (by norm_num)) ?_; rintro {lhs} ⟨hv_{lhs}, hb_{lhs}⟩")
            info["d"][lhs] = x
        else:
            raise SystemExit(f"no rule for: {l}")
    return tac, info


def pw(k):
    return f" * 2^{29 * k}" if k else ""


def zsum(terms):
    return "(" + " + ".join(f"({t} : ℤ)" for t in terms) + ")" if terms else "0"


def redc_final(info, s_expr, s_rewrite, top, ht, hs, closer="out_spec"):
    """The closing tactic of a Montgomery reduction: the identity, then `out_spec`."""
    eqs = info["eq"]
    vals = [f"hv_{m}" for m in info["M"]]
    dvals = [f"hv_{d}" for d in info["d"]]
    outs = " + ".join(f"{o}.val{pw(j)}" for j, o in enumerate(info["o"]))
    qs = " + ".join(f"{q}.val{pw(j)}" for j, q in enumerate(info["q"]))
    t = ["simp only [spec_ok]"] if closer == "out_spec" else []
    if vals:
        t.append(f"simp only [{', '.join(vals)}] at {' '.join(eqs)}")
    t.append(f"zify at {' '.join(eqs)}")
    args = [f"({c}.val : ℤ)" for c in info["carries"]] + [f"({q}.val : ℤ)" for q in info["q"]]
    args += [f"({o}.val : ℤ)" for o in info["o"]] + [zsum(col) for col in info["cols"]]
    t.append("have ti := redc_identity " + " ".join(args))
    t.append("  " + " ".join(f"(by linear_combination {e})" for e in eqs))
    t.append(f"have tot : ({outs} + ({top}) * 2^232) * 2^261 = {s_expr} + ({qs}) * r := by")
    if dvals:
        t.append(f"  simp only [{', '.join(dvals)}] at ti; push_cast at ti")
    t.append(f"  rw [{s_rewrite}]")
    t.append("  zify")
    t.append("  linear_combination ti")
    os_ = " ".join(info["o"])
    hos = " ".join(f"hb_{o}" for o in info["o"])
    qb = " ".join(f"hb_{q}" for q in info["q"])
    t.append(f"exact {closer} {os_} {info['cast'][0]} ({top}) _ _ _ {hos} ({ht}) tot (q_lt {qb}) {hs}")
    return t


def value_rewrite(info, param):
    return ", ".join([f"value_eq {param}"] + [f"← hv_{v}" for v, p, k in info["idx"] if p == param])


if __name__ == "__main__":
    path, name = sys.argv[1], sys.argv[2]
    operands = json.loads(sys.argv[3])
    wide = json.loads(sys.argv[4]) if len(sys.argv) > 4 else {}
    tac, info = steps(body(path, name), operands, wide)
    print("\n".join("  " + t for t in tac))
    print(json.dumps(info), file=sys.stderr)
