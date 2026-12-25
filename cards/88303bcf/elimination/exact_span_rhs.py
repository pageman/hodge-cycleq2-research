#!/usr/bin/env python3
"""Do the right-hand-side rows fall inside a span of free rows?  Exactly.

A certificate of card 88303bcf is a left null vector y of the reduced chart
system with y . b != 0.  If a right-hand-side row t lies in the span of the
right-hand-side-free rows F, then

    y = e_t - sum_z beta_z e_z

annihilates every chart column (the free rows carry no right-hand-side value,
so the pairing is b_t != 0).  The support is one right-hand-side row plus the
free rows of F.

Everything here is exact rational arithmetic.  The modular searches of this
card are unreliable: the ranks over a prime understate the rational ranks, and
relations found modulo a prime need not lift.

Spans tested:
  d884      the 25 free rows of the d884 relation
  supports  the union of the supports collected by collect_supports.py
  all       every free row that occurs in a relation found so far

    python3 exact_span_rhs.py [span]
"""
import json, sys, time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
T0 = time.time()

def log(*a):
    print("[%6.1fs]" % (time.time() - T0), *a, flush=True)

def sub(a, b, f):
    out = dict(a)
    for c, x in b.items():
        y = out.get(c, Fr(0)) - f * x
        if y:
            out[c] = y
        elif c in out:
            del out[c]
    return out

def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)

def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "supports"
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, int(v)))
    rowsmono = [tuple(int(x) for x in s.split()) for s in d["rows"]]
    rhs_rows = sorted(rhs)

    rel = json.loads((HERE / "exact_relation_d884.json").read_text())
    sup = rel["support"]
    sol = [Fr(v) for v in rel["solution"]]
    d884 = [sup[i] for i in range(len(sup)) if sol[i] and sup[i] not in rhs]
    supp = json.loads((HERE / "supports.json").read_text())
    supports = set()
    for v in supp.values():
        supports |= {int(x) for x in v}
    everything = set(d884) | supports
    for p in sorted(HERE.glob("sparse_null_f101_*.json")):
        j = json.loads(p.read_text())
        tgt = int(j.get("target_row", -1))
        everything |= {int(r) for r in j.get("support", [])
                       if int(r) != tgt and int(r) not in rhs}
    F = {"d884": d884, "supports": sorted(supports),
         "all": sorted(everything)}[which]
    log("span %r: %d free rows" % (which, len(F)))

    basis = []
    for i, r in enumerate(F):
        row = {c: Fr(v) for c, v in byrow[r]}
        combo = {i: Fr(1)}
        for (p, v, cv) in basis:
            f = row.get(p, Fr(0)) / v[p]
            if f:
                row = sub(row, v, f)
                combo = sub(combo, cv, f)
        if row:
            p = min(row)
            f = row[p]
            row = {c: x / f for c, x in row.items()}
            combo = {c: x / f for c, x in combo.items()}
            basis.append((p, row, combo))
    log("the span has dimension %d over Q" % len(basis))

    hits = []
    for t in rhs_rows:
        row = {c: Fr(v) for c, v in byrow[t]}
        combo = {}
        for (p, v, cv) in basis:
            f = row.get(p, Fr(0)) / v[p]
            if f:
                row = sub(row, v, f)
                combo = sub(combo, cv, f)
        if not row:
            hits.append((t, combo))
    log("right-hand-side rows inside the span: %s"
        % [(t, rhs[t], len([k for k, v in c.items() if v])) for t, c in hits])
    if not hits:
        return 0

    t, combo = hits[0]
    beta = {F[k]: -v for k, v in combo.items() if v}
    log("the certificate: e_%d - sum over %d free rows; pairing %s"
        % (t, len(beta), rhs[t]))

    bad = 0
    for c in range(ncols):
        s = Fr(0)
        for r, v in beta.items():
            for cc, vv in byrow[r]:
                if cc == c:
                    s += vv * v
        want = Fr(0)
        for cc, vv in byrow[t]:
            if cc == c:
                want += vv
        if s != want:
            bad += 1
    log("columns not satisfied: %d" % bad)
    if bad:
        log("FAIL")
        return 1
    den = 1
    for v in beta.values():
        den = den * v.denominator // gcd(den, v.denominator)
    scaled = {r: int(v * den) for r, v in beta.items()}
    out = {
        "verdict": "PASS",
        "rows": {str(t): den},
        "row_monomials": {str(t): list(rowsmono[t])},
        "free_rows": {str(r): scaled[r] for r in sorted(scaled)},
        "denominator": den,
        "y_dot_b": str(rhs[t]),
        "y_dot_b_scaled": int(rhs[t] * den),
        "support_size": len(scaled) + 1,
        "span": which,
        "seconds": round(time.time() - T0, 1),
    }
    (HERE / ("certificate_span_%s.json" % which)).write_text(json.dumps(out, indent=1))
    log("wrote certificate_span_%s.json" % which)
    return 0

if __name__ == "__main__":
    sys.exit(main())
