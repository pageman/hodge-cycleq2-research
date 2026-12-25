#!/usr/bin/env python3
"""The exact certificate of card 88303bcf from the free-row pursuit.

elimination/hunt_float.py expressed the right-hand-side row 884 in the span of
the right-hand-side-free rows with a matching pursuit over the reals: it
converged, with 2334 selected rows and a residual of zero.  Every selected row
carries no right-hand-side value, so

    y = e_884 - sum_z beta_z e_z

annihilates every chart column, and its pairing with the right-hand side is
b_884 = 144 != 0: a Farkas certificate.

The reals only chose the support.  This script decides the coefficients in
exact rational arithmetic: the selected rows are echeloned over Q (each basis
row carries the combination of the selected rows that produces it), the target
row is reduced modulo that basis, and the relation is checked against ALL 2516
columns, exactly.

    python3 exact_certificate_pursuit.py [target]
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
    target = int(sys.argv[1]) if len(sys.argv) > 1 else 884
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, int(v)))
    rowsmono = [tuple(int(x) for x in s.split()) for s in d["rows"]]

    hunt = json.loads((HERE / ("float_hunt_%d.json" % target)).read_text())
    S = hunt["selected"]
    log("target %d (b = %d), pursuit support %d rows, residual nnz %d"
        % (target, rhs[target], len(S), hunt["residual_nnz"]))

    basis = []
    for i, r in enumerate(S):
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
        if i % 250 == 0:
            log("  echelon: %d of %d rows, dimension %d" % (i, len(S), len(basis)))
    log("the support has dimension %d over Q" % len(basis))

    row = {c: Fr(v) for c, v in byrow[target]}
    combo = {}
    for (p, v, cv) in basis:
        f = row.get(p, Fr(0)) / v[p]
        if f:
            row = sub(row, v, f)
            combo = sub(combo, cv, f)
    if row:
        log("the target row does NOT lie in the span of the support (residual %d entries)"
            % len(row))
        return 1
    beta = {S[k]: -v for k, v in combo.items() if v}
    log("the exact relation uses %d free rows" % len(beta))

    bad = 0
    for c in range(ncols):
        s = Fr(0)
        for r, v in beta.items():
            for cc, vv in byrow[r]:
                if cc == c:
                    s += vv * v
        want = Fr(0)
        for cc, vv in byrow[target]:
            if cc == c:
                want += vv
        if s != want:
            bad += 1
    log("columns not satisfied: %d" % bad)
    if bad:
        log("FAIL")
        return 1
    log("the pairing with the right-hand side: %d" % rhs[target])

    den = 1
    for v in beta.values():
        den = den * v.denominator // gcd(den, v.denominator)
    scaled = {r: int(v * den) for r, v in beta.items()}
    out = {
        "verdict": "PASS",
        "rows": {str(target): den},
        "row_monomials": {str(target): list(rowsmono[target])},
        "free_rows": {str(r): scaled[r] for r in sorted(scaled)},
        "denominator": den,
        "y_dot_b": str(rhs[target]),
        "y_dot_b_scaled": int(rhs[target] * den),
        "support_size": len(scaled) + 1,
        "target_row": target,
        "seconds": round(time.time() - T0, 1),
    }
    (HERE / ("certificate_pursuit_%d.json" % target)).write_text(json.dumps(out, indent=1))
    log("wrote certificate_pursuit_%d.json" % target)
    return 0

if __name__ == "__main__":
    sys.exit(main())
