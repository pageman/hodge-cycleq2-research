#!/usr/bin/env python3
"""The relation space among the right-hand-side rows, in exact arithmetic.

The modular computations of this system are unreliable: the ranks over a prime
understate the rational ranks (the rank of A over F_101 is 2316, while the
float elimination reports 2516 with a pivot of 3.6e-05 of the largest entry),
and a relation found modulo a prime need not lift over Q.

The one relation of this system that is verified exactly is the d884 relation
(elimination/exact_relation_d884.json: PASS, 0 failures against all 2516
columns, denominator 259200):

    A_884 - (1/2) A_5295 = sum of 25 free rows.

Its 25 free rows span a 25-dimensional space in which the two right-hand-side
rows 884 and 5295 are proportional with the ratio b_884 / b_5295, which is
why that relation has zero pairing.

This script works in exact rational arithmetic over that span:

  * the span is echeloned over Q and the 122 right-hand-side rows are reduced
    modulo it exactly,
  * the exact rank of the reduced rows is computed; if it is below 122 the
    relation space among the right-hand-side rows is non-trivial, and a vector
    lambda in it with sum_t lambda_t b_t != 0 is the right-hand side of the
    certificate of card 88303bcf,
  * the pairing of every basis vector of that relation space is reported.

    python3 exact_rhs_space.py [span]
"""
import json, sys, time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
T0 = time.time()

def log(*a):
    print("[%6.1fs]" % (time.time() - T0), *a, flush=True)

def sub(a, b, f):
    """a - f*b, as dicts."""
    out = dict(a)
    for c, x in b.items():
        y = out.get(c, Fr(0)) - f * x
        if y:
            out[c] = y
        elif c in out:
            del out[c]
    return out

def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "d884"
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, int(v)))
    rhs_rows = sorted(rhs)
    rowindex = {}
    for i, s in enumerate(d["rows"]):
        rowindex[tuple(int(x) for x in s.split())] = i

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
    # the reduced rows of the ten verified sibling certificates (card
    # 3f8b747a): the raw monomials of their supports with X_0 <= 11 ARE
    # reduced rows of this system, and they are free rows (their right-hand
    # side vanishes), so they enlarge the pool.
    chart_rows = set()
    sib = HERE.parent.parent / "3f8b747a" / "certificates"
    for J in range(10):
        p2 = sib / ("shadow_J%d.json" % J)
        if not p2.exists():
            continue
        sh = json.loads(p2.read_text())
        for e in sh["cert_rows"]:
            x = tuple(int(v) for v in e["exp"])
            if x[0] <= 11 and x in rowindex:
                r2 = rowindex[x]
                if r2 not in rhs:
                    chart_rows.add(r2)
    F = {"d884": d884, "supports": sorted(supports),
         "all": sorted(everything),
         "chart": sorted(everything | chart_rows),
         "chartonly": sorted(chart_rows)}[which]
    log("the span %r has %d free rows" % (which, len(F)))

    # --- exact echelon of the span over Q ---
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

    # --- reduce the right-hand-side rows modulo the span, exactly ---
    red = []
    for t in rhs_rows:
        row = {c: Fr(v) for c, v in byrow[t]}
        for (p, v, cv) in basis:
            f = row.get(p, Fr(0)) / v[p]
            if f:
                row = sub(row, v, f)
        red.append(row)
    log("the %d right-hand-side rows are reduced (exactly)" % len(red))

    # --- the exact rank and the relation space ---
    work = [(red[i], {i: Fr(1)}) for i in range(len(red))]
    pividx = []
    rank = 0
    for col in range(ncols):
        nz = [i for i in range(rank, len(work)) if work[i][0].get(col)]
        if not nz:
            continue
        i = nz[0]
        work[rank], work[i] = work[i], work[rank]
        (row, coeff) = work[rank]
        f = row[col]
        row = {c: x / f for c, x in row.items()}
        coeff = {c: x / f for c, x in coeff.items()}
        work[rank] = (row, coeff)
        for j in range(len(work)):
            if j == rank:
                continue
            (rj, cj) = work[j]
            g = rj.get(col, Fr(0))
            if g:
                work[j] = (sub(rj, row, g), sub(cj, coeff, g))
        pividx.append(rank)
        rank += 1
        if rank == len(work):
            break
    log("the exact rank of the reduced right-hand-side rows is %d" % rank)

    pivset = set(pividx)
    out = []
    for fi in range(len(work)):
        if fi in pivset:
            continue
        row, coeff = work[fi]
        assert not row, "the free row is not zero"
        lam = {rhs_rows[k]: -v for k, v in coeff.items() if v}
        pair = sum(v * Fr(rhs[r]) for r, v in lam.items())
        out.append({"rhs_part": {str(r): str(v) for r, v in lam.items()},
                    "pairing": str(pair)})
        log("relation on rhs rows %s: pairing %s" % (sorted(lam), pair))
    (HERE / ("exact_rhs_space_%s.json" % which)).write_text(json.dumps(out, indent=1))
    log("wrote exact_rhs_space_%s.json" % which)
    return 0

if __name__ == "__main__":
    sys.exit(main())
