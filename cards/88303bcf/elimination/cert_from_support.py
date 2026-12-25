#!/usr/bin/env python3
"""The certificate, from the exact solution space of a support's subsystem.

The greedy search gives a support S and a relation A_target = sum_j x_j A_j.
The subsystem  A_S^T x = A_target  may have several solutions (when the rows
of S are dependent); the value of the corresponding relation on the right-hand
side is

    b_target - sum_j x_j b_{S_j},

a linear functional on the solution space.  If the support's rows are
dependent, the solution space has a direction along which that value moves,
and one can pick the member whose value is non-zero: the Farkas certificate.

Everything here is exact rational arithmetic.

    python3 cert_from_support.py <tag>
"""
import json
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def reduce_rows(rows, rhsv, ncols, nvars):
    """Fraction-free Gaussian elimination of rows (a list of length nvars)
    with right-hand side rhsv, in place.  Returns the number of pivots."""
    r = 0
    n = len(rows)
    for c in range(nvars):
        if r >= n:
            break
        nz = None
        for i in range(r, n):
            if rows[i][c]:
                nz = i
                break
        if nz is None:
            continue
        if nz != r:
            rows[r], rows[nz] = rows[nz], rows[r]
            rhsv[r], rhsv[nz] = rhsv[nz], rhsv[r]
        pk = rows[r][c]
        ak = rows[r]
        for i in range(r + 1, n):
            if rows[i][c] == 0:
                continue
            g = gcd(rows[i][c], pk)
            a = rows[i][c] // g
            cc = pk // g
            ai = rows[i]
            for j in range(c, nvars):
                if ak[j]:
                    ai[j] = cc * ai[j] - a * ak[j]
            ai[c] = 0
            g2 = 0
            for j in range(c + 1, nvars):
                g2 = gcd(g2, abs(ai[j]))
            if g2 > 1:
                for j in range(c + 1, nvars):
                    ai[j] //= g2
        r += 1
    return r


def main():
    tag = sys.argv[1] if len(sys.argv) > 1 else ""
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, v))
    rhs = {int(r): v for r, v in d["rhs"]}

    null = json.loads((HERE / ("sparse_null_f101%s.json" % tag)).read_text())
    target = int(null["target_row"])
    S = sorted(int(r) for r in null["y"] if int(r) != target)
    m = len(S)
    print("target %d, support %d rows" % (target, m), flush=True)

    N = [[0] * ncols for _ in S]
    for i, r in enumerate(S):
        for c, v in byrow[r]:
            N[i][c] = v
    tgt = [0] * ncols
    for c, v in byrow[target]:
        tgt[c] = v

    # the equations of the subsystem: one per chart column
    rows = [[N[i][c] for i in range(m)] for c in range(ncols)]
    rhsv = list(tgt)
    r = reduce_rows(rows, rhsv, ncols, m)
    print("pivot rows: %d of %d unknowns (%.0fs)" % (r, m, time.time() - t0), flush=True)

    x0 = [Fr(0)] * m
    for i in range(r - 1, -1, -1):
        acc = Fr(rhsv[i])
        for j in range(i + 1, m):
            if rows[i][j]:
                acc -= rows[i][j] * x0[j]
        x0[i] = acc / Fr(rows[i][i])

    free = list(range(r, m))
    basis = []
    for f in free:
        v = [Fr(0)] * m
        v[f] = Fr(1)
        for i in range(r - 1, -1, -1):
            acc = Fr(0)
            for j in range(i + 1, m):
                if rows[i][j]:
                    acc -= rows[i][j] * v[j]
            v[i] = acc / Fr(rows[i][i])
        basis.append(v)

    def bpart(x):
        val = Fr(rhs.get(target, 0))
        for i, rr in enumerate(S):
            val -= x[i] * Fr(rhs.get(rr, 0))
        return val

    print("value on the right-hand side: particular %s, %d free directions"
          % (bpart(x0), len(basis)), flush=True)

    # The relation must hold on EVERY column of the system, not only on the
    # pivot equations the back-substitution used.  This check was missing and
    # it is the difference between a relation of the system and a relation of
    # a subsystem of it.
    bad = 0
    first = []
    for c in range(ncols):
        acc = Fr(0)
        for i in range(m):
            if N[i][c] and x0[i]:
                acc += N[i][c] * x0[i]
        if acc != Fr(tgt[c]):
            bad += 1
            if len(first) < 3:
                first.append((c, acc - Fr(tgt[c])))
    print("columns checked: %d, failures: %d" % (ncols, bad), flush=True)
    for c, v in first:
        print("   column %d: residual %s" % (c, v), flush=True)
    if bad:
        print("the particular relation does NOT hold on the whole system")
        if not basis:
            return 1
    if not basis:
        print("the subsystem has full rank: the relation is unique")
        lam = {target: Fr(1)}
        for i, rr in enumerate(S):
            if x0[i]:
                lam[rr] = -x0[i]
        den = 1
        for vv in lam.values():
            den = den * vv.denominator // gcd(den, vv.denominator)
        out = {"target": target, "support": S,
               "lambda": {str(k): [str(vv.numerator), str(vv.denominator)] for k, vv in lam.items()},
               "denominator": str(den), "value": str(bpart(x0)),
               "seconds": round(time.time() - t0, 1)}
        (HERE / ("certificate%s.json" % tag)).write_text(json.dumps(out, indent=1))
        print("wrote certificate%s.json" % tag, flush=True)
        return 0 if bpart(x0) != 0 else 1

    cands = list(basis)
    for i in range(len(basis)):
        for j in range(i + 1, len(basis)):
            cands.append([basis[i][k] + basis[j][k] for k in range(m)])
    best = None
    for v in cands:
        val = bpart(v)
        if val != 0:
            best = (v, val)
            break
    if best is None:
        print("every tested direction keeps the value zero")
        return 1
    v, val = best
    x = [x0[i] + v[i] for i in range(m)]
    print("FOUND: the value on the right-hand side is %s" % val, flush=True)

    bad = 0
    for c in range(ncols):
        acc = Fr(0)
        for i in range(m):
            if N[i][c] and x[i]:
                acc += N[i][c] * x[i]
        if acc != Fr(tgt[c]):
            bad += 1
    print("columns checked: %d, failures: %d" % (ncols, bad), flush=True)
    if bad:
        print("THE RELATION DOES NOT HOLD")
        return 1

    lam = {target: Fr(1)}
    for i, rr in enumerate(S):
        if x[i]:
            lam[rr] = -x[i]
    den = 1
    for w in lam.values():
        den = den * w.denominator // gcd(den, w.denominator)
    print("lambda has %d non-zero rows; common denominator %d digits"
          % (len(lam), len(str(den))), flush=True)
    print("lambda . b = %s" % bpart(x), flush=True)
    out = {"target": target, "support": S,
           "lambda": {str(k): [str(vv.numerator), str(vv.denominator)] for k, vv in lam.items()},
           "denominator": str(den), "value": str(val),
           "seconds": round(time.time() - t0, 1)}
    (HERE / ("certificate%s.json" % tag)).write_text(json.dumps(out, indent=1))
    print("wrote certificate%s.json" % tag, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
