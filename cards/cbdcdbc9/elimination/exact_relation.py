#!/usr/bin/env python3
"""Exact rational test: is the target row in the span of a given support?

The mod-p greedy produced a relation modulo 101 expressing the target row in
the span of 429 other rows.  A relation modulo p does not lift to a relation
over Q, and the difference is exactly what this script decides.

The 429 equations of the square subsystem are the pivot equations of an
elimination over F101, so the 429 x 429 matrix they give is nonsingular
modulo 101 and hence nonsingular over Q: the rational solution of the
subsystem is unique, and the answer is decided by checking that solution
against all 7143 equations in exact arithmetic.  Either outcome is
conclusive:

  PASS   the target row is a rational combination of the support rows;
  FAIL   it is not, and the modular relation was a modular artefact.

The elimination is fraction-free with content removal (each row is divided by
the gcd of its entries), so it is exact and the integers stay manageable.
"""
import json, sys, time
from fractions import Fraction as Fr
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
P = 101


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def solve_exact(M, rhs):
    """Solve M x = rhs over Q, exactly, fraction-free with content removal."""
    n = len(M)
    A = [row[:] for row in M]
    b = list(rhs)
    for k in range(n):
        piv = None
        for i in range(k, n):
            if A[i][k]:
                piv = i
                break
        if piv is None:
            raise ZeroDivisionError("singular at column %d" % k)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            b[k], b[piv] = b[piv], b[k]
        pk = A[k][k]
        ak = A[k]
        for i in range(k + 1, n):
            if A[i][k] == 0:
                continue
            g = gcd(A[i][k], pk)
            a = A[i][k] // g
            c = pk // g
            ai = A[i]
            for j in range(k, n):
                ai[j] = c * ai[j] - a * ak[j]
            ai[k] = 0
            b[i] = c * b[i] - a * b[k]
            g2 = abs(b[i])
            for j in range(k + 1, n):
                g2 = gcd(g2, ai[j])
            if g2 > 1:
                for j in range(k + 1, n):
                    ai[j] //= g2
                b[i] //= g2
        g3 = abs(A[k][k])
        for j in range(k + 1, n):
            g3 = gcd(g3, A[k][j])
        g3 = gcd(g3, abs(b[k]))
        if g3 > 1:
            for j in range(k, n):
                A[k][j] //= g3
            b[k] //= g3
    x = [Fr(0)] * n
    for i in range(n - 1, -1, -1):
        s = Fr(b[i])
        for j in range(i + 1, n):
            if A[i][j] and x[j]:
                s -= A[i][j] * x[j]
        x[i] = s / A[i][i]
    return x


def main():
    target = int(sys.argv[1]) if len(sys.argv) > 1 else 4885
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, v))
    support = json.loads((HERE / "selected_rows.json").read_text())["selected"]
    m = len(support)
    print(f"target row {target}, support {m} rows", flush=True)

    G = np.zeros((ncols, m), dtype=np.int64)
    for i, r in enumerate(support):
        for c, v in byrow[r]:
            G[c, i] = v
    b = np.zeros(ncols, dtype=np.int64)
    for c, v in byrow[target]:
        b[c] = v

    # pivot equations of an elimination over F_p: nonsingular over Q
    t0 = time.time()
    A = (G % P).astype(np.int32).copy()
    rowmap = np.arange(ncols)
    pivrows = []
    pivcols = []
    for k in range(m):
        nz = np.nonzero(A[k:, k])[0]
        if len(nz) == 0:
            print(f"the support is dependent over F{P} at column {k}")
            return 1
        r = k + int(nz[0])
        if r != k:
            A[[k, r]] = A[[r, k]]
            rowmap[[k, r]] = rowmap[[r, k]]
        inv = pow(int(A[k, k]), P - 2, P)
        A[k] = (A[k].astype(np.int32) * inv) % P
        below = np.nonzero(A[k + 1:, k])[0] + k + 1
        if len(below):
            f = A[below, k].astype(np.int32)[:, None]
            A[below] = (A[below].astype(np.int32) - f * A[k].astype(np.int32)[None, :]) % P
        A[k + 1:, k] = 0
        pivrows.append(int(rowmap[k]))
        pivcols.append(k)
    print(f"pivot equations chosen over F{P} ({time.time()-t0:.0f}s)", flush=True)

    M = [[int(G[r, i]) for i in range(m)] for r in pivrows]
    rhs = [int(b[r]) for r in pivrows]
    t1 = time.time()
    try:
        x = solve_exact(M, rhs)
    except Exception as e:
        print(f"the exact solve failed: {e}")
        return 1
    den = 1
    for v in x:
        den = den * v.denominator // gcd(den, v.denominator)
    print(f"exact solve done ({time.time()-t1:.0f}s), common denominator "
          f"{len(str(den))} digits", flush=True)

    bad = 0
    first = []
    for c in range(ncols):
        s = Fr(0)
        for i in range(m):
            if G[c, i] and x[i]:
                s += int(G[c, i]) * x[i]
        if s != Fr(b[c]):
            bad += 1
            if len(first) < 3:
                first.append((c, s - Fr(b[c])))
    print(f"equations checked: {ncols}, failures: {bad}", flush=True)
    for c, v in first:
        print(f"   column {c}: residual {v}", flush=True)
    verdict = "PASS" if bad == 0 else "FAIL"
    print(f"VERDICT: {verdict} -- the target row is "
          f"{'in' if bad == 0 else 'not in'} the rational span of the support",
          flush=True)
    (HERE / f"exact_relation_{target}.json").write_text(json.dumps({
        "target": target, "support": m, "failures": bad, "verdict": verdict,
        "pivot_rows": pivrows, "denominator_digits": len(str(den)),
        "solution": [str(v) for v in x],
    }, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
