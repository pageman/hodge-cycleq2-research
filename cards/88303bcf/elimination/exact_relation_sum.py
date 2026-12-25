#!/usr/bin/env python3
"""Does the modular relation lift to the rationals?

The Farkas search over F101 produces a relation

    A[target] = sum_i beta_i A[support_i]   (mod 101)

on the rows of the reduced chart system.  A relation modulo a prime does not
lift to a relation over Q, and the difference is exactly what this script
decides.  The m rows of the support give an m x m subsystem that is
nonsingular modulo 101 and hence over Q, so the rational solution of the
subsystem is unique; the answer is decided by checking that solution against
every one of the 2516 columns of the system.

Either outcome is conclusive:
  PASS   the relation holds over Q, and the certificate is the rational
         functional lambda = e_target - sum_i x_i e_{support_i};
  FAIL   the modular relation was a modular artefact.
"""
import json
import sys
import time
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
        for j in range(k, n):
            g3 = gcd(g3, abs(A[k][j]))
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
    tag = sys.argv[1] if len(sys.argv) > 1 else ""
    null = json.loads((HERE / ("sparse_null_f101%s.json" % tag)).read_text())
    target = int(null["target_row"])
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, v))
    rhs_vec = {}
    for r, v in d["rhs"]:
        rhs_vec[r] = v

    support = sorted(int(r) for r in null["y"] if int(r) != target)
    m = len(support)
    print("target row %d, support %d rows, y . b (mod %d) = %s"
          % (target, m, P, null["y_dot_b"]), flush=True)

    G = np.zeros((ncols, m), dtype=np.int64)
    for i, r in enumerate(support):
        for c, v in byrow[r]:
            G[c, i] = v
    b = np.zeros(ncols, dtype=np.int64)
    for c, v in byrow[target]:
        b[c] = v

    # the pivot equations of an elimination over F_p: nonsingular over Q
    t0 = time.time()
    A = (G % P).astype(np.int32).copy()
    rowmap = np.arange(ncols)
    pivrows = []
    pivcols = []
    for k in range(m):
        nz = np.nonzero(A[k:, k])[0]
        if len(nz) == 0:
            print("the support is dependent over F%d at column %d" % (P, k))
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
    print("pivot equations chosen over F%d (%.0fs)" % (P, time.time() - t0), flush=True)

    M = [[int(G[r, i]) for i in range(m)] for r in pivrows]
    rhs = [int(b[r]) for r in pivrows]
    t1 = time.time()
    try:
        x = solve_exact(M, rhs)
    except Exception as e:
        print("the exact solve failed: %s" % e)
        return 1
    den = 1
    for v in x:
        den = den * v.denominator // gcd(den, v.denominator)
    print("exact solve done (%.0fs), common denominator %d digits"
          % (time.time() - t1, len(str(den))), flush=True)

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
    print("equations checked: %d, failures: %d" % (ncols, bad), flush=True)
    for c, v in first:
        print("   column %d: residual %s" % (c, v), flush=True)

    # the value of the certificate on the right-hand side
    lam_b = Fr(rhs_vec.get(target, 0))
    for i, r in enumerate(support):
        lam_b -= x[i] * Fr(rhs_vec.get(r, 0))
    print("lambda . b (over Q) = %s" % lam_b, flush=True)

    verdict = "PASS" if bad == 0 else "FAIL"
    print("VERDICT: %s -- the relation %s"
          % (verdict, "holds over Q" if bad == 0 else "holds only modulo %d" % P),
          flush=True)
    (HERE / ("exact_relation%s.json" % tag)).write_text(json.dumps({
        "target": target, "support": support, "failures": bad, "verdict": verdict,
        "denominator": str(den), "lambda_dot_b": str(lam_b),
        "solution": [str(v) for v in x],
    }, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
