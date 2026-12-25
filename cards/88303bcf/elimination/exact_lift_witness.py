#!/usr/bin/env python3
"""The exact rational lift of a modular Farkas relation.

The modular relation (from witness_trace.py or from the greedy search) is a
relation y^T A = 0 over F101.  A relation modulo a prime need not lift to a
relation over Q, and this script decides it:

  the support S and the target row give a square subsystem A_S^T beta =
  A_target, whose pivot equations are chosen over F101; the square system on
  the pivot equations is then solved over Q by a fraction-free Bareiss
  elimination (exact divisions, no floating point), and the solution is
  checked against EVERY one of the 2516 columns of the system.

  PASS   the relation holds over Q; the certificate is the rational
         functional lambda = e_target - sum_i x_i e_{support_i}, and the
         value lambda . b decides whether it is a Farkas certificate.
  FAIL   the modular relation was a modular artefact.

    python3 exact_lift_witness.py <tag>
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


def bareiss(A, b):
    """Solve A x = b over Q for a square integer A, fraction-free."""
    n = len(A)
    M = [row[:] for row in A]
    bb = list(b)
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    M[k], M[r] = M[r], M[k]
                    bb[k], bb[r] = bb[r], bb[k]
                    break
            else:
                raise ZeroDivisionError("singular system")
        for i in range(k + 1, n):
            mik = M[i][k]
            for j in range(k + 1, n):
                num = M[i][j] * M[k][k] - mik * M[k][j]
                q, r = divmod(num, prev)
                if r != 0:
                    raise ArithmeticError("Bareiss division is not exact")
                M[i][j] = q
            num = bb[i] * M[k][k] - mik * bb[k]
            q, r = divmod(num, prev)
            if r != 0:
                raise ArithmeticError("Bareiss division is not exact (rhs)")
            bb[i] = q
            M[i][k] = 0
        prev = M[k][k]
    x = [Fr(0)] * n
    for i in range(n - 1, -1, -1):
        s = Fr(bb[i])
        for j in range(i + 1, n):
            if M[i][j] and x[j]:
                s -= M[i][j] * x[j]
        x[i] = s / Fr(M[i][i])
    return x


def solve_over_q(A, b):
    n = len(A)
    M = [[Fr(x) for x in row] for row in A]
    bb = [Fr(x) for x in b]
    for k in range(n):
        nz = [i for i in range(k, n) if M[i][k]]
        if not nz:
            raise ZeroDivisionError("singular system")
        r = nz[0]
        if r != k:
            M[k], M[r] = M[r], M[k]
            bb[k], bb[r] = bb[r], bb[k]
        inv = Fr(1) / M[k][k]
        M[k] = [x * inv for x in M[k]]
        for i in range(k + 1, n):
            f = M[i][k]
            if f:
                M[i] = [x - f * y for x, y in zip(M[i], M[k])]
    x = [Fr(0)] * n
    for i in range(n - 1, -1, -1):
        s = bb[i] - sum((M[i][j] * x[j] for j in range(i + 1, n)), Fr(0))
        x[i] = s / M[i][i]
    return x


def main():
    tag = sys.argv[1] if len(sys.argv) > 1 else "witness"
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, v))
    rhs = {int(r): int(v) for r, v in d["rhs"]}

    sn = json.loads((HERE / ("sparse_null_f101%s.json" % tag)).read_text())
    target = int(sn["target_row"])
    support = sorted(int(r) for r in sn["y"] if int(r) != target)
    m = len(support)
    print("target row %d, support %d rows" % (target, m), flush=True)

    G = np.zeros((ncols, m), dtype=np.int64)
    for i, r in enumerate(support):
        for c, v in byrow[r]:
            G[c, i] = v
    b = np.zeros(ncols, dtype=np.int64)
    for c, v in byrow[target]:
        b[c] = v

    # the pivot equations of an elimination over F_p: nonsingular over Q
    A = (G % P).astype(np.int32).copy()
    rowmap = np.arange(ncols)
    pivrows = []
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
        A[k] = (A[k].astype(np.int64) * inv % P).astype(np.int32)
        below = np.nonzero(A[k + 1:, k])[0] + k + 1
        if len(below):
            f = A[below, k].astype(np.int32)[:, None]
            A[below] = (A[below].astype(np.int64) - f * A[k].astype(np.int64)[None, :]) % P
            A[k + 1:, k] = 0
        pivrows.append(int(rowmap[k]))
    print("pivot equations chosen over F%d (%.0fs)" % (P, time.time() - t0), flush=True)

    M = [[int(G[r, i]) for i in range(m)] for r in pivrows]
    bb = [int(b[r]) for r in pivrows]
    t1 = time.time()
    try:
        x = bareiss(M, bb)
        print("  (Bareiss)  %.0fs" % (time.time() - t1), flush=True)
    except Exception as e:
        print("  Bareiss failed (%s); falling back to exact fractions" % e, flush=True)
        x = solve_over_q(M, bb)
        print("  (fractions)  %.0fs" % (time.time() - t1), flush=True)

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
    print("equations checked: %d, failures: %d (%.0fs)" % (ncols, bad, time.time() - t0), flush=True)
    for c, v in first:
        print("   column %d: residual %s" % (c, v), flush=True)

    lam_b = Fr(rhs.get(target, 0))
    for i, r in enumerate(support):
        lam_b -= x[i] * Fr(rhs.get(r, 0))
    den = 1
    for v in x:
        den = den * v.denominator // gcd(den, v.denominator)
    print("lambda . b (over Q) = %s" % lam_b, flush=True)
    print("common denominator: %d digits" % len(str(den)), flush=True)
    verdict = "PASS" if bad == 0 else "FAIL"
    print("VERDICT: %s -- the relation %s"
          % (verdict, "holds over Q" if bad == 0 else "holds only modulo %d" % P), flush=True)
    (HERE / ("exact_relation%s.json" % tag)).write_text(json.dumps({
        "target": target, "support": support, "failures": bad, "verdict": verdict,
        "denominator": str(den), "lambda_dot_b": str(lam_b),
        "solution": [str(v) for v in x],
    }, indent=1))
    print("wrote exact_relation%s.json (%.0fs)" % (tag, time.time() - t0), flush=True)
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
