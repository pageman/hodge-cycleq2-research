#!/usr/bin/env python3
"""The exact rational lift of a modular relation, by a fraction-free solve.

search_shadow.py finds, over a prime, a relation

    A[t] = sum_i R_i A[sel_i]

among the rows of the reduced system.  A relation over a prime need not lift
over Q.  This script decides the question exactly:

  * the system X b = v (one equation per chart column, one unknown per
    selected row) is solved over a prime; if it is inconsistent there, the
    relation does not lift;
  * the pivot equations of that solve give a square system, which is solved
    over Q with a FRACTION-FREE elimination (no denominators until the last
    step, no floating point anywhere);
  * the recovered relation is checked with INTEGER arithmetic against every
    one of the 2516 chart columns;
  * the pairing with the right-hand side is computed exactly.

The result is written in the form pullback_certificate.py consumes.

    python3 lift_relation.py <shadow_candidate_*.json> [tag]
"""
import json
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
PRIMES = [1000000007, 1000000009, 999999937, 100003, 10007, 1009]


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def solve_mod(X, v, p):
    """Solve X b = v over F_p.  Returns (b, pivot_rows, consistent)."""
    n, k = X.shape
    aug = np.concatenate([X.copy(), v.reshape(n, 1)], axis=1) % p
    perm = list(range(n))
    pivrows, pivcols = [], []
    r = 0
    for col in range(k):
        if r >= n:
            break
        nz = np.nonzero(aug[r:, col])[0]
        if len(nz) == 0:
            continue
        pr = r + int(nz[0])
        if pr != r:
            aug[[r, pr]] = aug[[pr, r]]
            perm[r], perm[pr] = perm[pr], perm[r]
        inv = pow(int(aug[r, col]) % p, p - 2, p)
        aug[r] = (aug[r] * inv) % p
        f = aug[r + 1:, col].copy()
        mask = f != 0
        if mask.any():
            idx = np.nonzero(mask)[0] + r + 1
            aug[idx] = (aug[idx] - np.outer(f[mask], aug[r])) % p
        pivrows.append(perm[r])
        pivcols.append(col)
        r += 1
    for i in range(r, n):
        if aug[i, k] % p:
            return None, None, False
    x = np.zeros(k, dtype=np.int64)
    for i in range(r - 1, -1, -1):
        col = pivcols[i]
        s = int(aug[i, k])
        for j in range(col + 1, k):
            s -= int(aug[i, j]) * int(x[j])
        x[col] = s % p
    return x, pivrows, True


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
    t0 = time.time()
    tag = sys.argv[2] if len(sys.argv) > 2 else "rel"
    cand = json.loads((HERE / sys.argv[1]).read_text())
    target = int(cand["target_row"])
    mod0 = int(cand.get("modulus", 101))
    sel = [int(r) for r, keep in zip(cand["selected"], cand["R"])
           if keep % mod0 != 0]
    print("target %d, support %d rows (target + %d selected)"
          % (target, len(sel) + 1, len(sel)), flush=True)

    d = json.loads((HERE / "system_f101.json").read_text())
    ncols = d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(int(r), []).append((int(c), int(v)))

    k = len(sel)
    X = np.zeros((ncols, k), dtype=np.int64)
    for i, r in enumerate(sel):
        for c, v in byrow.get(r, []):
            X[c, i] = v
    v = np.zeros(ncols, dtype=np.int64)
    for c, val in byrow.get(target, []):
        v[c] = val

    beta = None
    for p in PRIMES:
        x, pr, ok = solve_mod(X, v, p)
        if not ok:
            print("mod %d: INCONSISTENT - the relation does not lift here" % p,
                  flush=True)
            continue
        print("mod %d: rank %d, consistent (%.0fs)" % (p, len(pr),
                                                        time.time() - t0),
              flush=True)
        print("exact solve over Q on %d pivot equations ..." % len(pr),
              flush=True)
        M = [[int(X[r, i]) for i in range(k)] for r in pr]
        rv = [int(v[r]) for r in pr]
        try:
            beta = solve_exact(M, rv)
            print("the square system solved over Q (%.0fs)" % (time.time() - t0),
                  flush=True)
            break
        except ZeroDivisionError as exc:
            print("the square system is singular over Q (%s); another prime "
                  "gives other pivot equations" % exc, flush=True)
    if beta is None:
        print("the relation does not lift over the rationals")
        return 1

    den = 1
    for q in beta:
        den = den * q.denominator // gcd(den, q.denominator)
    B = [int(q * den) for q in beta]
    print("common denominator %d" % den, flush=True)

    cols = {}
    for i, r in enumerate(sel):
        for c, val in byrow.get(r, []):
            cols.setdefault(c, []).append((i, val))
    tgt = dict(byrow.get(target, []))
    fails = 0
    for c in range(ncols):
        s = 0
        for i, val in cols.get(c, []):
            s += B[i] * val
        want = den * tgt.get(c, 0)
        if s != want:
            fails += 1
            if fails < 4:
                print("   column %d: residual %d" % (c, s - want), flush=True)
    print("columns checked: %d, failures: %d" % (ncols, fails), flush=True)
    if fails:
        print("the rational relation does NOT hold on every column")
        return 1

    pair = rhs.get(target, 0) * den
    for i, r in enumerate(sel):
        pair -= B[i] * rhs.get(r, 0)
    print("the pairing (scaled by %d): %d" % (den, pair), flush=True)
    if pair == 0:
        print("the pairing vanishes: the relation matches the right-hand side")
        keep = {sel[i]: -B[i] for i in range(k) if B[i]}
        out = {
            "verdict": "RELATION",
            "rows": {str(target): den},
            "free_rows": {str(r): keep[r] for r in sorted(keep)},
            "denominator": den,
            "y_dot_b": str(Fr(pair, den)),
            "y_dot_b_scaled": pair,
            "target_row": target,
            "support_size": len(keep) + 1,
            "seconds": round(time.time() - t0, 1),
        }
        name = "relation_reduced%s.json" % tag
        (HERE / name).write_text(json.dumps(out, indent=1))
        print("wrote %s" % name, flush=True)
        return 0

    # the certificate is z = e_target - sum_i beta_i e_{sel_i}, so the
    # weights of the selected rows enter with the OPPOSITE sign
    keep = {sel[i]: -B[i] for i in range(k) if B[i]}
    out = {
        "verdict": "PASS",
        "rows": {str(target): den},
        "free_rows": {str(r): keep[r] for r in sorted(keep)},
        "denominator": den,
        "y_dot_b": str(Fr(pair, den)),
        "y_dot_b_scaled": pair,
        "target_row": target,
        "support_size": len(keep) + 1,
        "seconds": round(time.time() - t0, 1),
    }
    name = "certificate_reduced%s.json" % tag
    (HERE / name).write_text(json.dumps(out, indent=1))
    print("wrote %s (%.0fs)" % (name, time.time() - t0), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
