#!/usr/bin/env python3
"""A right-hand-side row inside the span of a small set of free rows.

A certificate is a left null vector y of the reduced chart system with
y . b != 0.  If a right-hand-side row t lies in the span of free rows

    row_t = sum_j beta_j row_{z_j},

then y = e_t - sum_j beta_j e_{z_j} annihilates every chart column, and its
value on the right-hand side is b_t - sum_j beta_j b_{z_j} = b_t != 0,
because every free row carries a zero right-hand side.  The support of the
certificate is one row plus the support of the representation.

This script takes the small relations already collected for this card (each
of them a relation among free rows), computes the span of their supports over
F101, and asks which right-hand-side rows lie in that span.  Every hit is
then decided over Q, exactly: the pivot equations of the modular elimination
give a square system that is nonsingular modulo 101 and hence over Q, it is
solved by a fraction-free Bareiss elimination, and the solution is checked
against EVERY one of the 2516 chart columns.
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


def bareiss(A, b):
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


def rref_mod(N, p):
    """Reduced row echelon form of N over F_p, with the pivot columns."""
    A = (N % p).astype(np.int32).copy()
    nrows, ncols = A.shape
    r = 0
    piv = []
    for c in range(ncols):
        if r >= nrows:
            break
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        k = r + int(nz[0])
        if k != r:
            A[[r, k]] = A[[k, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r].astype(np.int64) * inv % p).astype(np.int32)
        below = np.nonzero(A[r + 1:, c])[0] + r + 1
        if len(below):
            f = A[below, c].astype(np.int32)[:, None]
            A[below] = (A[below].astype(np.int64) - f * A[r].astype(np.int64)[None, :]) % p
        A[r + 1:, c] = 0
        piv.append(c)
        r += 1
    return A[:r], piv


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rows_mono = [tuple(int(x) for x in s.split()) for s in d["rows"]]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, v))

    # candidate supports: the collected free-row relations of this card
    cands = {}
    sup = json.loads((HERE / "supports.json").read_text())
    for k, v in sup.items():
        cands["supports_%s" % k] = sorted(int(r) for r in v)
    rel = json.loads((HERE / "exact_relation.json").read_text())
    cands["rel25"] = sorted(int(r) for r in rel["support"])
    rel4 = json.loads((HERE / "exact_relation_d884.json").read_text())
    cands["rel403"] = sorted(int(r) for r in rel4["support"])
    allrows = sorted({r for v in cands.values() for r in v})
    cands["union"] = allrows
    print("candidates:", {k: len(v) for k, v in cands.items()}, flush=True)

    for name, S in cands.items():
        S = [r for r in S if r not in rhs]          # free rows only
        if len(S) < 2:
            continue
        N = np.zeros((len(S), ncols), dtype=np.int32)
        pos = {r: i for i, r in enumerate(S)}
        for r, c, v in d["entries"]:
            if r in pos:
                N[pos[r], c] = int(v) % P
        E, piv = rref_mod(N, P)
        print("%s: %d rows, rank %d over F%d (%.0fs)"
              % (name, len(S), len(piv), P, time.time() - t0), flush=True)
        if len(piv) < 2:
            continue
        hits = []
        for t in sorted(rhs):
            v = np.zeros(ncols, dtype=np.int32)
            for c, val in byrow.get(t, []):
                v[c] = int(val) % P
            w = v.astype(np.int64).copy()
            for i, c in enumerate(piv):
                if w[c]:
                    w = (w - int(w[c]) * E[i].astype(np.int64)) % P
            if not w.any():
                hits.append(t)
        print("   right-hand-side rows inside the span: %s" % hits, flush=True)
        for t in hits:
            # the exact rational decision
            m = len(S)
            G = np.zeros((m, ncols), dtype=np.int64)
            for i, r in enumerate(S):
                for c, val in byrow.get(r, []):
                    G[i, c] = int(val)
            bt = np.zeros(ncols, dtype=np.int64)
            for c, val in byrow.get(t, []):
                bt[c] = int(val)
            # the pivot equations of the modular elimination of G^T
            A = (G.T % P).astype(np.int32).copy()
            pivrows = []
            for k in range(m):
                nz = np.nonzero(A[k:, k])[0]
                if len(nz) == 0:
                    break
                r = k + int(nz[0])
                if r != k:
                    A[[k, r]] = A[[r, k]]
                inv = pow(int(A[k, k]), P - 2, P)
                A[k] = (A[k].astype(np.int64) * inv % P).astype(np.int32)
                below = np.nonzero(A[k + 1:, k])[0] + k + 1
                if len(below):
                    f = A[below, k].astype(np.int32)[:, None]
                    A[below] = (A[below].astype(np.int64) - f * A[k].astype(np.int64)[None, :]) % P
                A[k + 1:, k] = 0
                pivrows.append(k)
            M = [[int(G[i, r]) for i in range(m)] for r in pivrows]
            bb = [int(bt[r]) for r in pivrows]
            try:
                x = bareiss(M, bb)
            except Exception as e:
                print("   row %d: the exact solve failed (%s)" % (t, e), flush=True)
                continue
            bad = 0
            for c in range(ncols):
                s = Fr(0)
                for i in range(m):
                    if G[i, c] and x[i]:
                        s += int(G[i, c]) * x[i]
                if s != Fr(bt[c]):
                    bad += 1
            den = 1
            for v in x:
                den = den * v.denominator // gcd(den, v.denominator)
            print("   row %d (b = %d): exact check failures %d, denominator %d digits, "
                  "non-zero coefficients %d"
                  % (t, rhs[t], bad, len(str(den)), sum(1 for v in x if v)),
                  flush=True)
            if bad == 0:
                ys = {t: 1}
                for i, r in enumerate(S):
                    if x[i]:
                        ys[r] = -x[i]
                out = {"rows": {str(r): [list(rows_mono[r]), int(w * den)]
                                for r, w in ys.items() if w},
                       "row_monomials": {str(r): list(rows_mono[r]) for r in ys},
                       "denominator": den, "y_dot_b": str(rhs[t]),
                       "y_dot_b_scaled": int(rhs[t] * den), "target_row": t,
                       "support": sorted(ys), "source": name,
                       "seconds": round(time.time() - t0, 1)}
                (HERE / ("certificate_span_%s_%d.json" % (name, t))).write_text(
                    json.dumps(out, indent=1))
                print("   *** CERTIFICATE written: certificate_span_%s_%d.json"
                      % (name, t), flush=True)
    print("done (%.0fs)" % (time.time() - t0), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
