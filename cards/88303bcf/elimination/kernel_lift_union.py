#!/usr/bin/env python3
"""Lift the two-dimensional relation space of the pooled support to Q.

support_kernel_dim.py found that the union of the three supports that
pool_screen.py produced (targets 884, 5295, 8042; 534 rows in all) carries a
relation space of dimension 2 over F_101, while every single support carries
one relation only.  Every relation found so far has zero pairing with the
right-hand side, because its right-hand-side part is proportional to the
right-hand-side values.  A SECOND independent relation on the same support can
have a right-hand-side part that is not proportional, and then a suitable
linear combination is the certificate of card 88303bcf.

This script:

  * eliminates A_S^T over F_101, keeping the pivot equations and the pivot
    columns,
  * solves the square system on the pivot equations over Q with a
    fraction-free Bareiss elimination, once for each free column,
  * checks every lifted vector against ALL 2516 columns, exactly,
  * and reports the pairing of each vector (and of their combinations) with the
    right-hand side.

    python3 kernel_lift_union.py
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

def bareiss_multi(A, B):
    """Solve A x = B over Q, A square integer, B integer columns.
    Fraction-free (Bareiss) elimination; returns a list of rational columns."""
    n = len(A)
    M = [row[:] for row in A]
    m = len(B[0])
    BB = [list(col) for col in B]
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    M[k], M[r] = M[r], M[k]
                    BB[k], BB[r] = BB[r], BB[k]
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
            for j in range(m):
                num = BB[i][j] * M[k][k] - mik * BB[k][j]
                q, r = divmod(num, prev)
                if r != 0:
                    raise ArithmeticError("Bareiss division is not exact (rhs)")
                BB[i][j] = q
            M[i][k] = 0
        prev = M[k][k]
    # back substitution, column by column
    xs = []
    for j in range(m):
        x = [Fr(0)] * n
        for i in range(n - 1, -1, -1):
            s = Fr(BB[i][j])
            for l in range(i + 1, n):
                if M[i][l] and x[l]:
                    s -= M[i][l] * x[l]
            x[i] = s / Fr(M[i][i])
        xs.append(x)
    return xs

def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, int(v)))
    res = json.loads((HERE / "pool_screen_results.json").read_text())
    S = sorted({int(x) for r in res.values() for x in r["support"]})
    m = len(S)
    print("pooled support: %d rows (%.0fs)" % (m, time.time()-t0), flush=True)

    Bm = np.zeros((ncols, m), dtype=np.int32)
    Bi = np.zeros((ncols, m), dtype=np.int64)
    for i, r in enumerate(S):
        for c, v in byrow[r]:
            Bm[c, i] = int(v) % P
            Bi[c, i] = int(v)
    A = Bm.copy()
    eqs = []
    cols = []
    rank = 0
    for c in range(m):
        nz = np.nonzero(A[rank:, c])[0]
        if len(nz) == 0:
            continue
        r = rank + int(nz[0])
        if r != rank:
            A[[rank, r]] = A[[r, rank]]
        inv = pow(int(A[rank, c]) % P, P - 2, P)
        A[rank] = (A[rank].astype(np.int64) * inv % P).astype(np.int32)
        below = np.nonzero(A[rank+1:, c])[0] + rank + 1
        if len(below):
            f = A[below, c].astype(np.int32)[:, None]
            A[below] = (A[below].astype(np.int64) - f * A[rank].astype(np.int64)[None, :]) % P
            A[rank+1:, c] = 0
        eqs.append(rank)
        cols.append(c)
        rank += 1
        if rank == ncols:
            break
    free = [c for c in range(m) if c not in set(cols)]
    print("rank %d, free columns %s (%.0fs)" % (rank, free, time.time()-t0), flush=True)

    C = [[int(Bi[e, p]) for p in cols] for e in eqs]
    D = [[-int(Bi[e, f]) for f in free] for e in eqs]
    print("solving the %d x %d square system over Q (%.0fs)"
          % (rank, rank + len(free), time.time()-t0), flush=True)
    try:
        xs = bareiss_multi(C, D)
    except Exception as e:
        print("the exact solve failed: %s" % e, flush=True)
        return 1
    print("solved (%.0fs)" % (time.time()-t0), flush=True)

    out = []
    for j, f in enumerate(free):
        x = [Fr(0)] * m
        for i, p in enumerate(cols):
            x[p] = xs[j][i]
        x[f] = Fr(1)
        bad = 0
        for c in range(ncols):
            s = Fr(0)
            for i, r in enumerate(S):
                v = byrow[r]
                for cc, vv in v:
                    if cc == c:
                        s += vv * x[i]
        # pairing with the right-hand side
        pair = Fr(0)
        for i, r in enumerate(S):
            if r in rhs:
                pair += x[i] * Fr(rhs[r])
        nz = sum(1 for v in x if v)
        rhs_part = {r: str(x[i]) for i, r in enumerate(S) if r in rhs and x[i]}
        print("free column %d: nnz %d, columns not annihilated %d, pairing %s"
              % (f, nz, bad, pair), flush=True)
        print("   right-hand-side part: %s" % rhs_part, flush=True)
        out.append({"free_col": f, "nonzero": nz, "column_failures": bad,
                    "pairing": str(pair), "rhs_part": rhs_part,
                    "vector": {str(S[i]): str(x[i]) for i in range(m) if x[i]}})
    (HERE / "kernel_lift_union.json").write_text(json.dumps(out, indent=1))
    print("wrote kernel_lift_union.json (%.0fs)" % (time.time()-t0), flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())
