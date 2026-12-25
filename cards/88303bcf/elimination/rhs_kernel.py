#!/usr/bin/env python3
"""The relation space among the 122 right-hand-side rows, exactly.

The 122 rows of the reduced chart system that carry a right-hand-side value
contain proportional pairs (elimination/proportional_pairs.py found 8143 of
them), so the right-hand-side rows are linearly dependent and there are
relations among them that use NO free row at all.  Such a relation is a
certificate whenever its right-hand-side part is not proportional to the
right-hand-side values: its pairing with b is then non-zero.

Every relation found so far has a right-hand-side part proportional to the
values (that is the "b-matching" structure of this instance), so this script
computes the whole space exactly and reports the pairing of each basis vector.

  * the rank of the 122 x 2516 submatrix is computed over several primes
    (the rank modulo a prime understates the rational rank, so the largest
    rank seen is the one used),
  * the basis of the relation space is then lifted to Q with a fraction-free
    Bareiss elimination on the pivot equations,
  * every lifted vector is checked against ALL 2516 columns, exactly.

    python3 rhs_kernel.py
"""
import json, sys, time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
PRIMES = [1000000007, 101, 7, 13, 17, 2, 3, 5, 11, 19, 23, 29, 31, 37, 41, 43, 47, 53]

def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)

def bareiss_multi(A, B):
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

def rank_modp(M, p):
    """M: list of rows (integers).  Returns (rank, pivot_rows, pivot_cols)."""
    n = len(M)
    m = len(M[0])
    W = [[x % p for x in row] for row in M]
    pivrows = []
    pivcols = []
    rank = 0
    for c in range(m):
        nz = [i for i in range(rank, n) if W[i][c]]
        if not nz:
            continue
        i = nz[0]
        W[rank], W[i] = W[i], W[rank]
        inv = pow(W[rank][c], p - 2, p)
        W[rank] = [(x * inv) % p for x in W[rank]]
        for j in range(rank + 1, n):
            if W[j][c]:
                f = W[j][c]
                W[j] = [(x - f * y) % p for x, y in zip(W[j], W[rank])]
        pivrows.append(rank)
        pivcols.append(c)
        rank += 1
        if rank == n:
            break
    return rank, pivrows, pivcols

def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    ncols = d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, int(v)))
    rows = sorted(rhs)
    print("%d right-hand-side rows (%.0fs)" % (len(rows), time.time()-t0), flush=True)

    # the 122 x 2516 submatrix
    M = []
    for r in rows:
        row = [0] * ncols
        for c, v in byrow[r]:
            row[c] = v
        M.append(row)
    print("submatrix built (%.0fs)" % (time.time()-t0), flush=True)

    best = None
    for p in PRIMES:
        rank, pivrows, pivcols = rank_modp(M, p)
        print("  rank over F%d = %d  (kernel dim %d)  (%.0fs)"
              % (p, rank, len(rows) - rank, time.time()-t0), flush=True)
        if best is None or rank > best[0]:
            best = (rank, p, pivrows, pivcols)
        if rank == len(rows):
            print("the right-hand-side rows are INDEPENDENT: there is no relation")
            print("among them, and the certificate must use free rows.")
            return 0
        if rank >= len(rows) - 1 and p == 1000000007:
            break
    rank, p, pivrows, pivcols = best
    print("using F%d, rank %d, free columns %s" % (p, rank, [c for c in range(len(rows)) if c not in set(pivcols)]), flush=True)

    # the exact lift: solve the pivot equations over Q
    free = [c for c in range(len(rows)) if c not in set(pivcols)]
    C = [[M[e][c] for c in pivcols] for e in pivrows]
    D = [[-M[e][f] for f in free] for e in pivrows]
    try:
        xs = bareiss_multi(C, D)
    except Exception as e:
        print("the exact solve failed over this prime: %s" % e, flush=True)
        return 1
    print("exact solve done (%.0fs)" % (time.time()-t0), flush=True)

    out = []
    for j, f in enumerate(free):
        x = [Fr(0)] * len(rows)
        for i, c in enumerate(pivcols):
            x[c] = xs[j][i]
        x[f] = Fr(1)
        bad = 0
        for c in range(ncols):
            s = Fr(0)
            for i, r in enumerate(rows):
                if x[i]:
                    for cc, vv in byrow[r]:
                        if cc == c:
                            s += vv * x[i]
            if s != 0:
                bad += 1
        pair = sum(x[i] * Fr(rhs[rows[i]]) for i in range(len(rows)))
        print("relation with x[%d] = 1: columns not annihilated %d, pairing %s"
              % (f, bad, pair), flush=True)
        print("   coefficients: %s"
              % [(rows[i], str(x[i])) for i in range(len(rows)) if x[i]], flush=True)
        out.append({"free_col": f, "column_failures": bad, "pairing": str(pair),
                    "coefficients": {str(rows[i]): str(x[i])
                                     for i in range(len(rows)) if x[i]}})
    (HERE / "rhs_kernel.json").write_text(json.dumps(out, indent=1))
    print("wrote rhs_kernel.json (%.0fs)" % (time.time()-t0), flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())
