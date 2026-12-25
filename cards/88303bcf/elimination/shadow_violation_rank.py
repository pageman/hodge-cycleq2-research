#!/usr/bin/env python3
"""Are the ten full-pullback shadow violations linearly dependent?

reuse_shadows.py computed the violation vectors with a TRUNCATED pullback and
found them linearly independent, which closed the shadow-reuse route.  The
truncated pullback is not the certificate functional: the full pullback
rho^T omega_k has 548..808 reduced rows per shadow and violates 1584..1682 of
the 2516 columns.  This script asks the question again with the full pullback:

  is there a non-zero alpha in Q^10 with  sum_k alpha_k v_k = 0?

where v_k = lambda_k^T A is the violation vector of shadow k.  If yes, the
combination omega = sum_k alpha_k omega_k annihilates every column of the sum
instance; if its pairing with the right-hand side is non-zero, it is the
certificate of card 88303bcf.

The rank is first computed modulo a prime (cheap, and independence modulo a
prime implies independence over Q).  If the rank drops, the null vector is
lifted to Q exactly and checked against ALL 2516 columns.

    python3 shadow_violation_rank.py
"""
import json, sys, time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
P = 101

def rank_modp(M, ncols):
    """M: list of rows (lists of ints mod P).  Returns (rank, pivot_rows, pivcols)."""
    M = [row[:] for row in M]
    nr = len(M)
    pivrows = []
    pivcols = []
    rank = 0
    for c in range(ncols):
        nz = [i for i in range(rank, nr) if M[i][c]]
        if not nz:
            continue
        r = nz[0]
        M[rank], M[r] = M[r], M[rank]
        inv = pow(M[rank][c] % P, P - 2, P)
        M[rank] = [(x * inv) % P for x in M[rank]]
        for i in range(nr):
            if i != rank and M[i][c]:
                f = M[i][c]
                M[i] = [(x - f * y) % P for x, y in zip(M[i], M[rank])]
        pivrows.append(rank)
        pivcols.append(c)
        rank += 1
        if rank == nr:
            break
    return rank, pivrows, pivcols

def nullspace_q(B):
    """Exact null space of the r x m integer matrix B (rows of length m)."""
    r, m = len(B), len(B[0])
    M = [[Fr(x) for x in row] for row in B]
    pivcols = []
    rowi = 0
    for c in range(m):
        nz = [i for i in range(rowi, r) if M[i][c]]
        if not nz:
            continue
        i = nz[0]
        M[rowi], M[i] = M[i], M[rowi]
        f = M[rowi][c]
        for j in range(c, m):
            M[rowi][j] /= f
        for i2 in range(r):
            if i2 != rowi and M[i2][c]:
                g = M[i2][c]
                for j in range(c, m):
                    M[i2][j] -= g * M[rowi][j]
        pivcols.append(c)
        rowi += 1
        if rowi == r:
            break
    free = [c for c in range(m) if c not in pivcols]
    basis = []
    for fc in free:
        a = [Fr(0)] * m
        a[fc] = Fr(1)
        for i, c in enumerate(pivcols):
            a[c] = -M[i][fc]
        basis.append(a)
    return basis, pivcols

def main():
    t0 = time.time()
    d = json.loads((HERE / "shadow_full_pullback.json").read_text())
    V = [d[str(k)]["violation_vector"] for k in range(10)]
    n = len(V[0])
    print("10 violation vectors of length %d (%.0fs)" % (n, time.time()-t0), flush=True)

    # n x 10 matrix: row c = (v_0[c], ..., v_9[c])
    M = [[V[k][c] % P for k in range(10)] for c in range(n)]
    rank, pivrows, pivcols = rank_modp(M, 10)
    print("rank of the 10 x %d violation matrix over F%d = %d" % (n, P, rank), flush=True)
    if rank == 10:
        print("the ten violation vectors are independent over F%d, hence over Q:" % P)
        print("no combination of the shadows annihilates the sum instance's columns.")
        print("THE SHADOW-REUSE ROUTE STAYS CLOSED.")
        return 0

    # the exact null space, from the pivot columns
    B = [[V[k][c] for k in range(10)] for c in pivcols]
    basis, _ = nullspace_q(B)
    print("exact null space dimension %d" % len(basis), flush=True)
    out = []
    for a in basis:
        # exact verification against all 2516 columns
        bad = 0
        for c in range(n):
            s = sum(a[k] * V[k][c] for k in range(10))
            if s != 0:
                bad += 1
        pair = sum(a[k] * Fr(d[str(k)]["pairing_scaled"]) for k in range(10))
        print("alpha = %s" % [str(x) for x in a], flush=True)
        print("   columns not annihilated: %d ; pairing with the rhs (scaled) = %s"
              % (bad, pair), flush=True)
        out.append({"alpha": [str(x) for x in a], "column_failures": bad,
                    "pairing_scaled": str(pair)})
    (HERE / "shadow_null.json").write_text(json.dumps(out, indent=1))
    print("wrote shadow_null.json (%.0fs)" % (time.time()-t0), flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())
