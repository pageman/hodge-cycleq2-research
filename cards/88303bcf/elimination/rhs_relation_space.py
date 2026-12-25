#!/usr/bin/env python3
"""The exact relation space among the right-hand-side rows modulo the free span.

Every relation found so far has a right-hand-side part proportional to the
right-hand-side values, so its pairing with b vanishes.  The certificate of
card 88303bcf is a relation whose right-hand-side part is NOT proportional.

Modulo the span of the 624 free rows that occur in the known relations, the
122 right-hand-side rows have a large relation space (dimension 85 over
F_101).  The dimension over a prime understates the dimension over Q, and the
pivot structure of one prime is usually singular over Q, so this script

  * computes the rank of the reduced right-hand-side matrix over SEVERAL
    primes and keeps the one with the largest rank (the best proxy for the
    rational rank),
  * lifts the basis of that relation space to Q with a fraction-free Bareiss
    elimination on the pivot equations,
  * reports each lifted vector and its pairing with the right-hand side.

    python3 rhs_relation_space.py
"""
import json, sys, time
from fractions import Fraction as Fr
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
PRIMES = [1000000007, 101, 7, 13, 17, 2, 3, 5, 11, 19, 23, 29, 31, 37, 41,
          43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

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

def echelon(M, ncols, p):
    """Row echelon form over F_p.  Returns (rank, echelon rows, pivot columns,
    pivot ROW INDICES of the original matrix)."""
    W = M.copy()
    rowmap = np.arange(W.shape[0])
    ech = []
    piv = []
    prows = []
    rank = 0
    for c in range(ncols):
        nz = np.nonzero(W[rank:, c])[0]
        if len(nz) == 0:
            continue
        r = rank + int(nz[0])
        if r != rank:
            W[[rank, r]] = W[[r, rank]]
            rowmap[[rank, r]] = rowmap[[r, rank]]
        inv = pow(int(W[rank, c]) % p, p - 2, p)
        W[rank] = (W[rank].astype(np.int64) * inv % p).astype(np.int32)
        below = np.nonzero(W[rank+1:, c])[0] + rank + 1
        if len(below):
            f = W[below, c].astype(np.int32)[:, None]
            W[below] = (W[below].astype(np.int64) - f * W[rank].astype(np.int64)[None, :]) % p
        W[rank+1:, c] = 0
        ech.append(W[rank].copy())
        piv.append(c)
        prows.append(int(rowmap[rank]))
        rank += 1
        if rank == W.shape[0]:
            break
    return rank, ech, piv, prows

def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, int(v)))
    rhs_rows = sorted(rhs)

    F = set()
    rel = json.loads((HERE / "exact_relation_d884.json").read_text())
    sup = rel["support"]
    sol = [Fr(v) for v in rel["solution"]]
    F |= {sup[i] for i in range(len(sup)) if sol[i] and sup[i] not in rhs}
    for p in sorted(HERE.glob("sparse_null_f101_*.json")):
        j = json.loads(p.read_text())
        tgt = int(j.get("target_row", -1))
        F |= {int(r) for r in j.get("support", []) if int(r) != tgt and int(r) not in rhs}
    F = sorted(F)
    print("union of the free rows in the known relations: %d" % len(F), flush=True)

    Efree = np.zeros((len(F), ncols), dtype=np.int64)
    for i, r in enumerate(F):
        for c, v in byrow[r]:
            Efree[i, c] = v
    Erhs = np.zeros((len(rhs_rows), ncols), dtype=np.int64)
    for i, r in enumerate(rhs_rows):
        for c, v in byrow[r]:
            Erhs[i, c] = v

    best = None
    for p in PRIMES:
        rank, ech, piv, _ = echelon((Efree.copy() % p).astype(np.int32), ncols, p)
        Q = (Erhs.copy() % p).astype(np.int32)
        for i, v in enumerate(ech):
            pc = piv[i]
            f = Q[:, pc].astype(np.int64) * pow(int(v[pc]) % p, p - 2, p) % p
            nzr = np.nonzero(f)[0]
            if len(nzr):
                Q[nzr] = (Q[nzr].astype(np.int64)
                          - f[nzr][:, None] * v.astype(np.int64)[None, :]) % p
            Q[:, pc] = 0
        rrank, rech, rpiv, rrows = echelon(Q, len(rhs_rows), p)
        kdim = len(rhs_rows) - rrank
        print("  F%d: free rank %d, reduced RHS rank %d, relation space %d (%.0fs)"
              % (p, rank, rrank, kdim, time.time()-t0), flush=True)
        if best is None or rrank > best[0]:
            best = (rrank, p, rpiv, rrows, Q)
        if kdim == 0:
            print("the relation space is empty over F%d" % p, flush=True)
            break
    rrank, p, rpiv, rrows, Q = best
    free = [c for c in range(len(rhs_rows)) if c not in set(rpiv)]
    print("best prime F%d: rank %d, relation space %d" % (p, rrank, len(free)), flush=True)
    if not free:
        return 0

    C = [[int(Q[e][c]) for c in rpiv] for e in rrows]
    D = [[-int(Q[e][f]) for f in free] for e in rrows]
    try:
        xs = bareiss_multi(C, D)
    except Exception as e:
        print("the exact lift failed: %s" % e, flush=True)
        return 1
    out = []
    for j, f in enumerate(free):
        lam = [Fr(0)] * len(rhs_rows)
        for i, cc in enumerate(rpiv):
            lam[cc] = xs[j][i]
        lam[f] = Fr(1)
        pair = sum(lam[i] * Fr(rhs[rhs_rows[i]]) for i in range(len(rhs_rows)))
        used = [(rhs_rows[i], str(lam[i])) for i in range(len(rhs_rows)) if lam[i]]
        print("relation %d (free col %d): pairing with b = %s" % (j, f, pair), flush=True)
        print("   right-hand-side part: %s" % used, flush=True)
        out.append({"free_col": f, "pairing": str(pair), "rhs_part": used,
                    "coefficients": {str(rhs_rows[i]): str(lam[i])
                                     for i in range(len(rhs_rows)) if lam[i]}})
    (HERE / "rhs_relation_space.json").write_text(json.dumps(out, indent=1))
    print("wrote rhs_relation_space.json (%.0fs)" % (time.time()-t0), flush=True)
    return 0

if __name__ == "__main__":
    main()
