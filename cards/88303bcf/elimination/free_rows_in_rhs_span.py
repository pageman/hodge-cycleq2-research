#!/usr/bin/env python3
"""Free rows inside the span of the right-hand-side rows.

A relation that uses free rows only is useless (the right-hand side vanishes
on them), and a relation among the right-hand-side rows alone is neutral
whenever the right-hand-side values are proportional to the right-hand-side
part, which is what every relation found so far shows.

The remaining possibility with a SMALL support is a free row that lies in the
span of the right-hand-side rows: then

    A_z - sum_t c_t A_t = 0

is a relation whose support is one free row plus a few right-hand-side rows,
and its pairing with the right-hand side is sum_t c_t b_t, which need not
vanish.

This script reduces EVERY row of the system modulo the span of the 122
right-hand-side rows (over F_101) and reports the rows that reduce to zero.
The surviving candidates are then lifted to Q exactly.

    python3 free_rows_in_rhs_span.py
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

def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    ent = np.array(d["entries"], dtype=np.int64)
    print("entries %d (%.0fs)" % (len(ent), time.time()-t0), flush=True)

    R = np.zeros((nrows, ncols), dtype=np.int32)
    R[ent[:, 0], ent[:, 1]] = (ent[:, 2] % P).astype(np.int32)
    rhs_rows = sorted(rhs)
    pos = {r: i for i, r in enumerate(rhs_rows)}

    # --- eliminate the right-hand-side rows, keep the echelon basis ---
    E = R[rhs_rows].copy()
    echelon = []
    pivcols = []
    rank = 0
    for c in range(ncols):
        nz = np.nonzero(E[rank:, c])[0]
        if len(nz) == 0:
            continue
        r = rank + int(nz[0])
        if r != rank:
            E[[rank, r]] = E[[r, rank]]
        inv = pow(int(E[rank, c]) % P, P - 2, P)
        E[rank] = (E[rank].astype(np.int64) * inv % P).astype(np.int32)
        below = np.nonzero(E[rank+1:, c])[0] + rank + 1
        if len(below):
            f = E[below, c].astype(np.int32)[:, None]
            E[below] = (E[below].astype(np.int64) - f * E[rank].astype(np.int64)[None, :]) % P
            E[rank+1:, c] = 0
        echelon.append(E[rank].copy())
        pivcols.append(c)
        rank += 1
        if rank == len(rhs_rows):
            break
    print("rank of the %d right-hand-side rows over F%d = %d (%.0fs)"
          % (len(rhs_rows), P, rank, time.time()-t0), flush=True)

    # --- reduce every row modulo the echelon basis ---
    for i, v in enumerate(echelon):
        p = pivcols[i]
        f = R[:, p].astype(np.int64) * pow(int(v[p]) % P, P - 2, P) % P
        nzr = np.nonzero(f)[0]
        if len(nzr):
            R[nzr] = (R[nzr].astype(np.int64)
                      - f[nzr][:, None] * v.astype(np.int64)[None, :]) % P
        R[:, p] = 0
        if i % 20 == 0:
            print("  reduced against %d/%d basis rows (%.0fs)"
                  % (i, rank, time.time()-t0), flush=True)
    zero = np.nonzero(~R.any(axis=1))[0]
    print("rows that lie in the span of the right-hand-side rows: %d (%.0fs)"
          % (len(zero), time.time()-t0), flush=True)
    hits = [int(r) for r in zero if r not in rhs]
    print("free rows among them: %d" % len(hits), flush=True)

    out = {"rhs_rows": rhs_rows, "rank_mod": rank, "pivcols": pivcols,
           "free_hits": hits}
    (HERE / "free_rows_in_rhs_span.json").write_text(json.dumps(out, indent=1))
    print("wrote free_rows_in_rhs_span.json (%.0fs)" % (time.time()-t0), flush=True)
    return 0

if __name__ == "__main__":
    main()
