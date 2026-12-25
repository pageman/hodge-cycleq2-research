#!/usr/bin/env python3
"""A sparse left null vector of the sum instance's reduced chart system, over F101.

The system is the reduced chart system for S = S0 (the sum of the ten degree-3
character-zero monomials): 12745 rows (the monomials of degree 22 that survive
the reduction modulo F^2) and 2516 columns (the unknown coefficients of the
numerators W_0..W_4, of degree 10 in the characters numeratorCharacter j).
The right-hand side is the reduction of S0^2 * sparseSource and has 122
non-zero rows.

A left null vector y of the system (y^T A = 0) with y . b != 0 is a Farkas
certificate of infeasibility of the inhomogeneous system over the field.

Phase 1  Express the right-hand-side row tau in the span of a small set of
         other rows.  At each step the pivot column of the residual is
         eliminated from every remaining candidate, and the candidate is
         chosen so that the residual does not GROW: the score of a candidate
         is (its support size) - 2 * (its overlap with the residual), which is
         the change of the residual's support size.  The earlier greedy (card
         cbdcdbc9's) maximised the overlap alone, which lets the residual grow
         as fast as it shrinks; on this system it did not converge.

Everything is exact integer arithmetic modulo 101.
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
P = int(sys.argv[1]) if len(sys.argv) > 1 else 101
LIMIT = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
TARGET = int(sys.argv[3]) if len(sys.argv) > 3 else -1


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    ent = np.array(d["entries"], dtype=np.int64)
    rhs = np.zeros(nrows, dtype=np.int64)
    for r, v in d["rhs"]:
        rhs[r] = v % P
    print(f"A: {nrows} x {ncols}, {len(ent)} nonzeros, mod {P}", flush=True)
    nz_rhs = [int(i) for i in np.nonzero(rhs)[0]]
    target = nz_rhs[TARGET] if 0 <= TARGET < len(nz_rhs) else nz_rhs[0]
    print("target row:", target, " rhs rows:", len(nz_rhs), flush=True)

    tgt = np.zeros(ncols, dtype=np.int64)
    m = ent[:, 0] == target
    tgt[ent[m, 1]] = ent[m, 2] % P
    cand_rows = [r for r in range(nrows) if r != target]
    row2c = np.full(nrows, -1, dtype=np.int64)
    for i, r in enumerate(cand_rows):
        row2c[r] = i
    ce = ent[ent[:, 0] != target]
    C = np.zeros((len(cand_rows), ncols), dtype=np.int32)
    C[row2c[ce[:, 0]], ce[:, 1]] = (ce[:, 2] % P).astype(np.int32)
    res = tgt.copy()
    print(f"candidates {len(cand_rows)} rows, built in {time.time()-t0:.0f}s", flush=True)

    selected = []
    for step in range(LIMIT):
        cols = np.nonzero(res)[0]
        if len(cols) == 0:
            break
        c = int(cols[0])
        hit = np.nonzero(C[:, c])[0]
        if len(hit) == 0:
            print(f"step {step}: no candidate carries column {c}", flush=True)
            break
        nzmask = res != 0
        overlap = (C[hit][:, nzmask] != 0).sum(axis=1).astype(np.int64)
        nnz = (C[hit] != 0).sum(axis=1).astype(np.int64)
        score = nnz - 2 * overlap            # the change of the residual's support
        best = int(hit[int(np.argmin(score))])
        r_best = int(cand_rows[best])
        inv = pow(int(C[best, c]), P - 2, P)
        f_res = int(res[c]) * inv % P
        res = (res - f_res * C[best].astype(np.int64)) % P
        fac = C[:, c].astype(np.int64) * inv % P
        nzr = np.nonzero(fac)[0]
        upd = (C[nzr].astype(np.int64) - fac[nzr][:, None] * C[best].astype(np.int64)[None, :]) % P
        C[nzr] = upd.astype(np.int32)
        C[best] = 0
        selected.append(r_best)
        if step % 50 == 0:
            print(f"  step {step}: pivot col {c}, row {r_best}, residual nnz "
                  f"{int((res != 0).sum())}  {time.time()-t0:.0f}s", flush=True)

    nnzres = int((res != 0).sum())
    print(f"phase 1: {len(selected)} rows selected, residual nnz {nnzres}  "
          f"{time.time()-t0:.0f}s", flush=True)
    if nnzres != 0:
        print("the target row is not in the span of the selection", flush=True)
        return 1

    k = len(selected)
    G = np.zeros((k, ncols), dtype=np.int32)
    for i, r in enumerate(selected):
        mm = ent[:, 0] == r
        G[i, ent[mm, 1]] = (ent[mm, 2] % P).astype(np.int32)
    b = np.zeros(ncols, dtype=np.int64)
    b[ent[m, 1]] = ent[m, 2] % P

    H = np.zeros((ncols, k + 1), dtype=np.int64)
    for i in range(k):
        H[:, i] = G[i] % P
    H[:, k] = b % P
    eqperm = list(range(ncols))
    rank = 0
    piv = []
    for c in range(k):
        nz = np.nonzero(H[rank:, c])[0]
        if len(nz) == 0:
            continue
        r = rank + int(nz[0])
        if r != rank:
            H[[rank, r]] = H[[r, rank]]
            eqperm[rank], eqperm[r] = eqperm[r], eqperm[rank]
        inv = pow(int(H[rank, c]), P - 2, P)
        H[rank] = (H[rank] * inv) % P
        below = np.nonzero(H[rank + 1:, c])[0] + rank + 1
        if len(below):
            fac = H[below, c].astype(np.int64)[:, None]
            H[below] = (H[below].astype(np.int64) - fac * H[rank].astype(np.int64)[None, :]) % P
        H[rank + 1:, c] = 0
        piv.append(c)
        rank += 1
        if rank == k:
            break
    print(f"phase 2: rank {rank} of the {ncols} x {k} system  {time.time()-t0:.0f}s", flush=True)
    if rank < k:
        print("the selected rows are dependent", flush=True)
        return 1
    if int(np.count_nonzero(H[rank:, k])) != 0:
        print("the system is inconsistent over the field", flush=True)
        return 1

    M = [[int(G[piv[i]][eqperm[j]]) % P for i in range(rank)] for j in range(rank)]
    rhsv = [int(b[eqperm[j]]) % P for j in range(rank)]
    for i in range(rank):
        nz = [r for r in range(i, rank) if M[r][i]]
        if not nz:
            print("the square system is singular", flush=True)
            return 1
        r = nz[0]
        if r != i:
            M[i], M[r] = M[r], M[i]
            rhsv[i], rhsv[r] = rhsv[r], rhsv[i]
        inv = pow(M[i][i], P - 2, P)
        M[i] = [(x * inv) % P for x in M[i]]
        for r in range(i + 1, rank):
            f = M[r][i]
            if f:
                M[r] = [(x - f * y) % P for x, y in zip(M[r], M[i])]
    beta = [0] * k
    for i in range(rank - 1, -1, -1):
        acc = rhsv[i]
        for j in range(i + 1, rank):
            acc -= M[i][j] * beta[piv[j]]
        beta[piv[i]] = (acc * pow(M[i][i], P - 2, P)) % P
    y = {target: 1}
    for i in range(k):
        if beta[i]:
            y[selected[i]] = (-beta[i]) % P
    # The relation is A[target] = sum_i beta_i A[selected[i]], so the
    # certificate y = e_target - sum_i beta_i e_{selected[i]} annihilates a
    # column when  sum_{r != target} y_r A[r][c] = -A[target][c] = -b[c].
    # The check inherited from card cbdcdbc9 compares that sum with 0 and
    # therefore reports a failure on every column the target row touches.
    bad = 0
    for c in range(ncols):
        s = 0
        for r, w in y.items():
            if r == target:
                continue
            v = int(G[selected.index(r)][c])
            if v:
                s = (s + w * v) % P
        if (s + int(b[c])) % P != 0:
            bad += 1
    val = sum(w * int(rhs[r]) for r, w in y.items()) % P
    print(f"support {len(y)}  equations failed: {bad}  y . b = {val}  "
          f"{time.time()-t0:.0f}s", flush=True)
    if bad:
        print("the vector does not annihilate the columns", flush=True)
        return 1

    out = {"modulus": P, "target_row": target, "support": sorted(y),
           "selected": selected,
           "y": {str(r): int(w) for r, w in sorted(y.items())},
           "y_dot_b": int(val), "steps": len(selected),
           "seconds": round(time.time() - t0, 1)}
    (HERE / f"sparse_null_f{P}.json").write_text(json.dumps(out, indent=1))
    print(f"wrote {HERE / f'sparse_null_f{P}.json'}  {time.time()-t0:.0f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
