#!/usr/bin/env python3
"""Relations inside the union of the ten shadow certificates' supports.

Each shadow certificate lambda_k (card 3f8b747a) annihilates the chart
columns of the monomial instance M_k and has lambda_k . b_sum != 0, but it
does NOT annihilate the columns of the sum instance.  The question is whether
the union of the ten supports carries a vector y with

    y^T A = 0   (y annihilates all 2516 columns of the sum instance)
    y^T b != 0 (y does not annihilate the right-hand side)

which would be the certificate of this card.

The kernel of A_S^T over F_101 is computed first (cheap, exact screen); if it
is non-trivial the pairing with the right-hand side is reported modulo 101.
"""
import json, sys, time
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
SHADOWS = HERE.parent.parent / "3f8b747a" / "certificates"
P = 101

def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rows_mono = [tuple(int(x) for x in s.split()) for s in d["rows"]]
    index_of = {m: i for i, m in enumerate(rows_mono)}
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    print("system %d x %d, rhs rows %d (%.0fs)" % (nrows, ncols, len(rhs), time.time()-t0), flush=True)

    # --- the supports of the ten shadows ---
    lam = {}
    per = {}
    for k in range(10):
        sh = json.loads((SHADOWS / ("shadow_J%d.json" % k)).read_text())
        rows = []
        for entry in sh["cert_rows"]:
            exp = tuple(entry["exp"])
            if exp[0] <= 11:
                r = index_of[exp]
                rows.append(r)
                lam[r] = lam.get(r, 0) + int(entry["w"])
        per[k] = rows
    S = sorted(lam)
    pos = {r: i for i, r in enumerate(S)}
    print("union support: %d rows (per shadow %s)" % (len(S), [len(per[k]) for k in range(10)]), flush=True)

    # --- A restricted to S, transposed: B (ncols x |S|) over F_101 ---
    B = np.zeros((ncols, len(S)), dtype=np.int32)
    for r, c, v in d["entries"]:
        if r in pos:
            B[c, pos[r]] = int(v) % P
    print("built B (%.0fs)" % (time.time()-t0), flush=True)

    # --- kernel of B over F_101 ---
    A = B.copy()
    pivrows = []
    rank = 0
    for c in range(ncols):
        nz = np.nonzero(A[rank:, c])[0]
        if len(nz) == 0:
            continue
        r = rank + int(nz[0])
        if r != rank:
            A[[rank, r]] = A[[r, rank]]
            pivrows[rank], pivrows[r] = pivrows[r], pivrows[rank]
        inv = pow(int(A[rank, c]), P - 2, P)
        A[rank] = (A[rank].astype(np.int64) * inv % P).astype(np.int32)
        below = np.nonzero(A[rank+1:, c])[0] + rank + 1
        if len(below):
            f = A[below, c].astype(np.int32)[:, None]
            A[below] = (A[below].astype(np.int64) - f * A[rank].astype(np.int64)[None, :]) % P
            A[rank+1:, c] = 0
        pivrows.append(c)
        rank += 1
        if rank % 250 == 0:
            print("  column %d, rank %d (%.0fs)" % (c, rank, time.time()-t0), flush=True)
    print("rank of A_S over F%d = %d of %d rows; kernel dim = %d (%.0fs)"
          % (P, rank, len(S), len(S)-rank, time.time()-t0), flush=True)

    # the kernel basis: free columns
    pivcols = set(pivrows)
    free = [c for c in range(len(S)) if c not in pivcols]
    print("free columns: %d" % len(free), flush=True)

    bvec = np.zeros(len(S), dtype=np.int64)
    for r, v in rhs.items():
        if r in pos:
            bvec[pos[r]] = int(v)

    out = {"support": S, "rank_mod": rank, "kernel_dim_mod": len(S)-rank,
           "free_cols": free, "candidates": []}
    for fc in free:
        # build a kernel vector: x[fc] = 1, x[pivot] = -A[pivrow, fc]
        x = np.zeros(len(S), dtype=np.int64)
        x[fc] = 1
        for k, c in enumerate(pivrows):
            x[k] = -int(A[k, fc]) % P
        pair = int((x.astype(object) * bvec.astype(object)).sum() % P)
        nnz = int((x != 0).sum())
        print("  kernel vector at free col %d: nnz %d, pairing mod %d = %d"
              % (fc, nnz, P, pair), flush=True)
        out["candidates"].append({"free_col": fc, "nnz": nnz, "pairing_mod": pair,
                                   "vector_mod": [int(v) for v in x]})
    (HERE / "shadow_union_kernel.json").write_text(json.dumps(out, indent=1))
    print("wrote shadow_union_kernel.json (%.0fs)" % (time.time()-t0), flush=True)

if __name__ == "__main__":
    main()
