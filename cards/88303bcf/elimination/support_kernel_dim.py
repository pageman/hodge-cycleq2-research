#!/usr/bin/env python3
"""How many relations does each known support carry?

Every relation found so far has zero pairing with the right-hand side, because
its right-hand-side part is proportional to the right-hand-side values.  A
support that carries MORE THAN ONE independent relation would carry a family
of relations, and a member of that family whose right-hand-side part is not
proportional to the values would be the certificate of card 88303bcf.

This script computes, over F_101, the rank and the kernel dimension of the
relation space on each candidate support:

  * the three supports found by pool_screen.py (targets 884, 5295, 8042),
  * their union,
  * the support of the known exact relation d884,
  * the whole pool (the collected supports plus all 122 right-hand-side rows).

A kernel dimension >= 2 is the interesting case: the relations of such a
support can then be lifted to Q and their pairings compared.

    python3 support_kernel_dim.py
"""
import json, sys, time
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
P = 101

def rank_and_kernel(B, ncols):
    """B: (nrows x ncols) int array mod P.  Returns (rank, pivot_rows, pivot_cols)."""
    M = B.copy()
    nr, nc = M.shape
    pivrows = []
    pivcols = []
    rank = 0
    for c in range(ncols):
        nz = np.nonzero(M[rank:, c])[0]
        if len(nz) == 0:
            continue
        r = rank + int(nz[0])
        if r != rank:
            M[[rank, r]] = M[[r, rank]]
        inv = pow(int(M[rank, c]) % P, P - 2, P)
        M[rank] = (M[rank].astype(np.int64) * inv % P).astype(np.int32)
        below = np.nonzero(M[rank+1:, c])[0] + rank + 1
        if len(below):
            f = M[below, c].astype(np.int32)[:, None]
            M[below] = (M[below].astype(np.int64) - f * M[rank].astype(np.int64)[None, :]) % P
            M[rank+1:, c] = 0
        pivrows.append(rank)
        pivcols.append(c)
        rank += 1
        if rank == nr:
            break
    return rank, pivrows, pivcols

def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, int(v)))

    cands = {}
    ps = HERE / "pool_screen_results.json"
    if ps.exists():
        res = json.loads(ps.read_text())
        union = set()
        for tgt, r in res.items():
            sup = sorted(int(x) for x in r["support"])
            cands["pool_%s" % tgt] = sup
            union |= set(sup)
        if union:
            cands["pool_union"] = sorted(union)
    sn = HERE / "sparse_null_f101_d884.json"
    if sn.exists():
        j = json.loads(sn.read_text())
        cands["d884"] = sorted(int(r) for r in j["y"])

    out = {}
    for name, sup in cands.items():
        m = len(sup)
        B = np.zeros((ncols, m), dtype=np.int32)
        for i, r in enumerate(sup):
            for c, v in byrow[r]:
                B[c, i] = int(v) % P
        rank, pivrows, pivcols = rank_and_kernel(B, m)
        kdim = m - rank
        out[name] = {"support_size": m, "rank_mod": rank, "kernel_dim_mod": kdim}
        print("%-12s support %4d  rank %4d  kernel dim %d  (%.0fs)"
              % (name, m, rank, kdim, time.time()-t0), flush=True)
    (HERE / "support_kernel_dim.json").write_text(json.dumps(out, indent=1))
    print("wrote support_kernel_dim.json (%.0fs)" % (time.time()-t0), flush=True)

if __name__ == "__main__":
    main()
