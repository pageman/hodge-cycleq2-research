#!/usr/bin/env python3
"""The rank of the reduced chart system and of the augmented system, over F101.

Resumable.  A background job on this machine is capped at 30 minutes and the
dense elimination needs about 40, so the state of the elimination (the matrix
and the current column) is written to disk every 100 columns and the run
continues from there.

The matrix is held in int32 and the arithmetic stays in int32 (the products
are at most 101*101), which halves the memory traffic of the fill-in.

    python3 rank_f101_resume.py [p]      (writes rank_f<p>.json at the end)
"""
import json
import os
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
P = int(sys.argv[1]) if len(sys.argv) > 1 else 101
STATE = HERE / ("rank_state_%d.npz" % P)


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    ent = np.array(d["entries"], dtype=np.int64)
    M = np.zeros((nrows, ncols + 1), dtype=np.int32)
    M[ent[:, 0], ent[:, 1]] = (ent[:, 2] % P).astype(np.int32)
    for r, v in d["rhs"]:
        M[r, ncols] = v % P
    start = 0
    rank = 0
    if STATE.exists():
        z = np.load(STATE)
        M = z["M"]
        start = int(z["start"])
        rank = int(z["rank"])
        print("resumed at column %d, rank %d" % (start, rank), flush=True)
    print(f"[A|b]: {nrows} x {ncols + 1} over F{P}", flush=True)

    aug_pivot = -1
    for c in range(start, ncols + 1):
        nz = np.nonzero(M[rank:, c])[0]
        if len(nz) == 0:
            continue
        r = rank + int(nz[0])
        if r != rank:
            M[[rank, r]] = M[[r, rank]]
        inv = pow(int(M[rank, c]), P - 2, P)
        M[rank] = (M[rank].astype(np.int64) * inv % P).astype(np.int32)
        below = np.nonzero(M[rank + 1:, c])[0] + rank + 1
        if len(below):
            fac = M[below, c].astype(np.int32)[:, None]
            M[below] = (M[below] - fac * M[rank][None, :]) % P
        M[rank + 1:, c] = 0
        if c == ncols:
            aug_pivot = rank
        rank += 1
        if (c + 1) % 100 == 0:
            np.savez(STATE, M=M, start=np.int64(c + 1), rank=np.int64(rank))
            print("  column %d, rank %d, %.0fs" % (c, rank, time.time() - t0), flush=True)

    rankA = rank - 1 if aug_pivot >= 0 else rank
    print("rank(A) = %d of %d columns" % (rankA, ncols), flush=True)
    if aug_pivot >= 0:
        print("the right-hand side is OUTSIDE the image of A: the augmented column "
              "is a pivot at row %d, so rank[A|b] = %d" % (aug_pivot, rank), flush=True)
        witness = M[aug_pivot, :ncols]
        nz = np.nonzero(witness)[0]
        print("the witness row has %d non-zero entries; its first few: %s"
              % (len(nz), [(int(i), int(witness[i])) for i in nz[:5]]), flush=True)
    else:
        print("the right-hand side is INSIDE the image of A: rank[A|b] = rank(A) = %d"
              % rank, flush=True)
        print("=> the inhomogeneous system is CONSISTENT over F%d" % P, flush=True)
    (HERE / ("rank_f%d.json" % P)).write_text(json.dumps({
        "modulus": P, "rank_A": int(rankA), "rank_aug": int(rank),
        "b_outside_image": bool(aug_pivot >= 0),
        "b_inside_image": bool(aug_pivot < 0),
        "witness_row": int(aug_pivot), "seconds": round(time.time() - t0, 1),
    }, indent=1))
    print("done (%.0fs)" % (time.time() - t0), flush=True)


if __name__ == "__main__":
    main()
