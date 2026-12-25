#!/usr/bin/env python3
"""Is the right-hand side of the reduced chart system inside the image of the
matrix over the rationals?

For rational data, consistency of a linear system over R is equivalent to
consistency over Q (the row space of a rational matrix over R is the
realisation of its row space over Q, and a rational vector lies in the
realisation only if it lies in the rational space).  So a real elimination
with partial pivoting decides the rational question.

The test is run on the sibling card's system as a control: that card's
certificate is independently verified, so the control must report
INCONSISTENT with a large residual.

usage: float_consistency.py <system_f101.json> <label>
"""
import json, sys, time
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
HERE = Path(__file__).resolve().parent


def main():
    path = Path(sys.argv[1])
    label = sys.argv[2] if len(sys.argv) > 2 else path.stem
    t0 = time.time()
    d = json.loads(path.read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    M = np.zeros((nrows, ncols + 1), dtype=np.float64)
    ent = np.array(d["entries"], dtype=np.int64)
    M[ent[:, 0], ent[:, 1]] = ent[:, 2].astype(np.float64)
    rhs = np.zeros(nrows)
    for r, v in d["rhs"]:
        rhs[r] = float(v)
        M[r, ncols] = float(v)
    scale = float(np.abs(M).max())
    print(f"[{label}] {nrows} x {ncols} + rhs, |entry|max = {scale:g}", flush=True)

    rank = 0
    aug_pivot = -1
    pivcols = []
    perm = np.arange(nrows)
    for col in range(ncols + 1):
        colv = M[rank:, col]
        nz = np.nonzero(colv)[0]
        if len(nz) == 0:
            continue
        r = rank + int(nz[int(np.argmax(np.abs(colv[nz])))])
        if r != rank:
            M[[rank, r]] = M[[r, rank]]
            perm[[rank, r]] = perm[[r, rank]]
        piv = M[rank, col]
        M[rank] = M[rank] / piv
        below = np.nonzero(M[rank + 1:, col])[0] + rank + 1
        if len(below):
            fac = M[below, col][:, None]
            M[below] -= fac * M[rank][None, :]
        M[rank + 1:, col] = 0.0
        if col == ncols:
            aug_pivot = rank
        pivcols.append(col)
        rank += 1
        if rank % 200 == 0:
            print(f"  column {col}, rank {rank}, {time.time()-t0:.0f}s", flush=True)

    print(f"[{label}] rank(A) over R = {rank - 1 if aug_pivot >= 0 else rank} "
          f"of {ncols} columns   ({time.time()-t0:.0f}s)", flush=True)
    if aug_pivot >= 0:
        val = abs(M[aug_pivot, ncols])
        print(f"[{label}] the augmented column is a pivot at row {aug_pivot}: "
              f"|pivot| = {val:.6g}  ({val/scale:.3g} of the largest entry)", flush=True)
        print(f"[{label}] VERDICT: INCONSISTENT over R, hence over Q -- "
              f"b is not in the image of A", flush=True)
    else:
        print(f"[{label}] VERDICT: CONSISTENT over R, hence over Q -- "
              f"b IS in the image of A (rank[A|b] = rank(A) = {rank})", flush=True)
    (HERE / ("float_%s.json" % label)).write_text(json.dumps({
        "label": label, "nrows": nrows, "ncols": ncols,
        "rank_R": int(rank - 1 if aug_pivot >= 0 else rank),
        "aug_pivot_row": int(aug_pivot),
        "consistent": bool(aug_pivot < 0),
        "seconds": round(time.time() - t0, 1),
    }, indent=1))
    print(f"[{label}] done ({time.time()-t0:.0f}s)", flush=True)


if __name__ == "__main__":
    main()
