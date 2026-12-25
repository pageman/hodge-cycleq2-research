#!/usr/bin/env python3
"""Greedy relation search with the sibling card's scoring.

Card cbdcdbc9 converged with the scoring "the candidate that meets the
residual in the MOST positions" (the residual cancels where the candidate
agrees with it).  The heuristic tried earlier on this card ("fewest new
positions") makes the residual GROW, and every relation it produced had a
zero value on the right-hand side.

The pool matters as much as the scoring here: this card's right-hand side
has 122 non-zero rows, so a relation drawn from the general pool can cancel
the target's own value exactly.  Pool "bz" restricts the candidates to the
rows whose right-hand side vanishes, in which case ANY relation that
expresses the target has value exactly b(target) -- no cancellation is
possible, over any field.

    python3 farkas_bz3.py <target-row> <pool:bz|same|all> [limit]
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
P = 101


def main():
    t0 = time.time()
    target = int(sys.argv[1])
    pool = sys.argv[2] if len(sys.argv) > 2 else "bz"
    limit = int(sys.argv[3]) if len(sys.argv) > 3 else 6000
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    ent = np.array(d["entries"], dtype=np.int64)
    rhs = np.zeros(nrows, dtype=np.int64)
    for r, v in d["rhs"]:
        rhs[r] = v % P
    print("A: %d x %d, %d nonzeros" % (nrows, ncols, len(ent)), flush=True)

    if pool == "bz":
        cand = [r for r in range(nrows) if r != target and rhs[r] == 0]
    elif pool == "same":
        cand = [r for r in range(nrows) if r != target and rhs[r] != rhs[target]]
    else:
        cand = [r for r in range(nrows) if r != target]
    print("target %d (rhs %d), pool %s: %d rows"
          % (target, int(rhs[target]), pool, len(cand)), flush=True)

    row2c = np.full(nrows, -1, dtype=np.int64)
    for i, r in enumerate(cand):
        row2c[r] = i
    ce = ent[ent[:, 0] != target]
    C = np.zeros((len(cand), ncols), dtype=np.int32)
    C[row2c[ce[:, 0]], ce[:, 1]] = (ce[:, 2] % P).astype(np.int32)
    res = np.zeros(ncols, dtype=np.int64)
    m = ent[:, 0] == target
    res[ent[m, 1]] = ent[m, 2] % P
    print("built in %.0fs, residual nnz %d" % (time.time() - t0, int((res != 0).sum())),
          flush=True)

    selected = []
    for step in range(limit):
        cols = np.nonzero(res)[0]
        if len(cols) == 0:
            break
        c = int(cols[0])
        hit = np.nonzero(C[:, c])[0]
        if len(hit) == 0:
            print("step %d: no candidate carries column %d" % (step, c), flush=True)
            break
        nzmask = res != 0
        overlap = (C[hit][:, nzmask] != 0).sum(axis=1).astype(np.int64)
        nnz = (C[hit] != 0).sum(axis=1).astype(np.int64)
        # the sibling's scoring: the candidate that meets the residual in the
        # most positions; ties broken towards the sparser row
        best = int(hit[int(np.lexsort((nnz, -overlap))[0])])
        inv = pow(int(C[best, c]), P - 2, P)
        f_res = int(res[c]) * inv % P
        res = (res - f_res * C[best].astype(np.int64)) % P
        fac = C[:, c].astype(np.int64) * inv % P
        nzr = np.nonzero(fac)[0]
        upd = (C[nzr].astype(np.int64) - fac[nzr][:, None] * C[best].astype(np.int64)[None, :]) % P
        C[nzr] = upd.astype(np.int32)
        C[best] = 0
        selected.append(int(cand[best]))
        if step % 50 == 0:
            print("  step %d: pivot col %d, row %d, residual nnz %d  %.0fs"
                  % (step, c, cand[best], int((res != 0).sum()), time.time() - t0),
                  flush=True)

    nnzres = int((res != 0).sum())
    print("phase 1: %d rows selected, residual nnz %d  %.0fs"
          % (len(selected), nnzres, time.time() - t0), flush=True)
    if nnzres != 0:
        print("the target row is NOT in the span of the selection")
        return 1
    out = {"modulus": P, "target_row": target, "support": sorted([target] + selected),
           "selected": selected,
           "y": {str(target): 1, **{str(r): 1 for r in selected}},
           "y_dot_b": int(rhs[target]) % P, "pool": pool,
           "steps": len(selected), "seconds": round(time.time() - t0, 1)}
    (HERE / ("sparse_null_f101_d%d_%s.json" % (target, pool))).write_text(json.dumps(out, indent=1))
    print("wrote sparse_null_f101_d%d_%s.json" % (target, pool), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
