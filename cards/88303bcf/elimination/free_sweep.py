#!/usr/bin/env python3
"""A sparse free-row representation of a right-hand-side row, over F101.

Every row of the reduced chart system lies in the span of the rows that carry
no right-hand-side value (the free rows): the free rows span the whole row
space.  A representation

    row_t = sum_j beta_j row_{z_j},     z_j free rows,

is therefore a certificate: the functional lambda = e_t - sum_j beta_j e_{z_j}
annihilates every chart column (y^T A = 0) and its value on the right-hand
side is b_t - sum_j beta_j b_{z_j} = b_t != 0, because every free row carries
a zero right-hand side.

This script finds such a representation with a sweep over F101: at each step
the first non-zero column of the residual is eliminated from every candidate
and the candidate that meets the residual in the most non-zero positions is
selected.  When the residual vanishes the target lies in the span of the
selected rows.

The real numbers are used only to CHOOSE the support.  The exact rational
coefficients, the exact check against all 2516 chart columns and the pairing
with the right-hand side are decided afterwards, over Q, by
exact_lift_witness.py.

    python3 free_sweep.py <target> [max_steps]
"""
import json, sys, time
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
P = 101


def main():
    t0 = time.time()
    target = int(sys.argv[1])
    LIMIT = int(sys.argv[2]) if len(sys.argv) > 2 else 2516
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    if target not in rhs:
        print("the target must carry a right-hand-side value")
        return 1
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, v))

    free = [r for r in range(nrows) if r not in rhs]
    print("target %d (b = %d), free rows %d" % (target, rhs[target], len(free)),
          flush=True)

    C = np.zeros((len(free), ncols), dtype=np.int32)
    pos = {r: i for i, r in enumerate(free)}
    for r, c, v in d["entries"]:
        if r in pos:
            C[pos[r], c] = int(v) % P
    res = np.zeros(ncols, dtype=np.int64)
    for c, v in byrow.get(target, []):
        res[c] = int(v) % P
    print("built (%.0fs)" % (time.time() - t0), flush=True)

    selected = []
    for step in range(LIMIT):
        cols = np.nonzero(res)[0]
        if len(cols) == 0:
            print("  step %d: the residual vanishes (%.0fs)"
                  % (step, time.time() - t0), flush=True)
            break
        c = int(cols[0])
        hit = np.nonzero(C[:, c])[0]
        if len(hit) == 0:
            print("  step %d: no free row carries column %d" % (step, c), flush=True)
            break
        nzmask = res != 0
        scores = np.zeros(len(free), dtype=np.int64)
        sub = C[hit][:, nzmask]
        scores[hit] = (sub != 0).sum(axis=1)
        best = int(hit[int(np.argmax(scores[hit]))])
        r_best = int(free[best])
        inv = pow(int(C[best, c]), P - 2, P)
        f_res = int(res[c]) * inv % P
        res = (res - f_res * C[best].astype(np.int64)) % P
        fac = C[:, c].astype(np.int64) * inv % P
        nzr = np.nonzero(fac)[0]
        upd = (C[nzr].astype(np.int64)
               - fac[nzr][:, None] * C[best].astype(np.int64)[None, :]) % P
        C[nzr] = upd.astype(np.int32)
        C[best] = 0
        selected.append(r_best)
        if step % 100 == 0:
            print("  step %d: pivot col %d, row %d, residual nnz %d (%.0fs)"
                  % (step, c, r_best, int((res != 0).sum()), time.time() - t0),
                  flush=True)
    else:
        print("  step limit reached with residual nnz %d"
              % int((res != 0).sum()), flush=True)

    nnz = int((res != 0).sum())
    print("phase 1: %d rows selected, residual nnz %d (%.0fs)"
          % (len(selected), nnz, time.time() - t0), flush=True)
    if nnz:
        print("the target row is not in the span of the selection")
        return 1
    y = {str(target): 1}
    for r in selected:
        y[str(r)] = 1
    out = {"modulus": P, "target_row": target, "support": sorted(selected),
           "selected": selected, "y": y, "y_dot_b": rhs[target],
           "pool": "free", "steps": len(selected),
           "seconds": round(time.time() - t0, 1)}
    (HERE / ("sparse_null_f101_f%d.json" % target)).write_text(json.dumps(out, indent=1))
    print("wrote sparse_null_f101_f%d.json (%.0fs)"
          % (target, time.time() - t0), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
