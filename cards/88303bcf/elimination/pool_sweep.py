#!/usr/bin/env python3
"""A sparse relation with a chosen pool of rows, over F101.

The pool is the rows that carry no right-hand side (the free rows), together
with a chosen list of right-hand-side rows.  The sweep expresses the target
row in the span of the pool; the relation it yields is

    row_t = sum_j c_j row_{z_j},

and the value of the relation on the right-hand side is

    b_t - sum_j c_j b_{z_j},

which is NON-ZERO exactly when the relation uses a right-hand-side row with a
coefficient that does not match the right-hand-side ratio.  The exact rational
coefficients, the check against all 2516 chart columns and the pairing are
decided over Q afterwards, by exact_lift_witness.py.

    python3 pool_sweep.py <target> <tag> <extra rows, comma separated> [max_steps]
"""
import json, sys, time
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
P = 101


def main():
    t0 = time.time()
    target = int(sys.argv[1])
    tag = sys.argv[2]
    extra = [int(x) for x in sys.argv[3].split(",") if x.strip()]
    LIMIT = int(sys.argv[4]) if len(sys.argv) > 4 else 2516
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    if target not in rhs:
        print("the target must carry a right-hand-side value")
        return 1
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, v))

    pool = [r for r in range(nrows) if r not in rhs]
    pool += [r for r in extra if r in rhs]
    print("target %d (b = %d), pool %d rows (%d right-hand-side rows)"
          % (target, rhs[target], len(pool), len(extra)), flush=True)

    pos = {r: i for i, r in enumerate(pool)}
    C = np.zeros((len(pool), ncols), dtype=np.int32)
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
            print("  step %d: no pool row carries column %d" % (step, c), flush=True)
            break
        nzmask = res != 0
        scores = np.zeros(len(pool), dtype=np.int64)
        sub = C[hit][:, nzmask]
        scores[hit] = (sub != 0).sum(axis=1)
        best = int(hit[int(np.argmax(scores[hit]))])
        r_best = int(pool[best])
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
        if step % 50 == 0:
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
           "pool": "free+%s" % ",".join(str(r) for r in extra),
           "steps": len(selected), "seconds": round(time.time() - t0, 1)}
    (HERE / ("sparse_null_f101%s.json" % tag)).write_text(json.dumps(out, indent=1))
    print("wrote sparse_null_f101%s.json (%.0fs)"
          % (tag, time.time() - t0), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
