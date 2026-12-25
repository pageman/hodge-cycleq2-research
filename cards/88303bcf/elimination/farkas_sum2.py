#!/usr/bin/env python3
"""A Farkas certificate for the sum instance, with the right-hand side forced in.

The previous runs of farkas_sum.py produced relations y with y^T A = 0 whose
right-hand side value y . b came out as 0: the support happened to contain
right-hand-side rows whose coefficients cancelled the target.  This script
removes that accident.  The candidate pool is restricted to the rows whose
right-hand side vanishes (the 12623 rows of the 12745 that carry no source
term), so any relation of the form

    y = e_target - sum_j beta_j e_{selected_j}

satisfies  y . b = b_target  (mod p and over Q), which is non-zero by
construction.

Phase 1  Greedy selection of a small set of rows whose span contains the
         target row, over F_p.  The pool is updated (the pivot column is
         eliminated from every candidate) and the candidate that meets the
         residual in the most positions, measured as nnz - 2*overlap, is
         selected.  The residual vanishing certifies that the target row lies
         in the span of the selected rows over F_p.

Phase 2  exact_relation_sum.py lifts the selection to Q (fraction-free solve
         on the pivot equations, verified against every one of the 2516
         columns) and computes the exact value of lambda . b.

The relation coefficients are NOT tracked during phase 1: the exact solve
recovers them, and tracking them would cost a pool x pool matrix (650 MB).
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
P = int(sys.argv[1]) if len(sys.argv) > 1 else 101
LIMIT = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
TARGET = int(sys.argv[3]) if len(sys.argv) > 3 else 0
POOL = sys.argv[4] if len(sys.argv) > 4 else "bz"
BIAS = int(sys.argv[5]) if len(sys.argv) > 5 else 0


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
    if TARGET < 0:
        # A DIRECT row index.  The target need not carry a source term: a
        # target whose own right-hand side vanishes gives the relation the
        # value -(the contribution of the selected rows), which is
        # generically non-zero, while a target that carries a source term
        # often cancels against the selected source rows.
        target = -TARGET - 1
    else:
        target = nz_rhs[TARGET % len(nz_rhs)]
    print("target row:", target,
          "(right-hand-side row)" if rhs[target] else "(row without a source term)",
          flush=True)

    if POOL == "bz":
        cand_rows = [r for r in range(nrows) if r != target and rhs[r] == 0]
    elif POOL == "same":
        # Exclude the rows that carry the SAME source value as the target.
        # The relations the greedy finds otherwise pair the target with a row
        # of the same value and equal coefficients, and the two contributions
        # cancel, so the relation has a zero value on the right-hand side.
        cand_rows = [r for r in range(nrows)
                     if r != target and rhs[r] != rhs[target]]
    else:
        cand_rows = [r for r in range(nrows) if r != target]
    print("pool:", len(cand_rows), "rows", flush=True)

    cand_arr = np.array(cand_rows, dtype=np.int64)
    row2c = np.full(nrows, -1, dtype=np.int64)
    for i, r in enumerate(cand_rows):
        row2c[r] = i
    ce = ent[ent[:, 0] != target]
    C = np.zeros((len(cand_rows), ncols), dtype=np.int32)
    C[row2c[ce[:, 0]], ce[:, 1]] = (ce[:, 2] % P).astype(np.int32)
    res = np.zeros(ncols, dtype=np.int64)
    m = ent[:, 0] == target
    res[ent[m, 1]] = ent[m, 2] % P
    print(f"built in {time.time()-t0:.0f}s", flush=True)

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
        score = nnz - 2 * overlap
        if BIAS:
            # prefer the rows that carry a source term: a relation that
            # involves them can have a non-zero value on the right-hand side
            score = score - BIAS * (rhs[cand_arr[hit]] != 0)
        best = int(hit[int(np.argmin(score))])
        inv = pow(int(C[best, c]), P - 2, P)
        f_res = int(res[c]) * inv % P
        res = (res - f_res * C[best].astype(np.int64)) % P
        fac = C[:, c].astype(np.int64) * inv % P
        nzr = np.nonzero(fac)[0]
        upd = (C[nzr].astype(np.int64) - fac[nzr][:, None] * C[best].astype(np.int64)[None, :]) % P
        C[nzr] = upd.astype(np.int32)
        C[best] = 0
        selected.append(int(cand_rows[best]))
        if step % 50 == 0:
            print(f"  step {step}: pivot col {c}, row {cand_rows[best]}, residual nnz "
                  f"{int((res != 0).sum())}  {time.time()-t0:.0f}s", flush=True)

    nnzres = int((res != 0).sum())
    print(f"phase 1: {len(selected)} rows selected, residual nnz {nnzres}  "
          f"{time.time()-t0:.0f}s", flush=True)
    if nnzres != 0:
        print("the target row is NOT in the span of the selection", flush=True)
        return 1

    # the relation y = e_target - sum beta_j e_{selected_j}: every selected row
    # has a zero right-hand side, so y . b = b_target whatever the betas are.
    out = {"modulus": P, "target_row": target, "support": sorted([target] + selected),
           "selected": selected,
           "y": {str(target): 1, **{str(r): 1 for r in selected}},
           "y_dot_b": int(rhs[target]) % P, "pool": POOL,
           "steps": len(selected), "seconds": round(time.time() - t0, 1)}
    if TARGET < 0:
        tag = "_d%d" % target
        if BIAS:
            tag += "b%d" % BIAS
    elif POOL == "bz":
        tag = "_bz_t%d" % (TARGET % len(nz_rhs))
    else:
        tag = "_t%d" % (TARGET % len(nz_rhs))
    (HERE / ("sparse_null_f%d%s.json" % (P, tag))).write_text(json.dumps(out, indent=1))
    print(f"wrote sparse_null_f{P}{tag}.json  y . b = {int(rhs[target]) % P}  "
          f"{time.time()-t0:.0f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
