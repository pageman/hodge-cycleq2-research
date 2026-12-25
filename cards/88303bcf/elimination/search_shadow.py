#!/usr/bin/env python3
"""A sparse left null vector of the sum instance's reduced chart system.

The reduced system of card 88303bcf is A (12745 rows x 2516 columns): the
rows are the degree-22 monomials of sixth-root character 1, the columns are
the reduced chart-divergence values of the 2516 unknowns, and the right-hand
side b is the reduced source term red(S0^2 * 4 * sparseSource).

A functional lambda on the 12745 rows with

    lambda . A[:, m] = 0   for every unknown m        (the chart condition)
    lambda . b != 0                                  (the obstruction)

is a Farkas certificate of the instance.  If its support is one right-hand-side
row t and rows on which the right-hand side vanishes, then

    lambda = e_t - sum(beta_i e_{z_i}),   lambda . b = b_t != 0,

because every z_i carries b = 0: the pairing cannot be cancelled.

This script SEARCHES for such a lambda over the field F_p (p = 101 by
default).  The right-hand-side row t is expressed in the span of a small set
of other rows by a greedy elimination whose score is the change of the
residual's support size (nnz - 2 * overlap): the earlier greedy, which
maximised the overlap alone, let the residual grow as fast as it shrank.

The combinations are tracked exactly, so the relation that comes out is

    A[t] = sum_i R_i A[sel_i]   over F_p,

and it is verified against EVERY one of the 2516 columns before anything is
written down.  The exact rational lift is a separate script
(exact_shadow.py), because a relation over a prime need not lift over Q.

    python3 search_shadow.py [target_row] [modulus] [max_steps]
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent


def main():
    t0 = time.time()
    target = int(sys.argv[1]) if len(sys.argv) > 1 else 884
    P = int(sys.argv[2]) if len(sys.argv) > 2 else 101
    LIMIT = int(sys.argv[3]) if len(sys.argv) > 3 else 800
    POOL = sys.argv[4] if len(sys.argv) > 4 else "all"
    FREEONLY = POOL == "free"
    SAMEB = POOL == "nob"

    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    ent = np.array(d["entries"], dtype=np.int64)
    rhs = np.zeros(nrows, dtype=np.int64)
    for r, v in d["rhs"]:
        rhs[r] = v % P
    nz_rhs = [int(i) for i in np.nonzero(rhs)[0]]
    print("A: %d x %d, %d nonzeros, mod %d" % (nrows, ncols, len(ent), P),
          flush=True)
    if target not in nz_rhs:
        print("row %d carries no right-hand-side value" % target)
        return 1
    print("target row %d, b = %d, %d right-hand-side rows"
          % (target, int(rhs[target]), len(nz_rhs)), flush=True)

    m = ent[:, 0] == target
    tgt = np.zeros(ncols, dtype=np.int64)
    tgt[ent[m, 1]] = ent[m, 2] % P

    if FREEONLY:
        cand_rows = [r for r in range(nrows) if r != target and rhs[r] == 0]
    elif SAMEB:
        # drop the right-hand-side rows that carry the same value as the
        # target: the pursuit must then take a partner with a different value,
        # and the pairing can no longer cancel.
        cand_rows = [r for r in range(nrows)
                     if r != target and (rhs[r] == 0 or rhs[r] != rhs[target])]
    else:
        cand_rows = [r for r in range(nrows) if r != target]
    idx = np.full(nrows, -1, dtype=np.int64)
    for i, r in enumerate(cand_rows):
        idx[r] = i
    ce = ent[ent[:, 0] != target]
    C = np.zeros((len(cand_rows), ncols), dtype=np.int32)
    C[idx[ce[:, 0]], ce[:, 1]] = (ce[:, 2] % P).astype(np.int32)
    res = tgt.copy()
    print("candidates %d rows%s, built in %.0fs"
          % (len(cand_rows),
             " (right-hand-side-free only)" if FREEONLY
             else (" (no same-value partner)" if SAMEB else ""),
             time.time() - t0), flush=True)

    # V[i, j] = the coefficient of the j-th selected row in the current row i,
    # so that C[i] = A_orig[cand_rows[i]] - sum_j V[i, j] * A_orig[sel_j].
    V = np.zeros((len(cand_rows), LIMIT + 1), dtype=np.int32)
    # R[k] = the coefficient of the k-th selected row in the residual.
    R = np.zeros(LIMIT + 1, dtype=np.int64)

    selected = []
    pivcols = []
    for step in range(LIMIT):
        cols = np.nonzero(res)[0]
        if len(cols) == 0:
            break
        c = int(cols[0])
        hit = np.nonzero(C[:, c])[0]
        if len(hit) == 0:
            print("step %d: no candidate carries column %d" % (step, c),
                  flush=True)
            break
        nzmask = res != 0
        overlap = (C[hit][:, nzmask] != 0).sum(axis=1).astype(np.int64)
        nnz = (C[hit] != 0).sum(axis=1).astype(np.int64)
        score = nnz - 2 * overlap
        best = int(hit[int(np.argmin(score))])
        r_best = int(cand_rows[best])
        inv = pow(int(C[best, c]) % P, P - 2, P)
        f_res = int(res[c]) * inv % P

        # the residual: res' = res - f_res * C[best]
        vb = V[best].astype(np.int64).copy()
        res = (res - f_res * C[best].astype(np.int64)) % P
        # the coefficients of the residual over the selected rows
        R[:step] = (R[:step] - f_res * vb[:step]) % P
        R[step] = f_res % P

        fac = C[:, c].astype(np.int64) * inv % P
        nzr = np.nonzero(fac)[0]
        upd = (C[nzr].astype(np.int64)
               - fac[nzr][:, None] * C[best].astype(np.int64)[None, :]) % P
        C[nzr] = upd.astype(np.int32)
        V[nzr, :step] = (V[nzr, :step].astype(np.int64)
                         - fac[nzr][:, None] * vb[None, :step]) % P
        V[nzr, step] = fac[nzr].astype(np.int32)
        V[best] = 0
        C[best] = 0
        selected.append(r_best)
        pivcols.append(c)
        if step % 50 == 0:
            print("  step %d: pivot col %d, row %d, residual nnz %d  (%.0fs)"
                  % (step, c, r_best, int((res != 0).sum()), time.time() - t0),
                  flush=True)

    nnzres = int((res != 0).sum())
    k = len(selected)
    print("phase 1: %d rows selected, residual nnz %d  (%.0fs)"
          % (k, nnzres, time.time() - t0), flush=True)
    if nnzres != 0:
        print("the target row is NOT in the span of the selection", flush=True)
        return 1

    # the relation, in terms of the ORIGINAL rows:
    #   A[target] = sum_i R[i] * A[selected[i]]   over F_p
    G = np.zeros((k, ncols), dtype=np.int32)
    for i, r in enumerate(selected):
        mm = ent[:, 0] == r
        G[i, ent[mm, 1]] = (ent[mm, 2] % P).astype(np.int32)

    bad = 0
    first = []
    for c in range(ncols):
        s = int(tgt[c])
        for i in range(k):
            if R[i]:
                s -= int(R[i]) * int(G[i, c])
        if s % P:
            bad += 1
            if len(first) < 3:
                first.append((c, s))
    print("columns checked: %d, failures: %d" % (ncols, bad), flush=True)
    if bad:
        print("the tracked relation does not hold on every column", flush=True)
        for c, v in first:
            print("   column %d: residual %d" % (c, v))
        return 1

    pairing = (int(rhs[target]) - sum(int(R[i]) * int(rhs[selected[i]])
                                     for i in range(k))) % P
    print("support %d rows, lambda . b = %d (mod %d)  (%.0fs)"
          % (k + 1, pairing, P, time.time() - t0), flush=True)

    out = {
        "modulus": P,
        "target_row": target,
        "target_b": int(rhs[target]),
        "selected": selected,
        "pivot_columns": pivcols,
        "R": [int(R[i]) for i in range(k)],
        "support_size": k + 1,
        "y_dot_b": int(pairing),
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / ("shadow_candidate_%d.json" % target)).write_text(json.dumps(out, indent=1))
    print("wrote shadow_candidate_%d.json" % target, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
