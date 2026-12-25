#!/usr/bin/env python3
"""The free-row expression of a combination of right-hand-side rows.

The quotient computation (quotient_space.py) finds the relations among the
right-hand-side rows modulo the span W of the right-hand-side-free rows, and
reports the pairing of each of them.  A relation with a non-zero pairing is
a Farkas certificate once the combination

    sum_t lambda_t A_t

is written as a combination of the ORIGINAL free rows.

This script does that write-down: it takes a relation (the rows and their
coefficients), builds the target vector sum_t lambda_t A_t, and expresses it
in the span of the right-hand-side-free rows by the same greedy elimination
that search_shadow.py uses, tracking the combinations exactly.

The result is a relation of the reduced system with the same pairing and a
support that the Lean packaging can carry.

    python3 pursuit_combination.py <relation.json> [index] [max_steps]
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent


def main():
    t0 = time.time()
    rel = json.loads((HERE / sys.argv[1]).read_text())
    idx = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    LIMIT = int(sys.argv[3]) if len(sys.argv) > 3 else 800
    P = int(rel.get("modulus", 101))

    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    ent = np.array(d["entries"], dtype=np.int64)
    rhs = np.zeros(nrows, dtype=np.int64)
    for r, v in d["rhs"]:
        rhs[r] = v % P

    lam = {int(t): int(w) % P for t, w in rel["relations"][idx]["rows"].items()}
    print("relation %d: rows %s, pairing %d"
          % (idx, sorted(lam), rel["relations"][idx]["y_dot_b"]), flush=True)

    tgt = np.zeros(ncols, dtype=np.int64)
    for t, w in lam.items():
        mm = ent[:, 0] == t
        np.add.at(tgt, ent[mm, 1], (w * ent[mm, 2]) % P)
    tgt %= P
    pairing = sum(w * int(rhs[t]) for t, w in lam.items()) % P
    print("the target has %d non-zero entries, pairing %d"
          % (int((tgt != 0).sum()), pairing), flush=True)

    free = [r for r in range(nrows) if rhs[r] == 0]
    fidx = np.zeros(nrows, dtype=np.int64)
    for i, r in enumerate(free):
        fidx[r] = i
    fe = ent[np.isin(ent[:, 0], free)]
    C = np.zeros((len(free), ncols), dtype=np.int32)
    C[fidx[fe[:, 0]], fe[:, 1]] = (fe[:, 2] % P).astype(np.int32)
    res = tgt.copy()
    V = np.zeros((len(free), LIMIT + 1), dtype=np.int32)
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
            print("step %d: no free row carries column %d" % (step, c), flush=True)
            break
        nzmask = res != 0
        overlap = (C[hit][:, nzmask] != 0).sum(axis=1).astype(np.int64)
        nnz = (C[hit] != 0).sum(axis=1).astype(np.int64)
        score = nnz - 2 * overlap
        best = int(hit[int(np.argmin(score))])
        r_best = int(free[best])
        inv = pow(int(C[best, c]) % P, P - 2, P)
        f_res = int(res[c]) * inv % P
        vb = V[best].astype(np.int64).copy()
        res = (res - f_res * C[best].astype(np.int64)) % P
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
    print("%d rows selected, residual nnz %d  (%.0fs)"
          % (k, nnzres, time.time() - t0), flush=True)
    if nnzres:
        print("the combination is NOT in the span of the free rows")
        return 1

    G = np.zeros((k, ncols), dtype=np.int32)
    for i, r in enumerate(selected):
        mm = ent[:, 0] == r
        G[i, ent[mm, 1]] = (ent[mm, 2] % P).astype(np.int32)
    bad = 0
    for c in range(ncols):
        s = int(tgt[c])
        for i in range(k):
            if R[i]:
                s -= int(R[i]) * int(G[i, c])
        if s % P:
            bad += 1
    print("columns checked: %d, failures: %d" % (ncols, bad), flush=True)
    if bad:
        print("the tracked relation does not hold on every column")
        return 1

    out = {
        "modulus": P,
        "relation": {str(t): w for t, w in lam.items()},
        "selected": selected,
        "pivot_columns": pivcols,
        "R": [int(R[i]) for i in range(k)],
        "support_size": k + len(lam),
        "y_dot_b": int(pairing),
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / ("combination_candidate_%d.json" % idx)).write_text(json.dumps(out, indent=1))
    print("wrote combination_candidate_%d.json" % idx, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
