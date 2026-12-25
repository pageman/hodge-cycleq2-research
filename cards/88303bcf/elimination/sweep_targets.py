#!/usr/bin/env python3
"""Sweep the modular pursuit over several right-hand-side targets.

The pursuit of search_shadow.py expresses a right-hand-side row in the span of
a few other rows of the reduced system.  For the target 884 it lands on the
partner 8042, whose right-hand-side value is the same (144), so the pairing
cancels.  A target whose right-hand-side value occurs only once has no such
partner: any partner the pursuit picks carries a different value, and the
pairing cannot cancel.

This driver runs the pursuit for a list of targets and reports, for each, the
size of the support and the value of the pairing.

    python3 sweep_targets.py [target ...]
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent


def pursuit(d, ent, rhs, target, P=101, LIMIT=800, freeonly=False):
    nrows, ncols = d["nrows"], d["ncols"]
    m = ent[:, 0] == target
    tgt = np.zeros(ncols, dtype=np.int64)
    tgt[ent[m, 1]] = ent[m, 2] % P
    if freeonly:
        cand_rows = [r for r in range(nrows) if r != target and rhs[r] == 0]
    else:
        cand_rows = [r for r in range(nrows) if r != target]
    idx = np.full(nrows, -1, dtype=np.int64)
    for i, r in enumerate(cand_rows):
        idx[r] = i
    ce = ent[ent[:, 0] != target]
    C = np.zeros((len(cand_rows), ncols), dtype=np.int32)
    C[idx[ce[:, 0]], ce[:, 1]] = (ce[:, 2] % P).astype(np.int32)
    res = tgt.copy()
    V = np.zeros((len(cand_rows), LIMIT + 1), dtype=np.int32)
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
            return None
        nzmask = res != 0
        overlap = (C[hit][:, nzmask] != 0).sum(axis=1).astype(np.int64)
        nnz = (C[hit] != 0).sum(axis=1).astype(np.int64)
        score = nnz - 2 * overlap
        best = int(hit[int(np.argmin(score))])
        r_best = int(cand_rows[best])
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
    if int((res != 0).sum()):
        return None
    k = len(selected)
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
    pairing = (int(rhs[target]) - sum(int(R[i]) * int(rhs[selected[i]])
                                     for i in range(k))) % P
    return {"target": target, "selected": selected, "pivot_columns": pivcols,
            "R": [int(R[i]) for i in range(k)], "support_size": k + 1,
            "y_dot_b": int(pairing), "failures": bad}


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    ent = np.array(d["entries"], dtype=np.int64)
    rhs = np.zeros(d["nrows"], dtype=np.int64)
    for r, v in d["rhs"]:
        rhs[r] = v % 101
    targets = [int(x) for x in sys.argv[1:]]
    for t in targets:
        if rhs[t] == 0:
            print("row %d carries no right-hand side" % t, flush=True)
            continue
        t1 = time.time()
        res = pursuit(d, ent, rhs, t)
        if res is None:
            print("target %5d (b = %5d): the pursuit did not converge  (%.0fs)"
                  % (t, rhs[t], time.time() - t1), flush=True)
            continue
        partners = [(r, int(rhs[r])) for i, r in enumerate(res["selected"])
                    if rhs[r] and res["R"][i]]
        print("target %5d (b = %5d): support %4d, failures %d, pairing %3d  "
              "partners %s  (%.0fs)"
              % (t, rhs[t], res["support_size"], res["failures"], res["y_dot_b"],
                 partners[:6], time.time() - t1), flush=True)
        out = {"modulus": 101, "target_row": t, "target_b": int(rhs[t]),
               "selected": res["selected"], "pivot_columns": res["pivot_columns"],
               "R": res["R"], "support_size": res["support_size"],
               "y_dot_b": res["y_dot_b"], "seconds": round(time.time() - t1, 1)}
        (HERE / ("shadow_candidate_%d.json" % t)).write_text(json.dumps(out, indent=1))
    print("done (%.0fs)" % (time.time() - t0), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
