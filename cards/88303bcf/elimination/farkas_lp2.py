#!/usr/bin/env python3
"""Sparsify the L1 Farkas certificate by iterative reweighting.

The plain L1 program returns a vertex solution, whose support is as large as
the number of equality constraints.  Iterative reweighting (the convex
analogue of OMP) fixes that: solve the same program with the objective

    sum_i w_i |z_i|,    w_i = 1 / (|z_i| + eps)

starting from the previous solution.  Each round the coordinates that carried
the weight are pushed down, and the support shrinks.  The rows may also be
restricted to the previous support, which keeps the program small.

Every round is a FLOAT program and only chooses a support; the certificate
itself is produced and verified over the rationals by exact_farkas.py.

    python3 farkas_lp2.py <in.json> [rounds] [time_limit] [rows:all|support]
"""
import json
import sys
import time
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent
SYSTEM = HERE / "system_f101.json"


def load_system():
    d = json.loads(SYSTEM.read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    ent = np.array(d["entries"], dtype=np.int64)
    rhs = np.zeros(nrows, dtype=np.int64)
    for r, v in d["rhs"]:
        rhs[r] = v
    return nrows, ncols, ent, rhs


def main():
    t0 = time.time()
    src = json.loads((HERE / sys.argv[1]).read_text())
    rounds = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    tl = float(sys.argv[3]) if len(sys.argv) > 3 else 600.0
    rowmode = sys.argv[4] if len(sys.argv) > 4 else "support"

    nrows, ncols, ent, rhs = load_system()
    keep = np.zeros(nrows, dtype=bool)
    keep[[int(r) for r in src["support_rows"]]] = True
    zfull = np.zeros(nrows)
    for r, v in zip(src["support_rows"], src["z"]):
        zfull[int(r)] = v

    best = None
    for rd in range(rounds):
        if rowmode == "support" and rd > 0:
            keep = np.zeros(nrows, dtype=bool)
            keep[np.nonzero(np.abs(zfull) > 0)[0]] = True
        sel = np.nonzero(keep)[0]
        m = len(sel)
        pos = -np.ones(nrows, dtype=np.int64)
        pos[sel] = np.arange(m)
        e = ent[keep[ent[:, 0]]]
        At = sp.csc_matrix((e[:, 2].astype(np.float64),
                            (e[:, 1], pos[e[:, 0]])), shape=(ncols, m))
        bt = sp.csc_matrix((rhs[sel].astype(np.float64),
                            (np.zeros(m, dtype=np.int64), np.arange(m))),
                           shape=(1, m))
        Aeq = sp.vstack([sp.hstack([At, -At], format="csc"),
                         sp.hstack([bt, -bt], format="csc")], format="csc")
        beq = np.zeros(ncols + 1)
        beq[ncols] = 1.0

        w = 1.0 / (np.abs(zfull[sel]) + 1e-9)
        w = w / w.max()
        c = np.concatenate([w, w])
        res = linprog(c, A_eq=Aeq, b_eq=beq, bounds=(0, None), method="highs",
                      options={"time_limit": tl, "presolve": True})
        print("round %d: rows %d, status %s (%.0fs)" % (rd, m, res.status,
                                                        time.time() - t0), flush=True)
        if res.x is None:
            print(res.message, flush=True)
            break
        z = res.x[:m] - res.x[m:]
        scale = max(np.abs(z).max(), 1e-12)
        sup = np.nonzero(np.abs(z) > 1e-7 * scale)[0]
        resid = float(np.abs(Aeq.dot(res.x)[:ncols]).max())
        pairing = float(rhs[sel].astype(np.float64).dot(z))
        print("   support %d rows, max|A^T z| %.3g, pairing %.12g"
              % (len(sup), resid, pairing), flush=True)
        znew = np.zeros(nrows)
        znew[sel] = z
        zfull = znew
        if best is None or len(sup) < best[0]:
            best = (len(sup), [int(sel[i]) for i in sup],
                    [float(z[i]) for i in sup], pairing, resid)
        if len(sup) <= 2:
            break

    if best is None:
        print("no solution")
        return 1
    out = {
        "support_rows": best[1],
        "z": best[2],
        "pairing_float": best[3],
        "residual_max": best[4],
        "rhs_support": {str(r): int(rhs[r]) for r in best[1]},
        "seconds": round(time.time() - t0, 1),
    }
    name = "farkas_lp2_%s.json" % src.get("mode", "x").replace(":", "_")
    (HERE / name).write_text(json.dumps(out, indent=1))
    print("best support: %d rows -> %s" % (best[0], name), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
