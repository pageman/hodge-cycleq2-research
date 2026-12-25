#!/usr/bin/env python3
"""An L1-minimal Farkas certificate of the sum instance.

The reduced chart system is A (12745 x 2516) with b the reduced right-hand
side.  A Farkas certificate is a functional z on the 12745 rows with

    z . A = 0     (every column: the chart condition)
    z . b != 0   (the obstruction)

The greedy pursuit of search_shadow.py expresses ONE right-hand-side row in
the span of other rows and needs as many steps as the rank of the system, so
its certificates are huge.  This script instead asks for the L1-smallest
functional with the same two properties, which is the standard convex proxy
for a sparse certificate:

    minimise  sum_i (t_i^+ + t_i^-)
    subject to A^T (t^+ - t^-) = 0,   b^T (t^+ - t^-) = 1,   t^+, t^- >= 0

The pairing is NORMALISED to 1 by the last constraint, so the solution is a
genuine certificate (rescaling it back is trivial).  Only the float solution
is used to CHOOSE a support; the certificate itself is later produced over the
rationals and verified exactly.

    python3 farkas_lp.py [all|rand:N|shadow] [time_limit_s]
"""
import json
import sys
import time
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent


def load():
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    ent = np.array(d["entries"], dtype=np.int64)
    rhs = np.zeros(nrows, dtype=np.int64)
    for r, v in d["rhs"]:
        rhs[r] = v
    return nrows, ncols, ent, rhs


def main():
    t0 = time.time()
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    tl = float(sys.argv[2]) if len(sys.argv) > 2 else 1200.0
    nrows, ncols, ent, rhs = load()
    print("A: %d x %d, %d nonzeros, %d right-hand-side rows"
          % (nrows, ncols, len(ent), int((rhs != 0).sum())), flush=True)

    keep = np.ones(nrows, dtype=bool)
    if mode.startswith("rand:"):
        k = int(mode.split(":")[1])
        rng = np.random.default_rng(20261225)
        free = np.nonzero(rhs == 0)[0]
        pick = rng.choice(free, size=min(k, len(free)), replace=False)
        keep = np.zeros(nrows, dtype=bool)
        keep[pick] = True
        keep[rhs != 0] = True
    elif mode == "shadow":
        sup = set()
        for j in range(10):
            f = HERE.parent.parent / "cards" / "3f8b747a" / "elimination" / ("shadow_J%d.json" % j)
            if f.exists():
                d = json.loads(f.read_text())
                for key in ("selected", "rows"):
                    if key in d:
                        for v in d[key]:
                            sup.add(int(v[0] if isinstance(v, list) else v))
        keep = np.zeros(nrows, dtype=bool)
        for r in sup:
            if 0 <= r < nrows:
                keep[r] = True
        keep[rhs != 0] = True

    sel = np.nonzero(keep)[0]
    m = len(sel)
    pos = -np.ones(nrows, dtype=np.int64)
    pos[sel] = np.arange(m)
    e = ent[keep[ent[:, 0]]]
    print("rows kept: %d (of %d), entries %d" % (m, nrows, len(e)), flush=True)

    # A^T (2516 x m) and b^T (1 x m)
    At = sp.csc_matrix((e[:, 2].astype(np.float64),
                        (e[:, 1], pos[e[:, 0]])), shape=(ncols, m))
    bt = sp.csc_matrix((rhs[sel].astype(np.float64),
                        (np.zeros(m, dtype=np.int64), np.arange(m))), shape=(1, m))

    # variables x = [t^+ ; t^-]
    Aeq = sp.hstack([At, -At], format="csc")
    Aeq = sp.vstack([Aeq, sp.hstack([bt, -bt], format="csc")], format="csc")
    beq = np.zeros(ncols + 1)
    beq[ncols] = 1.0
    c = np.ones(2 * m)
    print("LP: %d variables, %d equality constraints, %.0fs limit"
          % (2 * m, ncols + 1, tl), flush=True)

    res = linprog(c, A_eq=Aeq, b_eq=beq, bounds=(0, None), method="highs",
                  options={"time_limit": tl, "presolve": True})
    print("status %s after %.0fs" % (res.status, time.time() - t0), flush=True)
    if res.x is None:
        print(res.message, flush=True)
        return 1
    z = res.x[:m] - res.x[m:]
    scale = max(abs(z).max(), 1e-12)
    tol = 1e-7 * scale
    sup = np.nonzero(np.abs(z) > tol)[0]
    print("||z||_1 = %.6g, support %d rows (%.3f%%)"
          % (np.abs(z).sum(), len(sup), 100.0 * len(sup) / m), flush=True)
    r1 = Aeq.dot(res.x)[:ncols]
    print("max |A^T z| = %.3g, b^T z = %.12g" % (np.abs(r1).max(),
          float(bt.dot(z.reshape(1, m) if False else z))), flush=True)
    pairing = float(rhs[sel].astype(np.float64).dot(z))
    print("pairing z . b = %.12g" % pairing, flush=True)

    out = {
        "mode": mode,
        "support_rows": [int(sel[i]) for i in sup],
        "z": [float(z[i]) for i in sup],
        "rhs_support": {int(sel[i]): int(rhs[sel[i]]) for i in sup},
        "pairing_float": pairing,
        "residual_max": float(np.abs(r1).max()),
        "seconds": round(time.time() - t0, 1),
    }
    name = "farkas_lp_%s.json" % mode.replace(":", "_")
    (HERE / name).write_text(json.dumps(out, indent=1))
    print("wrote", name, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
