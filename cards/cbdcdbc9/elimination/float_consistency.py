#!/usr/bin/env python3
"""Is the target row in the REAL (hence rational) span of a candidate support?

If the rational row target lies in the span over R of a set of rational rows,
it lies in their span over Q as well (Q^n is dense in R^n and the span of
rational vectors is the set of rational vectors in the real span), and the
exact rational relation can be recovered by an exact solve on that support.
A least-squares residual over float64 therefore decides existence before any
exact arithmetic is attempted.
"""
import json, time
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
d = json.loads((HERE / "system_f101.json").read_text())
nrows, ncols = d["nrows"], d["ncols"]
byrow = {}
for r, c, v in d["entries"]:
    byrow.setdefault(r, []).append((c, v))
TARGET = 4885

def test(name, S, save=None):
    t0 = time.time()
    S = list(S)
    m = len(S)
    G = np.zeros((ncols, m))
    for i, r in enumerate(S):
        for c, v in byrow[r]:
            G[c, i] = v
    b = np.zeros(ncols)
    for c, v in byrow[TARGET]:
        b[c] = v
    U, s, Vt = np.linalg.svd(G, full_matrices=False)
    resid = b - U @ (U.T @ b)
    rn = np.linalg.norm(resid) / np.linalg.norm(b)
    print(f"{name}: m={m}  ||resid||/||b|| = {rn:.3e}   smin={s[-1]:.4g}  "
          f"smax={s[0]:.4g}  cond={s[0]/max(s[-1],1e-300):.3g}  {time.time()-t0:.1f}s",
          flush=True)
    if save:
        np.save(save, G)
    return rn

if __name__ == "__main__":
    S = json.loads((HERE / "selected_rows.json").read_text())["selected"]
    test("mod-p greedy support", S)
