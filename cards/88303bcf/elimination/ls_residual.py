#!/usr/bin/env python3
"""An independent check that the right-hand side is outside the image of A.

The least-squares residual  ||A z - b|| / ||b||  over the reals is zero
exactly when b lies in the real image of A, and for rational data that is the
same as lying in the rational image.  This is independent of the elimination
in float_consistency.py: it uses the normal equations A^T A z = A^T b with A of
full column rank (2516), so the least-squares point is unique and the residual
is the distance from b to the image.

usage: ls_residual.py [system json] [label]
"""
import json, sys, time
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "system_f101.json"
    label = sys.argv[2] if len(sys.argv) > 2 else path.stem
    t0 = time.time()
    d = json.loads(path.read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    ent = np.array(d["entries"], dtype=np.int64)
    rows = ent[:, 0]
    cols = ent[:, 1]
    vals = ent[:, 2].astype(np.float64)
    b = np.zeros(nrows, dtype=np.float64)
    for r, v in d["rhs"]:
        b[r] = float(v)
    print(f"[{label}] {nrows} x {ncols}, {len(ent)} non-zeros", flush=True)

    # the normal equations, built from the sparse entries
    ATA = np.zeros((ncols, ncols), dtype=np.float64)
    np.add.at(ATA, (cols, cols), vals * vals)          # diagonal
    # off-diagonal: for each row, the outer products of its entries
    order = np.argsort(rows, kind="stable")
    rows_s = rows[order]
    cols_s = cols[order]
    vals_s = vals[order]
    bounds = np.searchsorted(rows_s, np.arange(nrows + 1))
    for i in range(nrows):
        a, bnd = bounds[i], bounds[i + 1]
        if bnd - a < 2:
            continue
        c = cols_s[a:bnd]
        v = vals_s[a:bnd]
        ATA[np.ix_(c, c)] += np.outer(v, v)
    ATb = np.zeros(ncols, dtype=np.float64)
    np.add.at(ATb, cols, vals * b[rows])
    print(f"[{label}] normal equations built ({time.time()-t0:.0f}s)", flush=True)

    z, *_ = np.linalg.lstsq(ATA, ATb, rcond=None)
    res = b.copy()
    np.add.at(res, rows, -vals * z[cols])
    rel = np.linalg.norm(res) / max(np.linalg.norm(b), 1e-300)
    print(f"[{label}] ||A z - b|| / ||b|| = {rel:.6e}   "
          f"(||b|| = {np.linalg.norm(b):.6g}, ||z|| = {np.linalg.norm(z):.6g})",
          flush=True)
    print(f"[{label}] the right-hand side is "
          f"{'INSIDE' if rel < 1e-8 else 'OUTSIDE'} the image of A over R",
          flush=True)
    print(f"[{label}] done ({time.time()-t0:.0f}s)", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
