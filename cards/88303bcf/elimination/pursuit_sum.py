#!/usr/bin/env python3
"""Search for a rational support: a set of rows whose span contains the
target row, by matching pursuit on the exact integer rows.

This is card cbdcdbc9's pursuit.py, re-pointed at this card's system.  The
correlations are computed on the integer data in float64, which is exact for
these magnitudes.  If the residual reaches ~0, the target lies in the REAL
span of the selected rows; since all of them are rational, the target then
lies in their span over Q as well, and the exact rational relation can be
recovered by an exact solve on that support (cert_from_support.py).

The target is a row that CARRIES a source term: a relation supported on
source-free rows has a zero value on the right-hand side, and cannot be a
Farkas certificate.

    python3 pursuit_sum.py <maxstep> <target>
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
MAXSTEP = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
TARGET = int(sys.argv[2]) if len(sys.argv) > 2 else 884

d = json.loads((HERE / "system_f101.json").read_text())
nrows, ncols = d["nrows"], d["ncols"]
ent = d["entries"]
byrow = {}
for r, c, v in ent:
    byrow.setdefault(r, []).append((c, v))

rowids = sorted(r for r in byrow if r != TARGET)
ridx = {r: i for i, r in enumerate(rowids)}
indptr = [0]
indices = []
data = []
for r in rowids:
    for c, v in byrow[r]:
        indices.append(c)
        data.append(float(v))
    indptr.append(len(indices))
indices = np.array(indices, dtype=np.int64)
data = np.array(data, dtype=np.float64)
indptr = np.array(indptr, dtype=np.int64)
print("rows %d  nnz %d  cols %d  target %d" % (len(rowids), len(data), ncols, TARGET),
      flush=True)

target = np.zeros(ncols)
for c, v in byrow[TARGET]:
    target[c] = v
res = target.copy()
n0 = float(np.linalg.norm(res))
print("initial ||res|| = %.6g" % n0, flush=True)

selected = []
selected_flag = np.zeros(len(rowids), dtype=bool)
t0 = time.time()
for step in range(MAXSTEP):
    corr = np.add.reduceat(data * res[indices], indptr[:-1])
    corr[selected_flag] = 0.0
    i = int(np.argmax(np.abs(corr)))
    a = abs(corr[i])
    if a == 0.0:
        print("no candidate correlates with the residual", flush=True)
        break
    lo, hi = indptr[i], indptr[i + 1]
    cols = indices[lo:hi].copy()
    vals = data[lo:hi].copy()
    nrm2 = float((vals * vals).sum())
    f = corr[i] / nrm2
    res[cols] -= f * vals
    selected.append(int(rowids[i]))
    selected_flag[i] = True
    if step % 100 == 0 or step < 5:
        nr = float(np.linalg.norm(res))
        print("  step %5d  row %6d  nnz %3d  corr %.4g  ||res|| %.6g  rel %.3e  %.0fs"
              % (step, rowids[i], hi - lo, a, nr, nr / n0, time.time() - t0), flush=True)
    if float(np.linalg.norm(res)) / n0 < 1e-12:
        print("RESIDUAL VANISHED at step %d" % step, flush=True)
        break

nr = float(np.linalg.norm(res))
print("final: %d rows, rel residual %.3e, %.0fs" % (len(selected), nr / n0,
                                                      time.time() - t0), flush=True)
out = {"target": TARGET, "selected": selected,
       "support": [TARGET] + selected,
       "y": {str(TARGET): 1, **{str(r): 1 for r in selected}},
       "rel_residual": nr / n0, "steps": len(selected)}
(HERE / ("sparse_null_f101_d%d.json" % TARGET)).write_text(json.dumps(out, indent=1))
print("wrote sparse_null_f101_d%d.json" % TARGET, flush=True)