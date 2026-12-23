#!/usr/bin/env python3
"""Search for a rational support: a small set of rows whose RATIONAL span
contains the target row.

Matching pursuit on the exact integer rows (the correlations are computed on
the integer data in float64, which is exact for these magnitudes).  If the
residual reaches ~0, the target lies in the REAL span of the selected rows;
since all of them are rational, the target then lies in their span over Q as
well, and the exact rational relation can be recovered by an exact solve on
that support.
"""
import json, time
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
d = json.loads((HERE / "system_f101.json").read_text())
nrows, ncols = d["nrows"], d["ncols"]
ent = d["entries"]
TARGET = int(__import__("sys").argv[2]) if len(__import__("sys").argv) > 2 else 4885
MAXSTEP = int(__import__("sys").argv[1]) if len(__import__("sys").argv) > 1 else 3000

byrow = {}
for r, c, v in ent:
    byrow.setdefault(r, []).append((c, v))
rowids = sorted(r for r in byrow if r != TARGET)   # the target is what we express
ridx = {r: i for i, r in enumerate(rowids)}
m = len(rowids)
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
rownnz = indptr[1:] - indptr[:-1]
print(f"rows {m}  nnz {len(data)}  cols {ncols}", flush=True)

target = np.zeros(ncols)
for c, v in byrow[TARGET]:
    target[c] = v
res = target.copy()
n0 = np.linalg.norm(res)
print(f"initial ||res|| = {n0:.6g}", flush=True)

selected = []
selected_flag = np.zeros(m, dtype=bool)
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
    if step % 25 == 0 or step < 5:
        nr = np.linalg.norm(res)
        print(f"  step {step:5d}  row {rowids[i]:6d}  nnz {hi-lo:3d}  "
              f"corr {a:.4g}  ||res|| {nr:.6g}  rel {nr/n0:.3e}  "
              f"{time.time()-t0:.0f}s", flush=True)
    if np.linalg.norm(res) / n0 < 1e-12:
        print(f"RESIDUAL VANISHED at step {step}", flush=True)
        break

nr = np.linalg.norm(res)
print(f"final: {len(selected)} rows, rel residual {nr/n0:.3e}, {time.time()-t0:.0f}s",
      flush=True)
(HERE / "pursuit_rows.json").write_text(json.dumps({
    "target": TARGET, "selected": selected,
    "rel_residual": float(nr / n0), "steps": len(selected)}))
