#!/usr/bin/env python3
"""Independent check of the reduced chart system over the rationals.

Step 1  the elimination over F101, recording the pivot rows and columns;
Step 2  the 5005 x 5005 pivot subsystem, solved in floating point;
Step 3  the residual over ALL 15424 rows.

If the residual is zero, the right-hand side lies in the real image of the
matrix; for a rational matrix and a rational right-hand side that is the
same as lying in the rational image (the rational points of the real image
are exactly the rational image), so the chart equation would have a solution.
"""
import json, time
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
P = 101
d = json.loads((HERE / "system_f101.json").read_text())
nrows, ncols = d["nrows"], d["ncols"]
M = np.zeros((nrows, ncols + 1), dtype=np.int32)
ent = np.array(d["entries"], dtype=np.int64)
M[ent[:, 0], ent[:, 1]] = ent[:, 2] % P
rhs_full = np.zeros(nrows)
for r, v in d["rhs"]:
    M[r, ncols] = v % P
    rhs_full[r] = v
t0 = time.time()
perm = np.arange(nrows)
rank = 0
pivcols = []
for col in range(ncols):
    nz = np.nonzero(M[rank:, col])[0]
    if len(nz) == 0:
        continue
    r = rank + int(nz[0])
    if r != rank:
        M[[rank, r]] = M[[r, rank]]
        perm[[rank, r]] = perm[[r, rank]]
    inv = pow(int(M[rank, col]), P - 2, P)
    M[rank] = (M[rank].astype(np.int32) * inv) % P
    below = np.nonzero(M[rank + 1:, col])[0] + rank + 1
    if len(below):
        factor = M[below, col].astype(np.int32)[:, None]
        M[below] = (M[below].astype(np.int32) - factor * M[rank].astype(np.int32)[None, :]) % P
    M[rank + 1:, col] = 0
    pivcols.append(col)
    rank += 1
print(f"rank over F{P}: {rank}  ({time.time()-t0:.0f}s)", flush=True)
pivrows = perm[:rank].tolist()
tail = np.nonzero(M[rank:, ncols])[0]
print("augmented column nonzero below the rank:", len(tail), flush=True)
print("pivot rows include rhs rows:",
      [r for r in (4885, 4888) if r in set(pivrows)], flush=True)

# --- the pivot subsystem, in floating point ---------------------------------
colpos = {c: i for i, c in enumerate(pivcols)}
S = np.zeros((rank, rank))
for i, r in enumerate(pivrows):
    mm = ent[ent[:, 0] == r]
    for c, v in mm[:, 1:]:
        j = colpos.get(int(c))
        if j is not None:
            S[i, j] = v
bp = rhs_full[pivrows]
print("solving the pivot subsystem ...", flush=True)
t1 = time.time()
x = np.linalg.solve(S, bp)
print(f"  solved in {time.time()-t1:.0f}s", flush=True)

# --- the residual over every row -------------------------------------------
xr = np.zeros(ncols)
for j, c in enumerate(pivcols):
    xr[c] = x[j]
res = np.zeros(nrows)
for r, c, v in ent:
    res[r] += v * xr[c]
res -= rhs_full
nrm = np.linalg.norm(res) / max(np.linalg.norm(rhs_full), 1e-300)
print(f"||A x - b|| / ||b|| = {nrm:.6e}   (nrows {nrows}, ncols {ncols})", flush=True)
nz = np.count_nonzero(np.abs(x) > 1e-9 * max(1.0, np.abs(x).max()))
print(f"nonzero entries of x: {nz} of {rank};  max |x| = {np.abs(x).max():.6g}", flush=True)
(HERE / "pivot_float_solution.json").write_text(json.dumps({
    "rank": rank, "pivot_rows": pivrows, "pivot_cols": pivcols,
    "rel_residual": float(nrm),
    "x_nonzero": int(nz), "x_max": float(np.abs(x).max()),
    "rhs_rows_in_pivots": [r for r in (4885, 4888) if r in set(pivrows)],
}, indent=1))
print("wrote pivot_float_solution.json", flush=True)
