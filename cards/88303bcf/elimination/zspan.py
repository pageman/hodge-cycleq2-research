#!/usr/bin/env python3
"""Does the right-hand-side-free part of the reduced system span the column
space, and is a right-hand-side row in its span?

Let Z be the rows on which the right-hand side vanishes (12623 rows) and let
t be a right-hand-side row.  If row_t lies in the span of Z over Q, then

    y = e_t - sum(beta_i e_{z_i})

is a left null vector of A (it annihilates every column) and its pairing with
the right-hand side is

    y . b = b_t - sum(beta_i b_{z_i}) = b_t != 0,

because every z_i carries b = 0.  So the certificate needs no right-hand-side
row in its support beyond the target, and the pairing cannot be cancelled.

This script eliminates [Z | row_t] over the reals and reports:

  * the rank of Z (the number of pivot columns),
  * whether the target column reduces to zero (row_t in the span of Z),
  * the dense expression of row_t in the pivot rows, for reference.

usage: zspan.py [target ...]
"""
import json, sys, time
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rows_mono = [tuple(int(x) for x in s.split()) for s in d["rows"]]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    targets = [int(x) for x in sys.argv[1:]] or sorted(rhs)[:1]

    free_rows = [r for r in range(nrows) if r not in rhs]
    print(f"free rows: {len(free_rows)}, right-hand-side rows: {len(rhs)}",
          flush=True)

    # the free rows as a dense float matrix, plus the target columns
    M = np.zeros((len(free_rows), ncols), dtype=np.float64)
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, v))
    for i, r in enumerate(free_rows):
        for c, v in byrow.get(r, []):
            M[i, c] = v
    print(f"built the free-row matrix ({time.time()-t0:.0f}s)", flush=True)

    rank = 0
    pivcols = []
    for c in range(ncols):
        colv = M[rank:, c]
        nz = np.nonzero(colv)[0]
        if len(nz) == 0:
            continue
        r = rank + int(nz[int(np.argmax(np.abs(colv[nz])))])
        if r != rank:
            M[[rank, r]] = M[[r, rank]]
        piv = M[rank, c]
        M[rank] = M[rank] / piv
        below = np.nonzero(M[rank + 1:, c])[0] + rank + 1
        if len(below):
            fac = M[below, c][:, None]
            M[below] -= fac * M[rank][None, :]
        M[rank + 1:, c] = 0.0
        pivcols.append(c)
        rank += 1
        if rank % 200 == 0:
            print(f"  column {c}, rank {rank}, {time.time()-t0:.0f}s", flush=True)
    print(f"rank of the free rows over R: {rank} of {ncols} columns  "
          f"({time.time()-t0:.0f}s)", flush=True)

    out = {"rank_free_over_R": rank, "ncols": ncols, "targets": {}}
    for t in targets:
        tgt = np.zeros(len(free_rows), dtype=np.float64)
        for c, v in byrow.get(t, []):
            # the target's entries live on its own row; express it in the free
            # rows by the same elimination
            pass
        # eliminate the target against the echelon form of the free rows:
        # the target's coefficients (in the pivot rows) come from back
        # substitution on the pivot rows of M
        tv = np.zeros(ncols, dtype=np.float64)
        for c, v in byrow.get(t, []):
            tv[c] = v
        # back substitution: solve U beta = tv over the pivot columns
        beta = np.zeros(rank, dtype=np.float64)
        for i in range(rank - 1, -1, -1):
            s = tv[pivcols[i]]
            for j in range(i + 1, rank):
                if M[i, pivcols[j]]:
                    s -= M[i, pivcols[j]] * beta[j]
            beta[i] = s / M[i, pivcols[i]]
        resid = tv.copy()
        for i in range(rank):
            if beta[i]:
                resid -= beta[i] * M[i]
        nzr = int(np.count_nonzero(np.abs(resid) > 1e-6 * max(1.0, np.abs(tv).max())))
        print(f"  target {t} (b = {rhs.get(t)}): residual of the expression "
              f"{nzr} of {ncols} columns, max |residual| "
              f"{np.abs(resid).max():.3g}, support "
              f"{int(np.count_nonzero(np.abs(beta) > 1e-9))} pivot rows  "
              f"[{time.time()-t0:.0f}s]", flush=True)
        out["targets"][str(t)] = {
            "b": rhs.get(t),
            "residual_nonzero": nzr,
            "support": int(np.count_nonzero(np.abs(beta) > 1e-9)),
        }
    (HERE / "zspan.json").write_text(json.dumps(out, indent=1))
    print(f"done ({time.time()-t0:.0f}s)", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
