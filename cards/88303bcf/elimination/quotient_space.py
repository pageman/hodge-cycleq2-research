#!/usr/bin/env python3
"""The right-hand-side rows modulo the span of the right-hand-side-free rows.

Let Z be the 12623 rows on which the right-hand side vanishes, and let W be
their span over the field.  Every relation of the system with a right-hand-
side part,

    sum_t lambda_t A_t + sum_z mu_z A_z = 0,

is exactly a linear combination of the right-hand-side rows that lies in W:

    sum_t lambda_t A_t  in  W.

So the relation space among the right-hand-side rows is the kernel of the map
lambda |-> sum_t lambda_t A_t modulo W, and the pairing of such a relation
with the right-hand side is sum_t lambda_t b_t.  A relation with a non-zero
pairing is a Farkas certificate of the instance; a relation with a zero
pairing is only a consistency of the right-hand side.

This script computes W (an echelon of the right-hand-side-free rows over the
field), reduces the 122 right-hand-side rows modulo it, and reports the
relation space together with the pairing of each of its basis vectors.

    python3 quotient_space.py [modulus]
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent


def main():
    t0 = time.time()
    P = int(sys.argv[1]) if len(sys.argv) > 1 else 101
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    ent = np.array(d["entries"], dtype=np.int64)
    rhs = np.zeros(nrows, dtype=np.int64)
    for r, v in d["rhs"]:
        rhs[r] = v % P
    free = [r for r in range(nrows) if rhs[r] == 0]
    rhsrows = [int(r) for r in np.nonzero(rhs)[0]]
    print("free rows %d, right-hand-side rows %d, mod %d"
          % (len(free), len(rhsrows), P), flush=True)

    M = np.zeros((len(free), ncols), dtype=np.int32)
    fidx = np.zeros(nrows, dtype=np.int64)
    for i, r in enumerate(free):
        fidx[r] = i
    fe = ent[np.isin(ent[:, 0], free)]
    M[fidx[fe[:, 0]], fe[:, 1]] = (fe[:, 2] % P).astype(np.int32)
    print("built (%.0fs)" % (time.time() - t0), flush=True)

    rank = 0
    pivcols = []
    for c in range(ncols):
        nz = np.nonzero(M[rank:, c])[0]
        if len(nz) == 0:
            continue
        r = rank + int(nz[0])
        if r != rank:
            M[[rank, r]] = M[[r, rank]]
        inv = pow(int(M[rank, c]) % P, P - 2, P)
        if inv != 1:
            M[rank] = (M[rank].astype(np.int64) * inv % P).astype(np.int32)
        below = np.nonzero(M[rank + 1:, c])[0] + rank + 1
        if len(below):
            fac = M[below, c].astype(np.int64)
            M[below] = (M[below].astype(np.int64)
                        - fac[:, None] * M[rank].astype(np.int64)[None, :]) % P
            M[rank + 1:, c] = 0
        pivcols.append(c)
        rank += 1
        if rank % 200 == 0:
            print("  column %d, rank %d  (%.0fs)" % (c, rank, time.time() - t0),
                  flush=True)
    pivset = set(pivcols)
    freecols = [c for c in range(ncols) if c not in pivset]
    print("the free rows have rank %d over F%d, quotient dimension %d  (%.0fs)"
          % (rank, P, len(freecols), time.time() - t0), flush=True)

    m = len(rhsrows)
    images = np.zeros((m, len(freecols)), dtype=np.int32)
    for k, t in enumerate(rhsrows):
        v = np.zeros(ncols, dtype=np.int64)
        mm = ent[:, 0] == t
        v[ent[mm, 1]] = ent[mm, 2] % P
        red = v.copy()
        for i, pc in enumerate(pivcols):
            f = red[pc]
            if f:
                red = (red - f * M[i].astype(np.int64)) % P
        images[k] = red[freecols].astype(np.int32)
    print("the %d right-hand-side rows are reduced (%.0fs)"
          % (m, time.time() - t0), flush=True)

    # row-reduce the images, tracking the combinations of the 122 rows
    G = images.astype(np.int64).copy()
    C = np.zeros((m, m), dtype=np.int64)
    for i in range(m):
        C[i, i] = 1
    pivrow = []
    r = 0
    for c in range(G.shape[1]):
        nz = np.nonzero(G[r:, c])[0]
        if len(nz) == 0:
            continue
        i = r + int(nz[0])
        if i != r:
            G[[r, i]] = G[[i, r]]
            C[[r, i]] = C[[i, r]]
        inv = pow(int(G[r, c]) % P, P - 2, P)
        if inv != 1:
            G[r] = (G[r] * inv) % P
            C[r] = (C[r] * inv) % P
        below = np.nonzero(G[r + 1:, c])[0] + r + 1
        if len(below):
            fac = G[below, c].astype(np.int64)
            G[below] = (G[below] - fac[:, None] * G[r][None, :]) % P
            C[below] = (C[below] - fac[:, None] * C[r][None, :]) % P
        pivrow.append(r)
        r += 1
        if r == m:
            break
    print("the rank of the reduced right-hand-side rows is %d, so the relation "
          "space has dimension %d" % (r, m - r), flush=True)

    rels = []
    nonzero = 0
    for fi in range(m):
        if fi in pivrow:
            continue
        lam = {rhsrows[k]: int(C[fi, k]) % P for k in range(m)
               if C[fi, k] % P}
        pair = 0
        for t, w in lam.items():
            pair += w * int(rhs[t])
        pair %= P
        rels.append({"rows": {str(t): str(w) for t, w in sorted(lam.items())},
                     "y_dot_b": int(pair)})
        if pair:
            nonzero += 1
            print("  relation on rows %s: pairing %d (NON-ZERO)"
                  % (sorted(lam), pair), flush=True)
        else:
            print("  relation on rows %s: pairing %d" % (sorted(lam), pair),
                  flush=True)
    print("relations with a non-zero pairing: %d of %d" % (nonzero, len(rels)),
          flush=True)

    out = {"modulus": P, "rank_free": rank, "quotient_dim": len(freecols),
           "rhs_rank": r, "relation_dim": m - r, "relations": rels,
           "seconds": round(time.time() - t0, 1)}
    (HERE / ("quotient_space_f%d.json" % P)).write_text(json.dumps(out, indent=1))
    print("wrote quotient_space_f%d.json  (%.0fs)" % (P, time.time() - t0),
          flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
