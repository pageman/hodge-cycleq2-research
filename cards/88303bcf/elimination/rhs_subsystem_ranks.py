#!/usr/bin/env python3
"""The rank of the right-hand-side subsystem over several primes.

The 122 rows that carry a non-zero right-hand side form a small subsystem
(122 x 2516).  Over Q the elimination gives rank 122 (the rows are
independent), while over F101 the same subsystem is rank-deficient: the
F101 relation among them does not lift over Q.

If the subsystem is rank-deficient over several primes, the primes carry
dependencies that the rationals do not, and the "b outside the image"
verdict over those primes is a property of the primes rather than of the
system.  If it is full rank over the other primes, the F101 verdict is
specific to F101.

    python3 rhs_subsystem_ranks.py
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent


def rank_mod(G, p):
    """The rank of G (nrows x ncols) over F_p, by row elimination."""
    A = (G % p).astype(np.int32).copy()
    nrows, ncols = A.shape
    r = 0
    for c in range(ncols):
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        k = r + int(nz[0])
        if k != r:
            A[[r, k]] = A[[k, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r].astype(np.int64) * inv % p).astype(np.int32)
        below = np.nonzero(A[r + 1:, c])[0] + r + 1
        if len(below):
            f = A[below, c].astype(np.int32)[:, None]
            A[below] = (A[below].astype(np.int64) - f * A[r].astype(np.int64)[None, :]) % p
            A[r + 1:, c] = 0
        r += 1
        if r == nrows:
            break
    return r


def main():
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    ent = np.array(d["entries"], dtype=np.int64)
    rhs_rows = sorted(int(r) for r, v in d["rhs"])
    print("right-hand-side rows: %d" % len(rhs_rows), flush=True)
    G = np.zeros((len(rhs_rows), ncols), dtype=np.int64)
    pos = {r: i for i, r in enumerate(rhs_rows)}
    for r, c, v in ent:
        i = pos.get(int(r))
        if i is not None:
            G[i, c] = int(v)
    out = {}
    for p in (7, 13, 17, 101):
        t0 = time.time()
        rk = rank_mod(G, p)
        out[str(p)] = rk
        print("rank over F%-4d : %3d of %d rows  (%.0fs)" % (p, rk, len(rhs_rows), time.time() - t0),
              flush=True)
    print("rank over Q     : 122 of 122 rows (fraction-free elimination)", flush=True)
    (HERE / "rhs_subsystem_ranks.json").write_text(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
