#!/usr/bin/env python3
"""Finish the elimination from the saved state, then read off the answer.

Two things come out of the row echelon form of [A | b]:

  * the verdict: if the augmented column gets a pivot, the right-hand side is
    outside the image of A and the system is inconsistent; if it does not, the
    system is consistent over the field and the echelon form gives a witness
    by back-substitution;
  * the witness: the solution x of A x = b, checked against every row of the
    system.

    python3 solve_mod101.py [p]
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
P = int(sys.argv[1]) if len(sys.argv) > 1 else 101
STATE = HERE / ("rank_state_%d.npz" % P)


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    ent = np.array(d["entries"], dtype=np.int64)
    rhs = np.zeros(nrows, dtype=np.int64)
    for r, v in d["rhs"]:
        rhs[r] = v % P

    M = np.zeros((nrows, ncols + 1), dtype=np.int32)
    M[ent[:, 0], ent[:, 1]] = (ent[:, 2] % P).astype(np.int32)
    for r, v in d["rhs"]:
        M[r, ncols] = v % P
    start = 0
    rank = 0
    if STATE.exists():
        z = np.load(STATE)
        M = z["M"]
        start = int(z["start"])
        rank = int(z["rank"])
        print("continuing from column %d (rank %d)" % (start, rank), flush=True)

    aug_pivot = -1
    for c in range(start, ncols + 1):
        nz = np.nonzero(M[rank:, c])[0]
        if len(nz) == 0:
            continue
        r = rank + int(nz[0])
        if r != rank:
            M[[rank, r]] = M[[r, rank]]
        inv = pow(int(M[rank, c]), P - 2, P)
        M[rank] = (M[rank].astype(np.int64) * inv % P).astype(np.int32)
        below = np.nonzero(M[rank + 1:, c])[0] + rank + 1
        if len(below):
            fac = M[below, c].astype(np.int32)[:, None]
            M[below] = (M[below] - fac * M[rank][None, :]) % P
        M[rank + 1:, c] = 0
        if c == ncols:
            aug_pivot = rank
        rank += 1
        if (c + 1) % 100 == 0:
            np.savez(STATE, M=M, start=np.int64(c + 1), rank=np.int64(rank))
            print("  column %d, rank %d, %.0fs" % (c, rank, time.time() - t0), flush=True)

    rankA = rank - 1 if aug_pivot >= 0 else rank
    print("rank(A) = %d of %d columns" % (rankA, ncols), flush=True)
    print("rank[A|b] = %d" % rank, flush=True)
    if aug_pivot >= 0:
        print("VERDICT: the right-hand side is OUTSIDE the image of A "
              "(the augmented column is a pivot at row %d)" % aug_pivot, flush=True)
        print("=> the inhomogeneous system is INCONSISTENT over F%d" % P, flush=True)
        (HERE / ("verdict_f%d.json" % P)).write_text(json.dumps({
            "modulus": P, "rank_A": int(rankA), "rank_aug": int(rank),
            "consistent": False, "seconds": round(time.time() - t0, 1)}, indent=1))
        return 0

    print("VERDICT: the right-hand side is INSIDE the image of A", flush=True)
    print("=> the inhomogeneous system is CONSISTENT over F%d" % P, flush=True)

    # back-substitution: the pivot column of row i is its first non-zero column
    piv = []
    for i in range(rank):
        nz = np.nonzero(M[i, :ncols])[0]
        piv.append(int(nz[0]) if len(nz) else -1)
    x = np.zeros(ncols, dtype=np.int64)
    for i in range(rank - 1, -1, -1):
        c = piv[i]
        if c < 0:
            continue
        acc = int(M[i, ncols]) % P
        row = M[i, c + 1:]
        nz = np.nonzero(row)[0]
        if len(nz):
            acc = (acc - int(row[nz] @ x[c + 1 + nz])) % P
        x[c] = acc * pow(int(M[i, c]), P - 2, P) % P
    sup = [int(c) for c in range(ncols) if x[c]]
    print("the solution has %d non-zero entries of %d" % (len(sup), ncols), flush=True)
    print("the first few: %s" % [(c, int(x[c])) for c in sup[:10]], flush=True)

    # verify against every row of the system
    res = np.zeros(nrows, dtype=np.int64)
    for r, c, v in ent:
        res[r] = (res[r] + int(v) * int(x[c])) % P
    bad = int(np.count_nonzero((res - rhs) % P))
    print("rows checked: %d, rows where A x != b: %d" % (nrows, bad), flush=True)
    if bad:
        print("THE WITNESS DOES NOT SATISFY THE SYSTEM", flush=True)
        return 1
    print("the witness satisfies every row of the system", flush=True)
    (HERE / ("witness_f%d.json" % P)).write_text(json.dumps({
        "modulus": P, "support": sup,
        "x": {str(c): int(x[c]) for c in sup},
        "rank_A": int(rankA), "rank_aug": int(rank), "consistent": True,
        "seconds": round(time.time() - t0, 1)}, indent=1))
    (HERE / ("verdict_f%d.json" % P)).write_text(json.dumps({
        "modulus": P, "rank_A": int(rankA), "rank_aug": int(rank),
        "consistent": True, "witness_support": len(sup),
        "seconds": round(time.time() - t0, 1)}, indent=1))
    print("wrote witness_f%d.json and verdict_f%d.json" % (P, P), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
