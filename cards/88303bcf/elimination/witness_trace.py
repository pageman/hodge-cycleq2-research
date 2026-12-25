#!/usr/bin/env python3
"""Trace the Farkas witness of the augmented system over F101.

The rank script eliminates [A|b] column by column.  At the end the
right-hand side column is a pivot at row "aug_pivot", and that row is PURE:
its A-part is zero and its b-part is non-zero.  A pure row is a linear
combination of the ORIGINAL rows whose A-part vanishes and whose b-part does
not -- a Farkas certificate over F101:

    sum_o c_o A_o = 0        (mod 101)
    sum_o c_o b_o = beta     (mod 101),  beta != 0.

This script re-runs the elimination while tracking the linear combination
behind every row that occupies a pivot position.  T[p, o] is the
coefficient of the original row o in the current combination of the row at
position p, so the witness is read off as T[aug_pivot].

Resumable: the state (matrix, tracker, column) is written every 100 columns.

    python3 witness_trace.py [p] [ntrack]
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
P = int(sys.argv[1]) if len(sys.argv) > 1 else 101
NTRACK = int(sys.argv[2]) if len(sys.argv) > 2 else 2317
STATE = HERE / ("trace_state_%d.npz" % P)


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    ent = np.array(d["entries"], dtype=np.int64)
    M = np.zeros((nrows, ncols + 1), dtype=np.int32)
    M[ent[:, 0], ent[:, 1]] = (ent[:, 2] % P).astype(np.int32)
    for r, v in d["rhs"]:
        M[r, ncols] = v % P
    T = np.zeros((NTRACK, nrows), dtype=np.int32)
    # initially every tracked position holds its own original row
    idx = np.arange(NTRACK)
    T[idx, idx] = 1
    start = 0
    rank = 0
    if STATE.exists():
        z = np.load(STATE)
        M = z["M"]
        T = z["T"]
        start = int(z["start"])
        rank = int(z["rank"])
        print("resumed at column %d, rank %d" % (start, rank), flush=True)
    print("[A|b]: %d x %d over F%d, tracking %d rows"
          % (nrows, ncols + 1, P, NTRACK), flush=True)

    aug_pivot = -1
    for c in range(start, ncols + 1):
        nz = np.nonzero(M[rank:, c])[0]
        if len(nz) == 0:
            continue
        r = rank + int(nz[0])
        if r != rank:
            M[[rank, r]] = M[[r, rank]]
            if rank < NTRACK:
                if r < NTRACK:
                    T[[rank, r]] = T[[r, rank]]
                else:
                    T[rank] = 0
                    T[rank, r] = 1
        inv = pow(int(M[rank, c]), P - 2, P)
        if inv != 1:
            M[rank] = (M[rank].astype(np.int64) * inv % P).astype(np.int32)
            if rank < NTRACK:
                T[rank] = (T[rank].astype(np.int64) * inv % P).astype(np.int32)
        below = np.nonzero(M[rank + 1:, c])[0] + rank + 1
        if len(below):
            fac = M[below, c].astype(np.int32)
            M[below] = (M[below] - fac[:, None] * M[rank][None, :]) % P
            M[rank + 1:, c] = 0
            if rank < NTRACK:
                tr = below[below < NTRACK]
                if len(tr):
                    f2 = fac[below < NTRACK]
                    T[tr] = (T[tr] - f2[:, None] * T[rank][None, :]) % P
        if c == ncols:
            aug_pivot = rank
        rank += 1
        if (c + 1) % 100 == 0:
            np.savez(STATE, M=M, T=T, start=np.int64(c + 1), rank=np.int64(rank))
            print("  column %d, rank %d, %.0fs" % (c, rank, time.time() - t0), flush=True)

    print("the augmented column is a pivot at row %d" % aug_pivot, flush=True)
    if aug_pivot < 0 or aug_pivot >= NTRACK:
        print("the witness row was not tracked")
        return 1
    w = T[aug_pivot]
    nz = np.nonzero(w)[0]
    print("the witness is a combination of %d original rows" % len(nz), flush=True)

    # independent check of the witness
    mask = np.isin(ent[:, 0], nz)
    e = ent[mask]
    co = w[e[:, 0]].astype(np.int64)
    acc = np.zeros(ncols + 1, dtype=np.int64)
    np.add.at(acc, e[:, 1], (co * e[:, 2]) % P)
    acc %= P
    bad = int((acc[:ncols] != 0).sum())
    print("columns annihilated: %d of %d (failures %d)"
          % (ncols - bad, ncols, bad), flush=True)
    beta = int(acc[ncols])
    print("the witness on the right-hand side: %d" % beta, flush=True)
    out = {
        "modulus": P,
        "witness_row": int(aug_pivot),
        "support": [int(x) for x in nz],
        "y": {str(int(x)): int(w[x]) for x in nz},
        "y_dot_b": beta,
        "columns_annihilated": ncols - bad,
        "failures": bad,
    }
    (HERE / ("witness_f%d.json" % P)).write_text(json.dumps(out, indent=1))
    print("wrote witness_f%d.json (%.0fs)" % (P, time.time() - t0), flush=True)
    return 0 if bad == 0 and beta != 0 else 1


if __name__ == "__main__":
    sys.exit(main())
