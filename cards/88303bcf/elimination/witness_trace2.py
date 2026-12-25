#!/usr/bin/env python3
"""The pure Farkas row, with its coefficients.

The elimination of [A|b] ends with the right-hand side column as a pivot at
row 2316, and that row is PURE: no non-zero entry in the A part, a non-zero
entry in the b part.  A pure row is a linear combination of the ORIGINAL rows
whose A part vanishes and whose b part does not - a Farkas certificate over
F101.

Recovering that combination needs the elimination's history, because the row
that wins the b pivot is swapped in at the LAST step, from a position below
the pivot rows, and by then it has absorbed every elimination of the pivot
columns that touched it.

So this script keeps two things:

  * T: for the rows that become pivots, the coefficients of the original rows
    in their current linear combination (a dense NTRACK x nrows table);
  * HISTORY: for every row below the pivot rows, the list
    (pivot row, factor) of the eliminations it received.

At the end the combination of the row that won the b pivot is reconstructed
from the history and the pivot rows' combinations.

    python3 witness_trace2.py [p] [ntrack]
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
P = int(sys.argv[1]) if len(sys.argv) > 1 else 101
NTRACK = int(sys.argv[2]) if len(sys.argv) > 2 else 2317
STATE = HERE / ("trace2_state_%d.npz" % P)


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
    idx = np.arange(NTRACK)
    T[idx, idx] = 1
    start = 0
    rank = 0
    hrow = []
    hpiv = []
    hfac = []
    swaps = []
    if STATE.exists():
        z = np.load(STATE)
        M = z["M"]
        T = z["T"]
        start = int(z["start"])
        rank = int(z["rank"])
        hrow = list(z["hrow"])
        hpiv = list(z["hpiv"])
        hfac = list(z["hfac"])
        swaps = [tuple(s) for s in z["swaps"]]
        print("resumed at column %d, rank %d" % (start, rank), flush=True)
    print("[A|b]: %d x %d over F%d, tracking %d pivot rows"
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
            swaps.append((rank, r))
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
            un = below[below >= NTRACK]
            if len(un):
                mask = below >= NTRACK
                for rr, ff in zip(un, fac[mask]):
                    hrow.append(int(rr))
                    hpiv.append(rank)
                    hfac.append(int(ff))
        if c == ncols:
            aug_pivot = rank
        rank += 1
        if (c + 1) % 200 == 0:
            np.savez(STATE, M=M, T=T, start=np.int64(c + 1), rank=np.int64(rank),
                     hrow=np.array(hrow, dtype=np.int32),
                     hpiv=np.array(hpiv, dtype=np.int32),
                     hfac=np.array(hfac, dtype=np.int32),
                     swaps=np.array(swaps, dtype=np.int32))
            print("  column %d, rank %d, %d history entries, %.0fs"
                  % (c, rank, len(hrow), time.time() - t0), flush=True)

    print("the augmented column is a pivot at row %d" % aug_pivot, flush=True)

    # which original row won the b pivot?  the last swap into that position
    winner = None
    for (pos, rr) in swaps:
        if pos == aug_pivot:
            winner = rr
    print("the row that won the b pivot came from position %s" % winner, flush=True)

    # reconstruct its combination: the original row plus the eliminations it
    # received, each expressed through the pivot row's combination
    w = np.zeros(nrows, dtype=np.int64)
    if winner is not None:
        w[winner] = 1
    hr = np.array(hrow, dtype=np.int64)
    hp = np.array(hpiv, dtype=np.int64)
    hf = np.array(hfac, dtype=np.int64)
    if len(hr):
        sel = hr == winner
        for piv, fac in zip(hp[sel], hf[sel]):
            w = (w - fac * T[piv].astype(np.int64)) % P
    w %= P
    nz = np.nonzero(w)[0]
    print("the pure row is a combination of %d original rows" % len(nz), flush=True)

    mask = np.isin(ent[:, 0], nz)
    e = ent[mask]
    co = w[e[:, 0]]
    acc = np.zeros(ncols + 1, dtype=np.int64)
    np.add.at(acc, e[:, 1], (co * e[:, 2]) % P)
    acc %= P
    bad = int((acc[:ncols] != 0).sum())
    beta = int(acc[ncols])
    print("columns annihilated: %d of %d (failures %d)" % (ncols - bad, ncols, bad),
          flush=True)
    print("the value on the right-hand side: %d" % beta, flush=True)
    out = {
        "modulus": P,
        "witness_row": int(aug_pivot),
        "winner_row": int(winner) if winner is not None else None,
        "support": [int(x) for x in nz],
        "y": {str(int(x)): int(w[x]) for x in nz},
        "y_dot_b": beta,
        "columns_annihilated": ncols - bad,
        "failures": bad,
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / ("witness_f%d.json" % P)).write_text(json.dumps(out, indent=1))
    print("wrote witness_f%d.json (%.0fs)" % (P, time.time() - t0), flush=True)
    return 0 if bad == 0 and beta != 0 else 1


if __name__ == "__main__":
    sys.exit(main())
