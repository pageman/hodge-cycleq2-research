#!/usr/bin/env python3
"""The rank of the card-2 system over F101, and the witness for b outside the image.

The card claims: rank(A) = 7143 (the column count) over F101, and
b not in im(A), with witness row 7144.  The elimination is over F101, in
exact integer arithmetic (numpy int16 residues 0..100).
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
P = 101


def main():
    P = int(sys.argv[1]) if len(sys.argv) > 1 else 101
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    M = np.zeros((nrows, ncols + 1), dtype=np.int32)
    ent = np.array(d["entries"], dtype=np.int64)
    M[ent[:, 0], ent[:, 1]] = ent[:, 2] % P
    for r, v in d["rhs"]:
        M[r, ncols] = v % P
    print(f"A: {nrows} x {ncols}, {len(ent)} nonzeros, mod {P}", flush=True)

    t0 = time.time()
    rank = 0
    for col in range(ncols):
        col_vals = M[rank:, col]
        nz = np.nonzero(col_vals)[0]
        if len(nz) == 0:
            continue
        r = rank + int(nz[0])
        if r != rank:
            M[[rank, r]] = M[[r, rank]]
        inv = pow(int(M[rank, col]), P - 2, P)
        M[rank] = (M[rank].astype(np.int32) * inv) % P
        below = np.nonzero(M[rank + 1:, col])[0] + rank + 1
        if len(below):
            factor = M[below, col].astype(np.int32)[:, None]
            upd = (M[below].astype(np.int32) - factor * M[rank].astype(np.int32)[None, :]) % P
            M[below] = upd.astype(np.int16)
        M[rank + 1:, col] = 0
        rank += 1
        if col % 500 == 0:
            print(f"  col {col}  rank {rank}  {time.time()-t0:.0f}s", flush=True)
    print(f"rank over F{P}: {rank}  (column count {ncols})  {time.time()-t0:.0f}s", flush=True)

    # b is outside the image iff the augmented column still has a nonzero
    # below the rank
    tail = np.nonzero(M[rank:, ncols])[0]
    witness_rows = (tail + rank).tolist()
    print(f"augmented column nonzero below the rank: {len(witness_rows)} row(s)")
    print(f"b outside im(A): {bool(witness_rows)}")
    print(f"rank of [A|b]: {rank + (1 if witness_rows else 0)}")

    out = {
        "modulus": P,
        "nrows": nrows, "ncols": ncols,
        "rank_A": int(rank),
        "b_outside_image": bool(witness_rows),
        "witness_rows": [int(r) for r in witness_rows[:20]],
        "rank_augmented": int(rank + (1 if witness_rows else 0)),
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / ("rank_f%d.json" % P)).write_text(json.dumps(out, indent=2))
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
