#!/usr/bin/env python3
"""Independent rank computation over F101 of the reduced chart system
(cards/cbdcdbc9/elimination/system_f101.json), written from scratch.

Sparse Gaussian elimination (row echelon, column pivoting) in exact
arithmetic modulo 101.  No floating point.
"""
import json
import sys
import time
from pathlib import Path

CARD = Path("/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9")
P = 101
INV = [pow(i, P - 2, P) for i in range(P)]


def main():
    t0 = time.time()
    d = json.loads((CARD / "elimination" / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rows = [dict() for _ in range(nrows)]
    for r, c, v in d["entries"]:
        rows[r][c] = v % P
    print("matrix %d x %d, %d nonzeros (%.1fs)" % (nrows, ncols, len(d["entries"]),
                                                    time.time() - t0), flush=True)

    basis = []          # list of (pivot_col, {col: val}) sorted by pivot_col
    pivots = 0
    hits_total = 0
    work = 0
    for r in range(nrows):
        cur = dict(rows[r])
        if not cur:
            continue
        lo = min(cur)
        bi = 0
        while bi < len(basis):
            pc, prow = basis[bi]
            if pc > lo:
                break
            v = cur.get(pc)
            if v:
                f = v * INV[prow[pc]] % P
                hits_total += 1
                work += len(prow)
                for k, pvv in prow.items():
                    nv = (cur.get(k, 0) - f * pvv) % P
                    if nv:
                        cur[k] = nv
                    else:
                        cur.pop(k, None)
                lo = min(cur) if cur else lo
            bi += 1
        if cur:
            pc = min(cur)
            iv = INV[cur[pc]]
            prow = {k: (val * iv) % P for k, val in cur.items()}
            basis.append((pc, prow))
            basis.sort(key=lambda t: t[0])
            pivots += 1
        if r % 500 == 0:
            print("  row %5d/%d  pivots=%d  basis nnz avg=%.1f  hits=%d  work=%.2e  %.0fs"
                  % (r, nrows, pivots,
                     (sum(len(b[1]) for b in basis) / max(1, len(basis))),
                     hits_total, work, time.time() - t0), flush=True)
    print("RANK(A) over F101 = %d  (%.0fs)" % (pivots, time.time() - t0), flush=True)
    print("basis nnz avg = %.1f, max = %d"
          % (sum(len(b[1]) for b in basis) / max(1, len(basis)),
             max((len(b[1]) for b in basis), default=0)), flush=True)
    print("rank of [A|b] over F101 = %d (b is outside the image iff the augmented rank "
          "is rank(A)+1)" % (pivots + 1), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
