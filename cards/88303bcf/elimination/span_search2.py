#!/usr/bin/env python3
"""A source-bearing row in the span of the collected supports: the certificate.

The greedy search produces relations whose support carries no source term, so
their value on the right-hand side is zero.  This script asks the other
question: is a row that CARRIES a source term in the span of the collected
supports?  If A_r = sum_j nu_j A_{S_j}, then

    y = e_r - sum_j nu_j e_{S_j}

annihilates every column, and its value on the right-hand side is
b_r - sum_j nu_j b_{S_j}, which is non-zero unless the source values cancel.

Everything is over F101 here; the coefficients are lifted to Q afterwards.

    python3 span_search2.py
"""
import glob
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
P = 101


def rref_with_map(N):
    """Reduced row echelon form of N (n x m), with the row-operation matrix R
    so that E = R N.  R is n x n."""
    E = N.copy()
    n = E.shape[0]
    R = np.eye(n, dtype=np.int32)
    pivots = []
    r = 0
    for c in range(E.shape[1]):
        if r >= n:
            break
        nz = np.nonzero(E[r:, c])[0]
        if len(nz) == 0:
            continue
        rr = r + int(nz[0])
        if rr != r:
            E[[r, rr]] = E[[rr, r]]
            R[[r, rr]] = R[[rr, r]]
        inv = pow(int(E[r, c]), P - 2, P)
        E[r] = (E[r].astype(np.int64) * inv % P).astype(np.int32)
        R[r] = (R[r].astype(np.int64) * inv % P).astype(np.int32)
        below = np.nonzero(E[r + 1:, c])[0] + r + 1
        if len(below):
            f = E[below, c].astype(np.int64)[:, None]
            E[below] = ((E[below].astype(np.int64) - f * E[r].astype(np.int64)[None, :]) % P).astype(np.int32)
            R[below] = ((R[below].astype(np.int64) - f * R[r].astype(np.int64)[None, :]) % P).astype(np.int32)
        pivots.append(c)
        r += 1
    return E[:r], R[:r], pivots


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    ent = np.array(d["entries"], dtype=np.int64)
    rhs = {int(r): v for r, v in d["rhs"]}
    brows = sorted(rhs)

    sup = {}
    for f in sorted(glob.glob(str(HERE / "sparse_null_f101_d*.json"))):
        j = json.loads(Path(f).read_text())
        sup[Path(f).stem[len("sparse_null_f101"):]] = j["support"]
    S = sorted({int(r) for v in sup.values() for r in v})
    Sset = set(S)
    print("supports: %d, distinct rows: %d" % (len(sup), len(S)), flush=True)

    N = np.zeros((len(S), ncols), dtype=np.int32)
    pos = {r: i for i, r in enumerate(S)}
    m = np.isin(ent[:, 0], S)
    N[[pos[int(r)] for r in ent[m, 0]], ent[m, 1]] = (ent[m, 2] % P).astype(np.int32)
    E, R, pivots = rref_with_map(N)
    print("rank of the supports: %d of %d rows (%.0fs)"
          % (len(pivots), len(S), time.time() - t0), flush=True)

    out = []
    for r in brows:
        if r in Sset:
            continue
        mm = ent[:, 0] == r
        v = np.zeros(ncols, dtype=np.int64)
        v[ent[mm, 1]] = ent[mm, 2] % P
        w = v.copy()
        x = np.zeros(len(pivots), dtype=np.int64)
        for i, c in enumerate(pivots):
            if w[c]:
                x[i] = w[c] % P
                w = (w - int(w[c]) * E[i].astype(np.int64)) % P
        if not w.any():
            nu = (x.astype(np.int64)[:, None] * R.astype(np.int64)).sum(axis=0) % P
            bval = int(rhs[r]) - sum(int(nu[j]) * int(rhs.get(S[j], 0)) for j in range(len(S)))
            out.append((r, [int(vv) for vv in nu], bval % P))
    print("source-bearing rows outside the supports that lie in their span: %d"
          % len(out), flush=True)
    for r, nu, bval in out[:10]:
        print("   row %d (b = %d), value on the right-hand side = %d"
              % (r, rhs[r], bval), flush=True)
    if not out:
        print("none: the source-bearing rows are outside the span of the supports")
        return 1
    best = None
    for r, nu, bval in out:
        if bval != 0:
            best = (r, nu, bval)
            break
    if best is None:
        print("every hit cancels the source values")
        return 1
    r, nu, bval = best
    res = {"modulus": P, "source_row": r, "support_rows": S,
           "nu": {str(S[j]): int(nu[j]) for j in range(len(S)) if nu[j]},
           "y_dot_b_mod": int(bval), "seconds": round(time.time() - t0, 1)}
    (HERE / "span_hit2.json").write_text(json.dumps(res, indent=1))
    print("wrote span_hit2.json (row %d, value %d)" % (r, bval), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())