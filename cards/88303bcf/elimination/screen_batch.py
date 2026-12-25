#!/usr/bin/env python3
"""Screen many right-hand-side targets for a Farkas certificate.

For each right-hand-side row t the script

  1. sweeps over F101 to express row_t in the span of a small set of rows
     (the same sweep the sibling card used: the first non-zero column of the
     residual is eliminated from every candidate, and the candidate that meets
     the residual in the most non-zero positions is selected);

  2. SCREENS the sweep's support: the pivot equations of the modular
     elimination of the square system give a system that is nonsingular
     modulo 101 and hence over Q; its solution modulo 101 is computed here,
     and so is the value of the relation on the right-hand side.

The screen is sound in one direction: if the value of the relation on the
right-hand side is NON-ZERO modulo 101, then its rational value is non-zero
(the rational solution reduces modulo 101, since the pivot matrix is
nonsingular modulo 101), so the relation is a certificate.  A zero modulo 101
is inconclusive, and the candidates with a zero screen are logged with the
size of their support so that they can be lifted exactly if needed.

    python3 screen_batch.py <targets, comma separated> [max_steps]
"""
import json, sys, time
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
P = 101


def sweep(d, target, LIMIT):
    """Phase 1: express row_target in the span of a small set of rows."""
    nrows, ncols = d["nrows"], d["ncols"]
    ent = d["entries"]
    byrow = {}
    for r, c, v in ent:
        byrow.setdefault(r, []).append((c, v))
    cand = [r for r in range(nrows) if r != target]
    row2c = {r: i for i, r in enumerate(cand)}
    C = np.zeros((len(cand), ncols), dtype=np.int32)
    for r, c, v in ent:
        if r in row2c:
            C[row2c[r], c] = int(v) % P
    res = np.zeros(ncols, dtype=np.int64)
    for c, v in byrow.get(target, []):
        res[c] = int(v) % P
    selected = []
    for step in range(LIMIT):
        cols = np.nonzero(res)[0]
        if len(cols) == 0:
            break
        c = int(cols[0])
        hit = np.nonzero(C[:, c])[0]
        if len(hit) == 0:
            return selected, None
        nzmask = res != 0
        scores = np.zeros(len(cand), dtype=np.int64)
        sub = C[hit][:, nzmask]
        scores[hit] = (sub != 0).sum(axis=1)
        best = int(hit[int(np.argmax(scores[hit]))])
        r_best = int(cand[best])
        inv = pow(int(C[best, c]), P - 2, P)
        f_res = int(res[c]) * inv % P
        res = (res - f_res * C[best].astype(np.int64)) % P
        fac = C[:, c].astype(np.int64) * inv % P
        nzr = np.nonzero(fac)[0]
        upd = (C[nzr].astype(np.int64)
               - fac[nzr][:, None] * C[best].astype(np.int64)[None, :]) % P
        C[nzr] = upd.astype(np.int32)
        C[best] = 0
        selected.append(r_best)
    if int((res != 0).sum()):
        return selected, None
    return selected, res


def screen(d, target, support, P=1000000007):
    """The value of the relation on the right-hand side, modulo 101."""
    ncols = d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, v))
    m = len(support)
    G = np.zeros((ncols, m), dtype=np.int64)
    for i, r in enumerate(support):
        for c, v in byrow.get(r, []):
            G[c, i] = int(v)
    b = np.zeros(ncols, dtype=np.int64)
    for c, v in byrow.get(target, []):
        b[c] = int(v)
    A = (G % P).astype(np.int64).copy()
    rowmap = np.arange(ncols)
    pivrows = []
    for k in range(m):
        nz = np.nonzero(A[k:, k])[0]
        if len(nz) == 0:
            return None, None, "dependent"
        r = k + int(nz[0])
        if r != k:
            A[[k, r]] = A[[r, k]]
            rowmap[[k, r]] = rowmap[[r, k]]
        inv = pow(int(A[k, k]), P - 2, P)
        A[k] = (A[k] * inv) % P
        below = np.nonzero(A[k + 1:, k])[0] + k + 1
        if len(below):
            f = A[below, k].astype(np.int64)[:, None]
            A[below] = (A[below] - f * A[k].astype(np.int64)[None, :]) % P
        A[k + 1:, k] = 0
        pivrows.append(int(rowmap[k]))
    # the square system on the pivot equations
    M = np.array([[int(G[r, i]) for i in range(m)] for r in pivrows], dtype=np.int64)
    M = (M % P).copy()
    bb = np.array([int(b[r]) for r in pivrows], dtype=np.int64) % P
    beta = np.zeros(m, dtype=np.int64)
    bb = bb.copy()
    for k in range(m):
        inv = pow(int(M[k, k]), P - 2, P)
        M[k] = (M[k] * inv) % P
        bb[k] = int(bb[k]) * inv % P
        below = np.nonzero(M[k + 1:, k])[0] + k + 1
        if len(below):
            f = M[below, k].astype(np.int64)[:, None]
            M[below] = (M[below] - f * M[k].astype(np.int64)[None, :]) % P
            bb[below] = (bb[below] - f[:, 0] * int(bb[k])) % P
    for k in range(m - 1, -1, -1):
        acc = int(bb[k])
        for j in range(k + 1, m):
            if M[k, j]:
                acc -= int(M[k, j]) * int(beta[j])
        beta[k] = acc % P
    # the relation is  row_target - sum_i beta_i row_{support_i} = 0
    val = int(rhs.get(target, 0)) % P
    for i, r in enumerate(support):
        if beta[i]:
            val -= int(beta[i]) * (int(rhs.get(r, 0)) % P)
    return val % P, beta, "ok"


def main():
    t0 = time.time()
    targets = [int(x) for x in sys.argv[1].split(",") if x.strip()]
    LIMIT = int(sys.argv[2]) if len(sys.argv) > 2 else 900
    d = json.loads((HERE / "system_f101.json").read_text())
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    out = {}
    for t in targets:
        if t not in rhs:
            continue
        selected, res = sweep(d, t, LIMIT)
        if res is None:
            print("target %d (b = %d): no representation within %d steps"
                  % (t, rhs[t], LIMIT), flush=True)
            continue
        val, beta, status = screen(d, t, selected)
        print("target %d (b = %d): support %d rows, screen %s (%s) (%.0fs)"
              % (t, rhs[t], len(selected), val, status, time.time() - t0), flush=True)
        if val is not None and val != 0:
            y = {str(t): 1}
            for i, r in enumerate(selected):
                if beta[i]:
                    y[str(r)] = int(-beta[i]) % P
            out[str(t)] = {"target": t, "support": sorted(selected), "y": y,
                           "screen": int(val), "b": rhs[t]}
            (HERE / ("screen_hit_%d.json" % t)).write_text(json.dumps(out, indent=1))
            print("   *** a non-zero screen: screen_hit_%d.json" % t, flush=True)
    print("done (%.0fs)" % (time.time() - t0), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
