#!/usr/bin/env python3
"""The exact certificate from the free-only pursuit for the target 884.

elimination/hunt_float.py expressed the right-hand-side row 884 in the span of
the right-hand-side-free rows with a matching pursuit over the reals: it
converged, with 2334 selected rows and a residual of zero.  Since every
selected row carries no right-hand-side value, the functional

    y = e_884 - sum_z beta_z e_z

annihilates every chart column and has pairing y . b = b_884 = 144 != 0.
That is a Farkas certificate of card 88303bcf - if the coefficients beta are
exact.

The reals choose the support; the exact rational coefficients are decided
here:

  * the 2334 x 2516 system is solved over the reals (QR, no normal equations)
    to get a first approximation of the coefficients,
  * the entries that are numerically zero are dropped (the report prints the
    magnitude distribution, so the cut is visible),
  * the remaining rows are solved exactly with a fraction-free Bareiss
    elimination on a set of pivot equations, and the relation is checked
    against ALL 2516 columns, exactly.

    python3 exact_from_pursuit.py [target] [threshold]
"""
import json, sys, time
from fractions import Fraction as Fr
from pathlib import Path
import numpy as np
import scipy.linalg

HERE = Path(__file__).resolve().parent
P = 101

def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)

def bareiss_multi(A, B):
    n = len(A)
    M = [row[:] for row in A]
    m = len(B[0])
    BB = [list(col) for col in B]
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    M[k], M[r] = M[r], M[k]
                    BB[k], BB[r] = BB[r], BB[k]
                    break
            else:
                raise ZeroDivisionError("singular system")
        for i in range(k + 1, n):
            mik = M[i][k]
            for j in range(k + 1, n):
                num = M[i][j] * M[k][k] - mik * M[k][j]
                q, r = divmod(num, prev)
                if r != 0:
                    raise ArithmeticError("Bareiss division is not exact")
                M[i][j] = q
            for j in range(m):
                num = BB[i][j] * M[k][k] - mik * BB[k][j]
                q, r = divmod(num, prev)
                if r != 0:
                    raise ArithmeticError("Bareiss division is not exact (rhs)")
                BB[i][j] = q
            M[i][k] = 0
        prev = M[k][k]
    xs = []
    for j in range(m):
        x = [Fr(0)] * n
        for i in range(n - 1, -1, -1):
            s = Fr(BB[i][j])
            for l in range(i + 1, n):
                if M[i][l] and x[l]:
                    s -= M[i][l] * x[l]
            x[i] = s / Fr(M[i][i])
        xs.append(x)
    return xs

def main():
    t0 = time.time()
    target = int(sys.argv[1]) if len(sys.argv) > 1 else 884
    thresh = float(sys.argv[2]) if len(sys.argv) > 2 else 1e-6
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, int(v)))
    hunt = json.loads((HERE / ("float_hunt_%d.json" % target)).read_text())
    S = hunt["selected"]
    print("target %d (b = %d), pursuit support %d rows, residual nnz %d"
          % (target, rhs[target], len(S), hunt["residual_nnz"]), flush=True)

    A = np.zeros((len(S), ncols), dtype=np.float64)
    for i, r in enumerate(S):
        for c, v in byrow[r]:
            A[i, c] = v
    t = np.zeros(ncols, dtype=np.float64)
    for c, v in byrow[target]:
        t[c] = v
    print("built the dense system (%.0fs)" % (time.time() - t0), flush=True)

    # A is (support x columns); the system is A^T beta = t
    beta, res, rank, sv = scipy.linalg.lstsq(A.T, t, lapack_driver="gelsd")
    print("the real solution: residual %.3g, numerical rank %d of %d, "
          "smallest/largest singular value %.3g (%.0fs)"
          % (float(np.abs(A.T @ beta - t).max()), rank, len(S),
             float(sv[-1] / sv[0]), time.time() - t0), flush=True)
    a = np.abs(beta)
    order = np.argsort(-a)
    print("the largest coefficients:", flush=True)
    for i in order[:40]:
        print("   row %5d  % .6e" % (S[i], beta[i]), flush=True)
    print("   ...", flush=True)
    for i in order[-5:]:
        print("   row %5d  % .6e" % (S[i], beta[i]), flush=True)
    np.save(HERE / ("float_beta_%d.npy" % target), beta)
    (HERE / ("float_beta_%d.json" % target)).write_text(json.dumps(
        {"target": target, "support": S, "beta": [float(x) for x in beta],
         "rank": int(rank), "residual": float(np.abs(A @ beta - t).max()),
         "seconds": round(time.time() - t0, 1)}, indent=1))

    keep = [i for i in range(len(S)) if a[i] > thresh]
    print("entries above the threshold %g: %d" % (thresh, len(keep)), flush=True)
    if not keep or len(keep) > 600:
        print("the cut is not usable; stop here")
        return 1

    # --- the exact solve on the kept rows ---
    K = [S[i] for i in keep]
    m = len(K)
    E = np.zeros((m, ncols), dtype=np.int32)
    for i, r in enumerate(K):
        for c, v in byrow[r]:
            E[i, c] = int(v) % P
    W = E.copy()
    pivrows = []
    pivcols = []
    rk = 0
    for c in range(ncols):
        nz = np.nonzero(W[rk:, c])[0]
        if len(nz) == 0:
            continue
        rr = rk + int(nz[0])
        if rr != rk:
            W[[rk, rr]] = W[[rr, rk]]
        inv = pow(int(W[rk, c]) % P, P - 2, P)
        W[rk] = (W[rk].astype(np.int64) * inv % P).astype(np.int32)
        below = np.nonzero(W[rk+1:, c])[0] + rk + 1
        if len(below):
            f = W[below, c].astype(np.int32)[:, None]
            W[below] = (W[below].astype(np.int64) - f * W[rk].astype(np.int64)[None, :]) % P
        W[rk+1:, c] = 0
        pivrows.append(rk)
        pivcols.append(c)
        rk += 1
        if rk == m:
            break
    print("rank of the kept rows over F%d: %d of %d (%.0fs)"
          % (P, rk, m, time.time() - t0), flush=True)
    if rk < m:
        print("the kept rows are dependent modulo F%d; lower the threshold" % P)
        return 1

    M = []
    B = []
    for i in range(m):
        row = dict(byrow[K[pivrows[i]]])
        M.append([row.get(pc, 0) for pc in pivcols])
        B.append([sum(int(v) * 0 for _ in [])] if False else
                 [sum(int(byrow[target][cc][1]) if False else 0 for cc in [])])
    tt = dict(byrow[target])
    for i in range(m):
        B[i] = [tt.get(pivcols[i], 0)]
    try:
        xs = bareiss_multi(M, B)
    except Exception as e:
        print("the exact solve failed: %s" % e, flush=True)
        return 1
    beta_ex = {K[pivrows[i]]: xs[0][i] for i in range(m)}
    nonzero = {r: v for r, v in beta_ex.items() if v}
    print("the exact solution has %d non-zero rows (%.0fs)"
          % (len(nonzero), time.time() - t0), flush=True)

    # --- verify against every column, exactly ---
    bad = 0
    for c in range(ncols):
        s = Fr(0)
        for r, v in nonzero.items():
            for cc, vv in byrow[r]:
                if cc == c:
                    s += vv * v
        want = Fr(0)
        for cc, vv in byrow[target]:
            if cc == c:
                want += vv
        if s != want:
            bad += 1
    print("columns not satisfied: %d" % bad, flush=True)
    if bad:
        print("FAIL: the exact relation does not hold over Q")
        return 1
    pair = Fr(rhs[target])
    print("the pairing with the right-hand side: %s" % pair, flush=True)
    den = 1
    for v in nonzero.values():
        den = den * v.denominator // gcd(den, v.denominator)
    scaled = {r: int(v * den) for r, v in nonzero.items()}
    rowsmono = [tuple(int(x) for x in s.split()) for s in d["rows"]]
    out = {
        "verdict": "PASS",
        "rows": {str(target): den},
        "row_monomials": {str(target): list(rowsmono[target])},
        "free_rows": {str(r): scaled[r] for r in sorted(scaled)},
        "denominator": den,
        "y_dot_b": str(pair),
        "y_dot_b_scaled": int(pair * den),
        "support_size": len(scaled) + 1,
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / ("certificate_exact_%d.json" % target)).write_text(json.dumps(out, indent=1))
    print("wrote certificate_exact_%d.json (%.0fs)" % (target, time.time() - t0), flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())
