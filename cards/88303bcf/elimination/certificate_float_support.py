#!/usr/bin/env python3
"""The certificate: solve the pursuit's support system, prune it, solve exactly.

The pursuit expresses a right-hand-side row in the span of the right-hand-
side-free rows; that support is large and redundant (the earlier 210-row
support reduced to a 24-row relation over Q).  So:

  1. solve the system over the reals -- the least-squares solution, which for
     a consistent system is the exact solution -- and read off which
     coefficients are numerically zero; those rows are dropped from the
     support;
  2. solve the remaining system over Q, exactly, with a fraction-free
     elimination whose pivot equations are found over F101;
  3. check the answer against every one of the 2516 chart columns and compute
     the pairing with the right-hand side.

The reals are used only to prune; the verdict is decided by step 2 and 3.

usage: certificate_float_support.py <hunt json> <target>
"""
import json, sys, time
from fractions import Fraction as Fr
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
P = 101


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def solve_exact(M, rhs):
    n = len(M)
    A = [row[:] for row in M]
    b = list(rhs)
    for k in range(n):
        piv = None
        for i in range(k, n):
            if A[i][k]:
                piv = i
                break
        if piv is None:
            raise ZeroDivisionError("singular at column %d" % k)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            b[k], b[piv] = b[piv], b[k]
        pk = A[k][k]
        ak = A[k]
        for i in range(k + 1, n):
            if A[i][k] == 0:
                continue
            g = gcd(A[i][k], pk)
            a = A[i][k] // g
            c = pk // g
            ai = A[i]
            for j in range(k, n):
                ai[j] = c * ai[j] - a * ak[j]
            ai[k] = 0
            b[i] = c * b[i] - a * b[k]
            g2 = abs(b[i])
            for j in range(k + 1, n):
                g2 = gcd(g2, ai[j])
            if g2 > 1:
                for j in range(k + 1, n):
                    ai[j] //= g2
                b[i] //= g2
        g3 = abs(A[k][k])
        for j in range(k + 1, n):
            g3 = gcd(g3, A[k][j])
        g3 = gcd(g3, abs(b[k]))
        if g3 > 1:
            for j in range(k, n):
                A[k][j] //= g3
            b[k] //= g3
    x = [Fr(0)] * n
    for i in range(n - 1, -1, -1):
        s = Fr(b[i])
        for j in range(i + 1, n):
            if A[i][j] and x[j]:
                s -= A[i][j] * x[j]
        x[i] = s / A[i][i]
    return x


def main():
    t0 = time.time()
    hunt = json.loads((HERE / sys.argv[1]).read_text())
    target = int(sys.argv[2])
    support = [int(r) for r in hunt["selected"]]
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rows_mono = [tuple(int(x) for x in s.split()) for s in d["rows"]]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, v))

    m = len(support)
    print(f"target {target} (b = {rhs.get(target)}), support {m} rows", flush=True)
    A = np.zeros((ncols, m), dtype=np.float64)
    for i, r in enumerate(support):
        for c, v in byrow.get(r, []):
            A[c, i] = v
    t = np.zeros(ncols, dtype=np.float64)
    for c, v in byrow.get(target, []):
        t[c] = v

    print("solving over the reals (least squares) ...", flush=True)
    t1 = time.time()
    beta, res, rank, sv = np.linalg.lstsq(A, t, rcond=None)
    print(f"  lstsq in {time.time()-t1:.0f}s, rank {rank}, "
          f"||A b - t|| = {np.linalg.norm(A @ beta - t):.3g}", flush=True)
    scale = np.abs(beta).max()
    keep = [i for i in range(m) if abs(beta[i]) > 1e-9 * max(1.0, scale)]
    print(f"  {len(keep)} of {m} coefficients survive the prune", flush=True)

    sub = [support[i] for i in keep]
    k = len(sub)
    G = np.zeros((k, ncols), dtype=np.int64)
    for i, r in enumerate(sub):
        for c, v in byrow.get(r, []):
            G[i, c] = v
    bvec = np.zeros(ncols, dtype=np.int64)
    for c, v in byrow.get(target, []):
        bvec[c] = v

    H = np.zeros((ncols, k), dtype=np.int32)
    for i in range(k):
        H[:, i] = (G[i] % P).astype(np.int32)
    eqperm = list(range(ncols))
    rankp = 0
    piv = []
    for c in range(k):
        nz = np.nonzero(H[rankp:, c])[0]
        if len(nz) == 0:
            continue
        r = rankp + int(nz[0])
        if r != rankp:
            H[rankp], H[r] = H[r], H[rankp]
            eqperm[rankp], eqperm[r] = eqperm[r], eqperm[rankp]
        inv = pow(int(H[rankp, c]) % P, P - 2, P)
        H[rankp] = (H[rankp].astype(np.int64) * inv % P).astype(np.int32)
        for r in range(rankp + 1, ncols):
            f = H[r, c]
            if f:
                H[r] = (H[r].astype(np.int64) - f * H[rankp].astype(np.int64)) % P
        piv.append(c)
        rankp += 1
        if rankp == k:
            break
    print(f"  rank over F{P} of the pruned support: {rankp} of {k}  "
          f"({time.time()-t0:.0f}s)", flush=True)
    if rankp < k:
        print("  the pruned rows are dependent over F_p")
        return 1

    M = [[int(G[piv[i]][eqperm[j]]) for i in range(rankp)] for j in range(rankp)]
    bb = [int(bvec[eqperm[j]]) for j in range(rankp)]
    print(f"  solving the {rankp} x {rankp} square system over Q ...", flush=True)
    t2 = time.time()
    try:
        x = solve_exact(M, bb)
    except Exception as e:
        print(f"  the exact solve failed: {e}")
        return 1
    print(f"    solved in {time.time()-t2:.0f}s", flush=True)

    betaq = [Fr(0)] * k
    for i in range(rankp):
        betaq[piv[i]] = x[i]

    bad = 0
    first = []
    for c in range(ncols):
        s = Fr(0)
        for i in range(k):
            if betaq[i] and G[i, c]:
                s += int(G[i, c]) * betaq[i]
        if s != bvec[c]:
            bad += 1
            if len(first) < 3:
                first.append((c, s - Fr(bvec[c])))
    print(f"  columns checked: {ncols}, failures: {bad}  ({time.time()-t0:.0f}s)",
          flush=True)
    if bad:
        print("  the rational solution does not annihilate the columns")
        for c, v in first:
            print(f"     column {c}: residual {v}")
        return 1

    y = {target: Fr(1)}
    nz = 0
    for i, r in enumerate(sub):
        if betaq[i]:
            y[r] = y.get(r, Fr(0)) - betaq[i]
            nz += 1
    val = Fr(0)
    for r, w in y.items():
        if r in rhs:
            val += w * rhs[r]
    print(f"  certificate support {nz} rows;  y . b = {val}", flush=True)
    if val == 0:
        print("  the pairing with the right-hand side vanishes")
        return 1

    den = 1
    for w in y.values():
        den = den * w.denominator // gcd(den, w.denominator)
    ys = {r: int(w * den) for r, w in y.items()}
    print(f"  common denominator {den}", flush=True)
    out = {
        "rows": {str(r): [list(rows_mono[r]), ys[r]] for r in sorted(ys)},
        "row_monomials": {str(r): list(rows_mono[r]) for r in sorted(ys)},
        "denominator": den,
        "y_dot_b": str(val),
        "y_dot_b_scaled": int(val * den),
        "target_row": target,
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / ("certificate_sum_%d.json" % target)).write_text(json.dumps(out, indent=1))
    print(f"  wrote certificate_sum_{target}.json  ({time.time()-t0:.0f}s)", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
