#!/usr/bin/env python3
"""Exact rational certificate from a support chosen by the pursuit.

Given a set of rows (the support) and a right-hand-side row t, express row_t
in the span of the support in exact rational arithmetic and check the result.

The pivot equations are found by an elimination over F101 (they are the
equations that became pivots, so the square system they give is nonsingular
modulo 101 and hence nonsingular over Q); the square system is then solved
over Q with a fraction-free elimination, and the answer is checked against
every one of the 2516 chart columns.

The certificate is y = e_t - sum(beta_i e_{s_i}); its pairing with the right-
hand side is b_t - sum(beta_i b_{s_i}), and every row of the support that
carries no right-hand-side value contributes nothing to it.

usage: exact_from_support.py <hunt json> <target>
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
    """Solve M x = rhs over Q, exactly, fraction-free with content removal."""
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
    selected = [int(r) for r in hunt["selected"]]
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rows_mono = [tuple(int(x) for x in s.split()) for s in d["rows"]]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, v))

    k = len(selected)
    print(f"target {target} (b = {rhs.get(target)}), support {k} rows", flush=True)

    G = np.zeros((k, ncols), dtype=np.int64)
    for i, r in enumerate(selected):
        for c, v in byrow.get(r, []):
            G[i, c] = v
    bvec = np.zeros(ncols, dtype=np.int64)
    for c, v in byrow.get(target, []):
        bvec[c] = v

    # the pivot equations of an elimination over F101 of [G^T | target]
    H = np.zeros((ncols, k), dtype=np.int32)
    for i in range(k):
        H[:, i] = (G[i] % P).astype(np.int32)
    eqperm = list(range(ncols))
    rank = 0
    piv = []
    for c in range(k):
        nz = np.nonzero(H[rank:, c])[0]
        if len(nz) == 0:
            continue
        r = rank + int(nz[0])
        if r != rank:
            H[rank], H[r] = H[r], H[rank]
            eqperm[rank], eqperm[r] = eqperm[r], eqperm[rank]
        inv = pow(int(H[rank, c]) % P, P - 2, P)
        H[rank] = (H[rank].astype(np.int64) * inv % P).astype(np.int32)
        for r in range(rank + 1, ncols):
            f = H[r, c]
            if f:
                H[r] = (H[r].astype(np.int64) - f * H[rank].astype(np.int64)) % P
        piv.append(c)
        rank += 1
        if rank == k:
            break
    print(f"rank over F{P} of the support: {rank} of {k}  "
          f"({time.time()-t0:.0f}s)", flush=True)
    if rank < k:
        print("the selected rows are dependent over F_p")
        return 1

    M = [[int(G[piv[i]][eqperm[j]]) for i in range(rank)] for j in range(rank)]
    bb = [int(bvec[eqperm[j]]) for j in range(rank)]
    print(f"solving the {rank} x {rank} square system over Q ...", flush=True)
    t1 = time.time()
    try:
        x = solve_exact(M, bb)
    except Exception as e:
        print(f"the exact solve failed: {e}")
        return 1
    print(f"  solved in {time.time()-t1:.0f}s", flush=True)

    beta = [Fr(0)] * k
    for i in range(rank):
        beta[piv[i]] = x[i]

    bad = 0
    first = []
    for c in range(ncols):
        s = Fr(0)
        for i in range(k):
            if beta[i] and G[i, c]:
                s += int(G[i, c]) * beta[i]
        if s != bvec[c]:
            bad += 1
            if len(first) < 3:
                first.append((c, s - Fr(bvec[c])))
    print(f"columns checked: {ncols}, failures: {bad}  {time.time()-t0:.0f}s",
          flush=True)
    if bad:
        print("the rational solution does not annihilate the columns")
        for c, v in first:
            print(f"   column {c}: residual {v}")
        return 1

    y = {target: Fr(1)}
    nz = 0
    for i, r in enumerate(selected):
        if beta[i]:
            y[r] = y.get(r, Fr(0)) - beta[i]
            nz += 1
    val = Fr(0)
    for r, w in y.items():
        if r in rhs:
            val += w * rhs[r]
    print(f"support (non-zero weights): {nz} of {k};  y . b = {val}", flush=True)
    if val == 0:
        print("the pairing with the right-hand side vanishes")
        return 1

    den = 1
    for w in y.values():
        den = den * w.denominator // gcd(den, w.denominator)
    ys = {r: int(w * den) for r, w in y.items()}
    print(f"certificate support {len(ys)} rows, common denominator {den}", flush=True)

    out = {
        "rows": {str(r): [list(rows_mono[r]), ys[r]] for r in sorted(ys)},
        "row_monomials": {str(r): list(rows_mono[r]) for r in sorted(ys)},
        "denominator": den,
        "y_dot_b": str(val),
        "y_dot_b_scaled": int(val * den),
        "target_row": target,
        "support_rows": sorted(selected),
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / ("certificate_from_support_%d.json" % target)).write_text(
        json.dumps(out, indent=1))
    print(f"wrote certificate_from_support_{target}.json  ({time.time()-t0:.0f}s)",
          flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
