#!/usr/bin/env python3
"""The rational certificate for card cbdcdbc9: a left null vector of the
reduced chart system over Q, with a non-zero pairing with the right-hand side.

The support is the one found over F101 by sparse_null_f101.py.  The same
square system is solved here in exact rational arithmetic (no floating point),
and the result is checked against every one of the 7143 chart columns.

The equations of the system are the 7143 chart columns and the unknowns are
the support rows, so the square system is A^T beta = A_tau1, with A^T of size
(chart columns) x (support rows).  The pivot equations and the pivot
variables are found by elimination over F101; the square system on those is
solved over Q with a fraction-free Bareiss elimination (falling back to
Gaussian elimination with exact fractions).

A left null vector y with y^T A = 0 and y . b != 0 is a Farkas certificate:
the inhomogeneous system A x = b has no solution over Q.
"""
import json
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
P = 101


def bareiss(A, b):
    """Solve A x = b over Q for a square integer A, fraction-free.

    Row pivoting only, so the leading principal minors stay the minors of the
    matrix and every division is exact; the divisions are checked.
    """
    n = len(A)
    M = [row[:] for row in A]
    bb = list(b)
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    M[k], M[r] = M[r], M[k]
                    bb[k], bb[r] = bb[r], bb[k]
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
            num = bb[i] * M[k][k] - mik * bb[k]
            q, r = divmod(num, prev)
            if r != 0:
                raise ArithmeticError("Bareiss division is not exact (rhs)")
            bb[i] = q
            M[i][k] = 0
        prev = M[k][k]
    x = [Fr(0)] * n
    for i in range(n - 1, -1, -1):
        s = Fr(bb[i])
        for j in range(i + 1, n):
            if M[i][j] and x[j]:
                s -= M[i][j] * x[j]
        x[i] = s / M[i][i]
    return x


def solve_over_q(A, b):
    """Solve A x = b over Q, exactly, by Gaussian elimination with Fractions."""
    n = len(A)
    M = [[Fr(x) for x in row] for row in A]
    bb = [Fr(x) for x in b]
    for k in range(n):
        nz = [i for i in range(k, n) if M[i][k]]
        if not nz:
            raise ZeroDivisionError("singular system")
        r = nz[0]
        if r != k:
            M[k], M[r] = M[r], M[k]
            bb[k], bb[r] = bb[r], bb[k]
        inv = Fr(1) / M[k][k]
        M[k] = [x * inv for x in M[k]]
        for i in range(k + 1, n):
            f = M[i][k]
            if f:
                M[i] = [x - f * y for x, y in zip(M[i], M[k])]
    x = [Fr(0)] * n
    for i in range(n - 1, -1, -1):
        s = bb[i] - sum((M[i][j] * x[j] for j in range(i + 1, n)), Fr(0))
        x[i] = s / M[i][i]
    return x


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    ent = d["entries"]
    byrow = {}
    for r, c, v in ent:
        byrow.setdefault(r, []).append((c, v))
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    rows_mono = [tuple(int(x) for x in s.split()) for s in d["rows"]]

    sn = json.loads((HERE / "sparse_null_f101.json").read_text())
    target = int(sn["target_row"])
    selected = sorted(int(i) for i in sn.get("selected", sn["support"]))
    k = len(selected)
    print(f"support {k} rows, target row {target}", flush=True)

    G = [[0] * ncols for _ in range(k)]
    for i, r in enumerate(selected):
        for c, v in byrow.get(r, []):
            G[i][c] = v
    b = [0] * ncols
    for c, v in byrow.get(target, []):
        b[c] = v

    # elimination of [G^T | b] over F_p: the pivot equations and variables
    H = [[G[i][c] % P for i in range(k)] for c in range(ncols)]
    eqperm = list(range(ncols))
    rank = 0
    piv = []
    for c in range(k):
        nz = [r for r in range(rank, ncols) if H[r][c]]
        if not nz:
            continue
        r = nz[0]
        if r != rank:
            H[rank], H[r] = H[r], H[rank]
            eqperm[rank], eqperm[r] = eqperm[r], eqperm[rank]
        inv = pow(H[rank][c] % P, P - 2, P)
        H[rank] = [(x * inv) % P for x in H[rank]]
        for r in range(rank + 1, ncols):
            f = H[r][c]
            if f:
                H[r] = [(x - f * y) % P for x, y in zip(H[r], H[rank])]
        piv.append(c)
        rank += 1
        if rank == k:
            break
    print(f"rank over F{P}: {rank} of {k}  {time.time()-t0:.0f}s", flush=True)
    if rank < k:
        print("the selected rows are dependent over F_p", flush=True)
        return 1

    # the square system on the original pivot equations
    A = [[G[piv[i]][eqperm[j]] for i in range(rank)] for j in range(rank)]
    bb = [b[eqperm[j]] for j in range(rank)]
    print(f"solving the {rank} x {rank} square system over Q ...", flush=True)
    try:
        x = bareiss(A, bb)
        print(f"  (Bareiss)  {time.time()-t0:.0f}s", flush=True)
    except Exception as e:
        print(f"  Bareiss failed ({e}); falling back to exact fractions", flush=True)
        x = solve_over_q(A, bb)
        print(f"  (fractions)  {time.time()-t0:.0f}s", flush=True)

    beta = [Fr(0)] * k
    for i in range(rank):
        beta[piv[i]] = x[i]
    y = {target: Fr(1)}
    for i in range(k):
        if beta[i]:
            y[selected[i]] = -beta[i]
    print("support (non-zero weights):", len(y), flush=True)

    bad = 0
    for c in range(ncols):
        s = Fr(0)
        for i in range(k):
            if beta[i] and G[i][c]:
                s += G[i][c] * beta[i]
        if s != 0:
            bad += 1
            if bad <= 3:
                print(f"  column {c}: residual {s}", flush=True)
    print(f"columns checked: {ncols}, failures: {bad}  {time.time()-t0:.0f}s", flush=True)
    if bad:
        print("the rational solution does not annihilate the columns", flush=True)
        return 1

    val = Fr(0)
    for r, w in y.items():
        if r in rhs:
            val += w * rhs[r]
    print("y . b =", val, flush=True)
    if val == 0:
        print("the pairing with the right-hand side vanishes", flush=True)
        return 1

    den = 1
    for w in y.values():
        den = den * w.denominator // gcd(den, w.denominator)
    ys = {r: int(w * den) for r, w in y.items()}
    print("support", len(ys), " common denominator", den, flush=True)

    out = {
        "rows": {str(r): [list(rows_mono[r]), ys[r]] for r in sorted(ys)},
        "row_monomials": {str(r): list(rows_mono[r]) for r in sorted(ys)},
        "denominator": den,
        "y_dot_b": str(val),
        "y_dot_b_scaled": int(val * den),
        "target_row": target,
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / "certificate.json").write_text(json.dumps(out, indent=1))
    print(f"wrote {HERE / 'certificate.json'}  {time.time()-t0:.0f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
