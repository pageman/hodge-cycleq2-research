#!/usr/bin/env python3
"""Hunt for a Farkas certificate for card 88303bcf by expressing the DIFFERENCE
of two right-hand-side rows in the span of the right-hand-side-free rows.

Why the difference.  A left null vector y of the reduced system with y . b != 0
is a certificate that the chart equation has no rational solution.  The
sibling card built one as y = e_t - sum(beta_i e_s_i) with t a right-hand-side
row, and for this card every such relation paired to zero with the right-hand
side: the contributions of the right-hand-side rows in the support cancelled
the target's own value exactly.

The fix is to move the whole pairing out of the support.  If the support
consists only of rows on which b vanishes, then any relation
row_t - row_u = sum(beta_i row_s_i) with s_i all free of the right-hand side
gives y = e_t - e_u - sum(beta_i e_s_i) with

    y . b = b_t - b_u,

which is non-zero as soon as the two rows carry different values, and no
choice of the beta_i can change it.

usage: hunt_pair.py <t> <u> [max_steps]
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
    t = int(sys.argv[1])
    u = int(sys.argv[2])
    LIMIT = int(sys.argv[3]) if len(sys.argv) > 3 else 600
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    ent = np.array(d["entries"], dtype=np.int64)
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    rows_mono = [tuple(int(x) for x in s.split()) for s in d["rows"]]

    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, v))

    print(f"target rows {t} (b = {rhs.get(t)}) and {u} (b = {rhs.get(u)})", flush=True)
    if t not in rhs or u not in rhs:
        print("both rows must carry a right-hand-side value")
        return 1
    if rhs[t] == rhs[u]:
        print("the two values are equal: the pairing would vanish")
        return 1

    tgt = {}
    for c, v in byrow.get(t, []):
        tgt[c] = tgt.get(c, 0) + v
    for c, v in byrow.get(u, []):
        tgt[c] = tgt.get(c, 0) - v

    cand = [r for r in range(nrows) if r not in rhs]
    if len(sys.argv) > 4 and sys.argv[4] == "all":
        cand = [r for r in range(nrows) if r != t and r != u]
    print(f"candidates: {len(cand)} rows free of the right-hand side", flush=True)

    C = np.zeros((len(cand), ncols), dtype=np.int32)
    for i, r in enumerate(cand):
        for c, v in byrow.get(r, []):
            C[i, c] = v % P
    res = np.zeros(ncols, dtype=np.int64)
    for c, v in tgt.items():
        res[c] = v % P

    selected = []
    ok = True
    for step in range(LIMIT):
        cols = np.nonzero(res)[0]
        if len(cols) == 0:
            break
        c = int(cols[0])
        hit = np.nonzero(C[:, c])[0]
        if len(hit) == 0:
            print(f"step {step}: no candidate carries column {c}", flush=True)
            ok = False
            break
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
        upd = (C[nzr].astype(np.int64) - fac[nzr][:, None] * C[best].astype(np.int64)[None, :]) % P
        C[nzr] = upd.astype(np.int32)
        C[best] = 0
        selected.append(r_best)
        if step % 50 == 0:
            print(f"  step {step}: pivot col {c}, row {r_best}, residual nnz "
                  f"{int((res != 0).sum())}  {time.time()-t0:.0f}s", flush=True)
    print(f"phase 1: {len(selected)} rows selected, residual nnz "
          f"{int((res != 0).sum())}  {time.time()-t0:.0f}s", flush=True)
    if not ok or int((res != 0).sum()) != 0:
        print("the difference of the two rows is not in the span of the selection")
        return 1

    k = len(selected)
    G = np.zeros((k, ncols), dtype=np.int64)
    for i, r in enumerate(selected):
        for c, v in byrow.get(r, []):
            G[i, c] = v
    bvec = np.zeros(ncols, dtype=np.int64)
    for c, v in tgt.items():
        bvec[c] = v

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
    print(f"rank over F{P} of the support: {rank} of {k}  {time.time()-t0:.0f}s", flush=True)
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
    print(f"columns checked: {ncols}, failures: {bad}  {time.time()-t0:.0f}s", flush=True)
    if bad:
        print("the rational solution does not annihilate the columns")
        for c, v in first:
            print(f"   column {c}: residual {v}")
        return 1

    # the certificate: y = e_t - e_u - sum(beta_i e_s_i)
    y = {t: Fr(1), u: Fr(-1)}
    for i, r in enumerate(selected):
        if beta[i]:
            y[r] = y.get(r, Fr(0)) - beta[i]
    val = Fr(0)
    for r, w in y.items():
        if r in rhs:
            val += w * rhs[r]
    print("y . b =", val, flush=True)
    if val == 0:
        print("the pairing with the right-hand side vanishes")
        return 1

    den = 1
    for w in y.values():
        den = den * w.denominator // gcd(den, w.denominator)
    ys = {r: int(w * den) for r, w in y.items()}
    print(f"support {len(ys)} rows, common denominator {den}", flush=True)

    out = {
        "rows": {str(r): [list(rows_mono[r]), ys[r]] for r in sorted(ys)},
        "row_monomials": {str(r): list(rows_mono[r]) for r in sorted(ys)},
        "denominator": den,
        "y_dot_b": str(val),
        "y_dot_b_scaled": int(val * den),
        "target_row": t,
        "second_row": u,
        "support_rows": sorted(selected),
        "seconds": round(time.time() - t0, 1),
    }
    tag = "_p%d_%d" % (t, u)
    (HERE / ("certificate_pair%s.json" % tag)).write_text(json.dumps(out, indent=1))
    print(f"wrote certificate_pair{tag}.json  {time.time()-t0:.0f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
