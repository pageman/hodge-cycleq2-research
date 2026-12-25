#!/usr/bin/env python3
"""Screen every right-hand-side target against a restricted pool of rows.

The pool is the union of the supports of the relations already collected for
this card (the free rows of supports.json and of the two known relations)
together with all the right-hand-side rows.  With a pool of a few hundred
rows the sweep is cheap, so every right-hand-side target can be tried, and
the support of the relation it produces stays small enough to be packaged.

For every target the script computes

  * the support of a relation row_t = sum_j c_j row_{z_j} over the pool,
  * the value of that relation on the right-hand side, exactly, in rational
    arithmetic: the pivot equations of the modular elimination give a square
    system that is nonsingular modulo 101 and hence over Q, it is solved by a
    fraction-free Bareiss elimination, and the solution is checked against
    EVERY one of the 2516 chart columns.

A non-zero value is a Farkas certificate.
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


def bareiss(A, b):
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
        x[i] = s / Fr(M[i][i])
    return x


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rows_mono = [tuple(int(x) for x in s.split()) for s in d["rows"]]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, v))

    # the pool: the collected free rows and every right-hand-side row
    pool = set()
    sup = json.loads((HERE / "supports.json").read_text())
    for v in sup.values():
        pool |= {int(r) for r in v}
    rel = json.loads((HERE / "exact_relation.json").read_text())
    pool |= {int(r) for r in rel["support"]}
    rel4 = json.loads((HERE / "exact_relation_d884.json").read_text())
    pool |= {int(r) for r in rel4["support"]}
    pool |= set(rhs)
    pool = sorted(pool)
    print("pool: %d rows" % len(pool), flush=True)

    results = {}
    for target in sorted(rhs):
        cand = [r for r in pool if r != target]
        pos = {r: i for i, r in enumerate(cand)}
        C = np.zeros((len(cand), ncols), dtype=np.int32)
        for r, c, v in d["entries"]:
            if r in pos:
                C[pos[r], c] = int(v) % P
        res = np.zeros(ncols, dtype=np.int64)
        for c, v in byrow.get(target, []):
            res[c] = int(v) % P
        selected = []
        for step in range(1200):
            cols = np.nonzero(res)[0]
            if len(cols) == 0:
                break
            c = int(cols[0])
            hit = np.nonzero(C[:, c])[0]
            if len(hit) == 0:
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
            upd = (C[nzr].astype(np.int64)
                   - fac[nzr][:, None] * C[best].astype(np.int64)[None, :]) % P
            C[nzr] = upd.astype(np.int32)
            C[best] = 0
            selected.append(r_best)
        if int((res != 0).sum()):
            print("target %d (b = %d): no relation within the pool (%d steps)"
                  % (target, rhs[target], len(selected)), flush=True)
            continue
        # the exact rational decision
        m = len(selected)
        G = np.zeros((ncols, m), dtype=np.int64)
        for i, r in enumerate(selected):
            for c, v in byrow.get(r, []):
                G[c, i] = int(v)
        b = np.zeros(ncols, dtype=np.int64)
        for c, v in byrow.get(target, []):
            b[c] = int(v)
        A = (G % P).astype(np.int32).copy()
        rowmap = np.arange(ncols)
        pivrows = []
        for k in range(m):
            nz = np.nonzero(A[k:, k])[0]
            if len(nz) == 0:
                break
            r = k + int(nz[0])
            if r != k:
                A[[k, r]] = A[[r, k]]
                rowmap[[k, r]] = rowmap[[r, k]]
            inv = pow(int(A[k, k]), P - 2, P)
            A[k] = (A[k].astype(np.int64) * inv % P).astype(np.int32)
            below = np.nonzero(A[k + 1:, k])[0] + k + 1
            if len(below):
                f = A[below, k].astype(np.int32)[:, None]
                A[below] = (A[below].astype(np.int64) - f * A[k].astype(np.int64)[None, :]) % P
            A[k + 1:, k] = 0
            pivrows.append(int(rowmap[k]))
        if len(pivrows) < m:
            print("target %d: the support is dependent over F%d" % (target, P), flush=True)
            continue
        M = [[int(G[r, i]) for i in range(m)] for r in pivrows]
        bb = [int(b[r]) for r in pivrows]
        try:
            x = bareiss(M, bb)
        except Exception as e:
            print("target %d: the exact solve failed (%s)" % (target, e), flush=True)
            continue
        bad = 0
        for c in range(ncols):
            s = Fr(0)
            for i in range(m):
                if G[c, i] and x[i]:
                    s += int(G[c, i]) * x[i]
            if s != Fr(b[c]):
                bad += 1
        den = 1
        for v in x:
            den = den * v.denominator // gcd(den, v.denominator)
        pairing = Fr(rhs[target])
        for i, r in enumerate(selected):
            pairing -= x[i] * Fr(rhs.get(r, 0))
        print("target %d (b = %d): support %d, failures %d, denominator %d digits, "
              "pairing %s (%.0fs)"
              % (target, rhs[target], m, bad, len(str(den)), pairing,
                 time.time() - t0), flush=True)
        results[str(target)] = {"target": target, "support": selected,
                                "failures": bad, "denominator": str(den),
                                "pairing": str(pairing)}
        if bad == 0 and pairing != 0:
            ys = {target: Fr(1)}
            for i, r in enumerate(selected):
                if x[i]:
                    ys[r] = -x[i]
            d2 = 1
            for v in ys.values():
                d2 = d2 * v.denominator // gcd(d2, v.denominator)
            out = {"rows": {str(r): [list(rows_mono[r]), int(v * d2)]
                            for r, v in ys.items() if v},
                   "row_monomials": {str(r): list(rows_mono[r]) for r in ys},
                   "denominator": d2, "y_dot_b": str(pairing),
                   "y_dot_b_scaled": int(pairing * d2), "target_row": target,
                   "support": sorted(ys), "seconds": round(time.time() - t0, 1)}
            (HERE / ("certificate_pool_%d.json" % target)).write_text(
                json.dumps(out, indent=1))
            print("   *** CERTIFICATE: certificate_pool_%d.json" % target, flush=True)
    (HERE / "pool_screen_results.json").write_text(json.dumps(results, indent=1))
    print("done (%.0fs)" % (time.time() - t0), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
