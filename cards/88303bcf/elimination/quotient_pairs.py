#!/usr/bin/env python3
"""Two right-hand-side rows in the same direction modulo a free-row span.

Let S be a set of rows and V = span(S).  If two right-hand-side rows t and u
have the same image in the quotient W / V, say

    row_t - c * row_u  in  V,

then

    row_t - c * row_u = sum_j beta_j row_{z_j},   z_j in S,

is a relation of the reduced chart system, and its value on the right-hand
side is b_t - c * b_u.  That value is NON-ZERO unless c happens to be the
ratio b_t / b_u, and a non-zero value makes the relation a Farkas
certificate.  So the search is: for each collected relation, reduce the
right-hand-side rows modulo its span and look for two of them in the same
direction with a ratio that is not the right-hand-side ratio.

The reduction is done modulo a large prime (the ratio is read off there); the
candidates are then decided over Q, exactly, by a fraction-free solve and a
check against every one of the 2516 chart columns.
"""
import json, sys, time
from fractions import Fraction as Fr
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
P = 1000000007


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


def rref(N, p):
    A = (N % p).astype(np.int64).copy()
    r = 0
    piv = []
    for c in range(A.shape[1]):
        if r >= A.shape[0]:
            break
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        k = r + int(nz[0])
        if k != r:
            A[[r, k]] = A[[k, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        below = np.nonzero(A[r + 1:, c])[0] + r + 1
        if len(below):
            f = A[below, c].astype(np.int64)[:, None]
            A[below] = (A[below] - f * A[r].astype(np.int64)[None, :]) % p
        A[r + 1:, c] = 0
        piv.append(c)
        r += 1
    return A[:r], piv


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rows_mono = [tuple(int(x) for x in s.split()) for s in d["rows"]]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, v))

    cands = {}
    sup = json.loads((HERE / "supports.json").read_text())
    for k, v in sup.items():
        cands["supports_" + k] = sorted(int(r) for r in v)
    rel = json.loads((HERE / "exact_relation.json").read_text())
    cands["rel25"] = sorted(int(r) for r in rel["support"])
    rel4 = json.loads((HERE / "exact_relation_d884.json").read_text())
    cands["rel403"] = sorted(int(r) for r in rel4["support"])
    allr = sorted({r for v in cands.values() for r in v})
    cands["union"] = allr
    for name, S in list(cands.items()):
        free = [r for r in S if r not in rhs]
        if len(free) >= 2:
            cands[name + "_free"] = free
    print("candidates:", {k: len(v) for k, v in cands.items()}, flush=True)

    hits = []
    for name, S in cands.items():
        S = sorted(set(int(r) for r in S))
        if len(S) < 2:
            continue
        N = np.zeros((len(S), ncols), dtype=np.int64)
        pos = {r: i for i, r in enumerate(S)}
        for r, c, v in d["entries"]:
            if r in pos:
                N[pos[r], c] = int(v)
        E, piv = rref(N, P)
        if len(piv) < 2:
            continue
        imgs = {}
        for t in sorted(rhs):
            v = np.zeros(ncols, dtype=np.int64)
            for c, val in byrow.get(t, []):
                v[c] = int(val)
            w = v.copy()
            for i, c in enumerate(piv):
                if w[c]:
                    w = (w - int(w[c]) * E[i]) % P
            imgs[t] = w
        nz = {t: np.nonzero(w)[0] for t, w in imgs.items()}
        found = []
        tl = sorted(rhs)
        for a in range(len(tl)):
            for b in range(a + 1, len(tl)):
                t, u = tl[a], tl[b]
                wa, wb = imgs[t], imgs[u]
                if len(nz[t]) == 0 or len(nz[u]) == 0:
                    continue
                common = np.intersect1d(nz[t], nz[u])
                if len(common) == 0:
                    continue
                k = int(common[0])
                if wb[k] == 0:
                    continue
                c = int(wa[k]) * pow(int(wb[k]), P - 2, P) % P
                if not np.array_equal((wa - c * wb) % P, np.zeros_like(wa)):
                    continue
                bt, bu = rhs[t] % P, rhs[u] % P
                if bu == 0:
                    continue
                cr = bt * pow(bu, P - 2, P) % P
                if c == cr:
                    continue
                found.append((t, u, c, cr))
        print("%s: %d rows, rank %d, proportional pairs %s (%.0fs)"
              % (name, len(S), len(piv), found, time.time() - t0), flush=True)
        for (t, u, c, cr) in found:
            hits.append((name, S, t, u, c))
    print("candidates to decide over Q: %d" % len(hits), flush=True)

    for (name, S, t, u, c) in hits:
        m = len(S)
        G = np.zeros((ncols, m), dtype=np.int64)
        for i, r in enumerate(S):
            for cc, val in byrow.get(r, []):
                G[cc, i] = int(val)
        v = np.zeros(ncols, dtype=np.int64)
        for cc, val in byrow.get(t, []):
            v[cc] = int(val)
        bu = np.zeros(ncols, dtype=np.int64)
        for cc, val in byrow.get(u, []):
            bu[cc] = int(val)
        A = (G % P).astype(np.int64).copy()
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
            A[k] = (A[k] * inv) % P
            below = np.nonzero(A[k + 1:, k])[0] + k + 1
            if len(below):
                f = A[below, k].astype(np.int64)[:, None]
                A[below] = (A[below] - f * A[k].astype(np.int64)[None, :]) % P
            A[k + 1:, k] = 0
            pivrows.append(int(rowmap[k]))
        if len(pivrows) < m:
            print("   %s: the support is dependent over F_p" % name, flush=True)
            continue
        M = [[int(G[r, i]) for i in range(m)] for r in pivrows]
        bb = [int(v[r]) - c * int(bu[r]) for r in pivrows]
        try:
            x = bareiss(M, bb)
        except Exception as e:
            print("   %s: the exact solve failed (%s)" % (name, e), flush=True)
            continue
        bad = 0
        for cc in range(ncols):
            s = Fr(0)
            for i in range(m):
                if G[cc, i] and x[i]:
                    s += int(G[cc, i]) * x[i]
            if s != Fr(v[cc]) - Fr(c) * Fr(bu[cc]):
                bad += 1
        den = 1
        for val in x:
            den = den * val.denominator // gcd(den, val.denominator)
        pairing = Fr(rhs[t]) - Fr(c) * Fr(rhs[u])
        print("   %s: rows %d and %d, ratio %s (right-hand-side ratio %s), "
              "exact failures %d, denominator %d digits, pairing %s"
              % (name, t, u, c, cr, bad, len(str(den)), pairing), flush=True)
        if bad == 0 and pairing != 0:
            ys = {t: Fr(1), u: Fr(-c)}
            for i, r in enumerate(S):
                if x[i]:
                    ys[r] = -x[i]
            d2 = 1
            for val in ys.values():
                d2 = d2 * val.denominator // gcd(d2, val.denominator)
            out = {"rows": {str(r): [list(rows_mono[r]), int(val * d2)]
                            for r, val in ys.items() if val},
                   "row_monomials": {str(r): list(rows_mono[r]) for r in ys},
                   "denominator": d2, "y_dot_b": str(pairing),
                   "y_dot_b_scaled": int(pairing * d2), "target_row": t,
                   "support": sorted(ys), "source": name,
                   "seconds": round(time.time() - t0, 1)}
            (HERE / ("certificate_quot_" + name + "_" + str(t) + ".json")).write_text(
                json.dumps(out, indent=1))
            print("   *** CERTIFICATE written: certificate_quot_" + name + "_"
                  + str(t) + ".json", flush=True)
    print("done (%.0fs)" % (time.time() - t0), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
