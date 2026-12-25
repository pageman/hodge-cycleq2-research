#!/usr/bin/env python3
"""Rank of the ten monomial-certificate violation vectors.

v_k = lambda_k^T A  (a vector over the 2516 chart columns), where lambda_k is
the reduced-space weight of the verified certificate of the monomial instance
M_k.  A combination sum_k c_k lambda_k is a certificate for the sum instance
exactly when sum_k c_k v_k = 0 and sum_k c_k (lambda_k . b) != 0.
"""
import json, sys, time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
SHADOWS = HERE.parent.parent / "3f8b747a" / "certificates"


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rows_mono = [tuple(int(x) for x in s.split()) for s in d["rows"]]
    index_of = {m: i for i, m in enumerate(rows_mono)}
    cols = [[] for _ in range(ncols)]
    for r, c, v in d["entries"]:
        cols[c].append((r, int(v)))
    rhs = {int(r): int(v) for r, v in d["rhs"]}

    V = []      # rows: v_k, scaled to integers
    pair = []   # lambda_k . b, scaled to integers
    dens = []
    for k in range(10):
        sh = json.loads((SHADOWS / ("shadow_J%d.json" % k)).read_text())
        lam = {}
        for entry in sh["cert_rows"]:
            exp = tuple(entry["exp"])
            if exp[0] <= 11:
                lam[index_of[exp]] = Fr(entry["w"])
        den = 1
        for w in lam.values():
            den = den * w.denominator // gcd(den, w.denominator)
        scaled = {r: int(w * den) for r, w in lam.items()}
        v = []
        for c in range(ncols):
            s = 0
            for r, val in cols[c]:
                w = scaled.get(r)
                if w:
                    s += w * val
            v.append(s)
        dens.append(den)
        p = 0
        for r, w in scaled.items():
            if r in rhs:
                p += w * rhs[r]
        V.append(v)
        pair.append(p)
        print(f"  J{k}: v_k nonzero in {sum(1 for x in v if x)} columns, "
              f"pairing {p}", flush=True)

    # the common denominator of all ten
    D = 1
    for den in dens:
        D = D * den // gcd(D, den)
    V = [[x * (D // den) for x in v] for v, den in zip(V, dens)]
    pair = [p * (D // den) for p, den in zip(pair, dens)]

    # rank of the 10 x ncols matrix V over Q
    M = [row[:] for row in V]
    m, n = len(M), len(M[0])
    piv_rows = []
    r = 0
    for c in range(n):
        nz = [i for i in range(r, m) if M[i][c]]
        if not nz:
            continue
        p = nz[0]
        M[r], M[p] = M[p], M[r]
        piv = M[r][c]
        M[r] = [x * Fr(1, 1) / Fr(piv) for x in M[r]]
        for i in range(r + 1, m):
            f = M[i][c]
            if f:
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv_rows.append(c)
        r += 1
        if r == m:
            break
    print(f"rank of the ten violation vectors: {r} of 10  "
          f"(common denominator {D})  [{time.time()-t0:.0f}s]", flush=True)

    if r < 10:
        # a dependence: the last row of the echelon form is zero
        print("the ten vectors are linearly dependent: a combination cancels the "
              "columns", flush=True)
        # recover the dependence from the elimination history
        # (re-run the elimination keeping the row combinations)
        M = [row[:] for row in V]
        comb = [[Fr(1) if i == j else Fr(0) for j in range(10)] for i in range(10)]
        r = 0
        for c in range(n):
            nz = [i for i in range(r, 10) if M[i][c]]
            if not nz:
                continue
            p = nz[0]
            M[r], M[p] = M[p], M[r]
            comb[r], comb[p] = comb[p], comb[r]
            piv = M[r][c]
            M[r] = [x / piv for x in M[r]]
            comb[r] = [x / piv for x in comb[r]]
            for i in range(r + 1, 10):
                f = M[i][c]
                if f:
                    M[i] = [a - f * b for a, b in zip(M[i], M[r])]
                    comb[i] = [a - f * b for a, b in zip(comb[i], comb[r])]
            r += 1
            if r == 10:
                break
        # the dependence is the combination that produces the zero row:
        # any row of the echelon form that is zero gives a relation
        for i in range(10):
            if all(M[i][c] == 0 for c in range(n)):
                rel = comb[i]
                val = sum(rel[k] * pair[k] for k in range(10))
                print(f"  dependence {['%s' % x for x in rel]}", flush=True)
                print(f"  pairing of the dependence: {val}", flush=True)
    (HERE / "violation_rank.json").write_text(json.dumps({
        "rank": r, "common_denominator": str(D),
        "pairings": [str(p) for p in pair],
    }, indent=1))
    print(f"done ({time.time()-t0:.0f}s)", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
