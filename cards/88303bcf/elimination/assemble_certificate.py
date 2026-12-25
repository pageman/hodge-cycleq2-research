#!/usr/bin/env python3
"""Assemble a Farkas certificate from a right-hand-side relation.

rhs_relation_space.py computes the relation space among the 122 right-hand-side
rows modulo the span of the free rows that occur in the known relations.  A
vector lambda in that space satisfies

    sum_t lambda_t A_t  in  span(F),

so the coefficients beta of

    sum_t lambda_t A_t - sum_z beta_z A_z = 0

solve the square system on the pivot equations of the free span.  This script
takes such a lambda, solves for beta exactly (fraction-free Bareiss), checks
the relation against ALL 2516 columns, reports the pairing with the right-hand
side, and writes the certificate in the reduced form the pullback consumes.

    python3 assemble_certificate.py [tag] [index]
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

def bareiss_multi(A, B):
    """Solve A x = B over Q; A square integer, B integer columns."""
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

def free_span():
    F = set()
    rel = json.loads((HERE / "exact_relation_d884.json").read_text())
    sup = rel["support"]
    sol = [Fr(v) for v in rel["solution"]]
    F |= {sup[i] for i in range(len(sup)) if sol[i] and sup[i] not in rhs}
    for p in sorted(HERE.glob("sparse_null_f101_*.json")):
        j = json.loads(p.read_text())
        tgt = int(j.get("target_row", -1))
        F |= {int(r) for r in j.get("support", []) if int(r) != tgt and int(r) not in rhs}
    return sorted(F)

def main():
    tag = sys.argv[1] if len(sys.argv) > 1 else "rhs"
    which = int(sys.argv[2]) if len(sys.argv) > 2 else -1
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    global rhs
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, int(v)))
    rowsmono = [tuple(int(x) for x in s.split()) for s in d["rows"]]

    rels = json.loads((HERE / "rhs_relation_space.json").read_text())
    cand = [i for i, r in enumerate(rels) if Fr(r["pairing"]) != 0]
    print("%d relations, %d with a non-zero pairing" % (len(rels), len(cand)), flush=True)
    if not cand:
        return 1
    idx = cand[which] if which >= 0 else cand[-1]
    pick = rels[idx]
    lam = {int(k): Fr(v) for k, v in pick["coefficients"].items()}
    print("relation %d: %d right-hand-side rows, pairing %s"
          % (idx, len(lam), pick["pairing"]), flush=True)

    F = free_span()
    print("free rows: %d" % len(F), flush=True)

    # integer scaling of the right-hand side of the free-row system
    dl = 1
    for w in lam.values():
        dl = dl * w.denominator // gcd(dl, w.denominator)
    lami = {t: int(w * dl) for t, w in lam.items()}

    # the pivot structure of the free span over F_101
    E = np.zeros((len(F), ncols), dtype=np.int32)
    for i, r in enumerate(F):
        for c, v in byrow[r]:
            E[i, c] = int(v) % P
    W = E.copy()
    rowmap = np.arange(len(F))
    pivrows = []
    pivcols = []
    rank = 0
    for c in range(ncols):
        nz = np.nonzero(W[rank:, c])[0]
        if len(nz) == 0:
            continue
        rr = rank + int(nz[0])
        if rr != rank:
            W[[rank, rr]] = W[[rr, rank]]
            rowmap[[rank, rr]] = rowmap[[rr, rank]]
        inv = pow(int(W[rank, c]) % P, P - 2, P)
        W[rank] = (W[rank].astype(np.int64) * inv % P).astype(np.int32)
        below = np.nonzero(W[rank+1:, c])[0] + rank + 1
        if len(below):
            f = W[below, c].astype(np.int32)[:, None]
            W[below] = (W[below].astype(np.int64) - f * W[rank].astype(np.int64)[None, :]) % P
        W[rank+1:, c] = 0
        pivrows.append(int(rowmap[rank]))
        pivcols.append(c)
        rank += 1
        if rank == len(F):
            break
    print("rank of the free span over F%d: %d (%.0fs)" % (P, rank, time.time()-t0), flush=True)

    # sum_t lambda_t A_t, restricted to the pivot columns
    rhsvec = {}
    for t, w in lami.items():
        for c, v in byrow[t]:
            rhsvec[c] = rhsvec.get(c, 0) + v
    C = []
    D = []
    for i in range(rank):
        row = dict(byrow[F[pivrows[i]]])
        C.append([row.get(pc, 0) for pc in pivcols])
        D.append(rhsvec.get(pivcols[i], 0))
    try:
        xs = bareiss_multi(C, [[v] for v in D])
    except Exception as e:
        print("the exact solve for the free part failed: %s" % e, flush=True)
        return 1
    # the i-th solution entry belongs to the pivot row F[pivrows[i]]
    beta = {F[pivrows[i]]: -xs[0][i] for i in range(rank) if xs[0][i]}
    print("the free part has %d non-zero rows (%.0fs)"
          % (len(beta), time.time()-t0), flush=True)

    # verify against every column, exactly
    lam_full = {}
    for t, w in lam.items():
        lam_full[t] = w
    for z, w in beta.items():
        lam_full[z] = lam_full.get(z, Fr(0)) + w
    bad = 0
    for c in range(ncols):
        s = Fr(0)
        for r, w in lam_full.items():
            if w:
                for cc, vv in byrow[r]:
                    if cc == c:
                        s += vv * w
        if s != 0:
            bad += 1
    pair = sum(lam_full[r] * Fr(rhs.get(r, 0)) for r in lam_full)
    print("columns not annihilated: %d" % bad, flush=True)
    print("pairing with the right-hand side: %s" % pair, flush=True)
    if bad:
        print("FAIL: the relation does not hold over Q")
        return 1
    den = 1
    for w in lam_full.values():
        den = den * w.denominator // gcd(den, w.denominator)
    scaled = {r: int(w * den) for r, w in lam_full.items()}
    out = {
        "verdict": "PASS",
        "rows": {str(r): scaled[r] for r in sorted(scaled)},
        "row_monomials": {str(r): list(rowsmono[r]) for r in sorted(scaled)},
        "denominator": den,
        "y_dot_b": str(pair),
        "y_dot_b_scaled": int(pair * den),
        "support_size": len(scaled),
        "rhs_rows": sorted(lam),
        "free_rows": sorted(beta),
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / ("certificate_reduced%s.json" % tag)).write_text(json.dumps(out, indent=1))
    print("wrote certificate_reduced%s.json (%.0fs)" % (tag, time.time()-t0), flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())
