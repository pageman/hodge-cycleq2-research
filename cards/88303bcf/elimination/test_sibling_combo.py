#!/usr/bin/env python3
"""Can the ten certificates of card 3f8b747a be recombined into a certificate
for the sum instance of card 88303bcf?

The chart column is LINEAR in S: col_{S0}(j,m) = sum_k col_{a_k}(j,m).  So a
functional psi annihilates col_{S0} iff psi(col_{S0}) = 0, and every linear
combination of the sibling's ten certificates still annihilates the multiples
of F^2 (each of them does).

This script computes, in exact rational arithmetic:
  (1) the cross-check of the sibling's data: psi_k annihilates col_{a_k};
  (2) the matrix M' with M'[(j,m), k] = psi_k(col_{S0}(j,m)), and its rank;
      a nonzero vector c in the kernel of M'^T gives a certificate
      psi = sum_k c_k psi_k for the sum instance;
  (3) the value of that psi on the sum's inhomogeneous term.
"""
import json
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "model"))
import cq2  # noqa: E402

CARD = Path("/workspace/_hxn_work/research/cards/3f8b747a/certificates")

# the sibling's own J -> denominator exponents, read from their data
JMAP = []
for j in range(10):
    d = json.loads((CARD / ("cq2_exact_J%d.json" % j)).read_text())
    JMAP.append(tuple(d["denominator_exponents"]))
TEN = sorted(JMAP)
assert len(set(TEN)) == 10, TEN


def psi_of(j):
    d = json.loads((CARD / ("shadow_J%d.json" % j)).read_text())
    return {tuple(r["exp"]): Fr(r["w"]) for r in d["cert_rows"]}


def psi_val(psi, poly):
    tot = Fr(0)
    for u, c in poly.items():
        w = psi.get(u)
        if w is not None:
            tot += w * c
    return tot


def rank_null(M, ncols):
    """Rank and a null vector of an ncols-column matrix (exact)."""
    rows = [list(r) for r in M]
    n = len(rows)
    piv = []
    r = 0
    for c in range(ncols):
        sel = None
        for i in range(r, n):
            if rows[i][c] != 0:
                sel = i
                break
        if sel is None:
            continue
        rows[r], rows[sel] = rows[sel], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(n):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
        if r == n:
            break
    free = [c for c in range(ncols) if c not in piv]
    if not free:
        return len(piv), None
    c0 = free[0]
    vec = [Fr(0)] * ncols
    vec[c0] = Fr(1)
    for i, pc in enumerate(piv):
        vec[pc] = -rows[i][c0]
    return len(piv), vec


def main():
    t0 = time.time()
    S0 = {m: Fr(1) for m in TEN}
    model = cq2.Model(S0)
    cols, by_char = model.unknowns()
    print("columns:", len(cols), " ten monomials:", [list(m) for m in TEN])

    psis = [psi_of(j) for j in range(10)]

    # (1) cross-check the sibling's data against this model
    ok = True
    for k, a in enumerate(TEN):
        mk = cq2.Model({a: Fr(1)})
        bad = 0
        for (j, m) in cols:
            if psi_val(psis[k], mk.column(j, m)) != 0:
                bad += 1
        rhs_k = cq2.pmul(cq2.pmul({a: Fr(1)}, {a: Fr(1)}), mk.src)
        val = psi_val(psis[k], rhs_k)
        print("  psi for %s: %d columns not annihilated, source value %s"
              % (list(a), bad, "0" if val == 0 else "nonzero"))
        ok = ok and bad == 0 and val != 0
    print("  cross-check of the sibling's data: %s  (%.0fs)" % ("PASS" if ok else "FAIL", time.time() - t0))

    # (2) the matrix of the sum instance
    M = []
    for (j, m) in cols:
        col = model.column(j, m)
        M.append([psi_val(psis[k], col) for k in range(10)])
    r, vec = rank_null(M, 10)
    print("  M' (psi_k on the sum columns): rank %d over Q, null vector: %s"
          % (r, "none" if vec is None else [str(v) for v in vec]))
    if vec is not None:
        psi = {}
        for k in range(10):
            if vec[k]:
                for u, w in psis[k].items():
                    psi[u] = psi.get(u, Fr(0)) + vec[k] * w
        rhs0 = cq2.pmul(cq2.pmul(S0, S0), model.src)
        val = psi_val(psi, rhs0)
        print("  the combined certificate: %d rows, value on S0^2 * src: %s"
              % (len([1 for x in psi.values() if x]), val))
        if val != 0:
            print("  ==> A CERTIFICATE FOR THE SUM INSTANCE EXISTS")
    print("done (%.0fs)" % (time.time() - t0))


if __name__ == "__main__":
    main()
