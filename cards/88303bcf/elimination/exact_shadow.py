#!/usr/bin/env python3
"""The exact rational certificate of card 88303bcf from a modular candidate.

search_shadow.py finds, over a prime, a relation

    A[t] = sum_i beta_i A[sel_i]

among the rows of the reduced chart system, with the right-hand-side pairing
non-zero.  A relation over a prime need not lift over Q: the rows selected
modulo p may be dependent modulo p although they are independent over Q, and
the coefficients may have denominators that p divides.

This script decides the question exactly.

  * the pivot equations of the modular elimination give a square system in the
    beta_i; it is solved over Q with a fraction-free elimination (no
    denominators until the last step),
  * the solution is checked against EVERY one of the 2516 chart columns,
    exactly, with fractions.Fraction,
  * the pairing with the right-hand side is computed exactly,
  * if the square system is singular over Q, the relation space over the whole
    support is computed exactly (an exact echelon with combination tracking)
    and the relation is taken from there.

The result is written in the form the pullback consumes
(elimination/certificate_reduced<tag>.json): an integral functional over the
reduced rows, with a common denominator.

    python3 exact_shadow.py [target_row]
"""
import json
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent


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


def sub(a, b, f):
    """a - f*b, as dicts of columns."""
    out = dict(a)
    for c, x in b.items():
        y = out.get(c, Fr(0)) - f * x
        if y:
            out[c] = y
        elif c in out:
            del out[c]
    return out


def exact_relation(target, sel, byrow, rhs, ncols):
    """The relation space over the support, exactly: (beta, dimension)."""
    basis = []
    for i, r in enumerate(sel):
        row = {c: Fr(v) for c, v in byrow[r]}
        combo = {i: Fr(1)}
        for (p, v, cv) in basis:
            f = row.get(p, Fr(0)) / v[p]
            if f:
                row = sub(row, v, f)
                combo = sub(combo, cv, f)
        if row:
            p = min(row)
            f = row[p]
            row = {c: x / f for c, x in row.items()}
            combo = {c: x / f for c, x in combo.items()}
            basis.append((p, row, combo))
    # reduce the target row modulo the basis
    row = {c: Fr(v) for c, v in byrow[target]}
    combo = {}
    for (p, v, cv) in basis:
        f = row.get(p, Fr(0)) / v[p]
        if f:
            row = sub(row, v, f)
            combo = sub(combo, cv, f)
    return combo, row, len(basis)


def main():
    t0 = time.time()
    target = int(sys.argv[1]) if len(sys.argv) > 1 else 884
    cand = json.loads((HERE / ("shadow_candidate_%d.json" % target)).read_text())
    sel = [int(r) for r in cand["selected"]]
    piv = [int(c) for c in cand["pivot_columns"]]
    print("target %d: %d selected rows, %d pivot columns, pairing %d (mod %d)"
          % (target, len(sel), len(piv), cand["y_dot_b"], cand["modulus"]),
          flush=True)

    d = json.loads((HERE / "system_f101.json").read_text())
    ncols = d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, int(v)))

    k = len(sel)
    beta = None
    if len(piv) == k:
        M = [[0] * k for _ in range(k)]
        rhsvec = [0] * k
        for j, c in enumerate(piv):
            rhsvec[j] = dict(byrow[target]).get(c, 0)
            for i, r in enumerate(sel):
                M[j][i] = dict(byrow[r]).get(c, 0)
        try:
            x = solve_exact(M, rhsvec)
            beta = {sel[i]: x[i] for i in range(k)}
            print("the square system solved over Q (%.0fs)" % (time.time() - t0),
                  flush=True)
        except Exception as exc:
            print("the square system is singular over Q: %s" % exc, flush=True)
            beta = None
    if beta is None:
        print("computing the relation space over the support, exactly ...",
              flush=True)
        combo, rest, dim = exact_relation(target, sel, byrow, rhs, ncols)
        if rest:
            print("the target row does NOT lie in the span of the support "
                  "(%d columns left over)" % len(rest))
            return 1
        beta = {sel[i]: -v for i, v in combo.items() if v}
        print("the support has dimension %d over Q; the relation uses %d rows"
              % (dim, len(beta)), flush=True)

    bad = 0
    first = []
    for c in range(ncols):
        s = Fr(0)
        for r, v in beta.items():
            for cc, vv in byrow[r]:
                if cc == c:
                    s += vv * v
        want = dict(byrow[target]).get(c, 0)
        if s != want:
            bad += 1
            if len(first) < 3:
                first.append((c, s - want))
    print("columns checked: %d, failures: %d  (%.0fs)"
          % (ncols, bad, time.time() - t0), flush=True)
    if bad:
        print("the rational solution does not annihilate the columns")
        for c, v in first:
            print("   column %d: residual %s" % (c, v))
        return 1

    val = Fr(rhs[target]) - sum(v * Fr(rhs.get(r, 0)) for r, v in beta.items())
    print("the pairing with the right-hand side: %s" % val, flush=True)
    if val == 0:
        print("the pairing vanishes: this is not a Farkas certificate")
        return 1

    den = 1
    for v in beta.values():
        den = den * v.denominator // gcd(den, v.denominator)
    scaled = {r: int(-v * den) for r, v in beta.items()}
    out = {
        "verdict": "PASS",
        "rows": {str(target): den},
        "free_rows": {str(r): scaled[r] for r in sorted(scaled)},
        "denominator": den,
        "y_dot_b": str(val),
        "y_dot_b_scaled": int(val * den),
        "target_row": target,
        "support_size": len(scaled) + 1,
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / ("certificate_reduced%d.json" % target)).write_text(json.dumps(out, indent=1))
    print("wrote certificate_reduced%d.json (%.0fs)"
          % (target, time.time() - t0), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
