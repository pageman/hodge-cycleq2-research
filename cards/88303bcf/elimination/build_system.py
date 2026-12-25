#!/usr/bin/env python3
"""Build the reduced chart system of card 88303bcf (S = S0).

S0 is the sum of the ten degree-3 character-zero monomials of the card:

    X0^3, X0^2 X4, X0 X1 X3, X0 X3 X5, X0 X4^2,
    X1 X3 X4, X2^3, X2 X3^2, X3 X4 X5, X4^3

The card's statement gives the numerators W_j the degree 3+7 = 10 and the
quotient Q the degree 2*3+4 = 10.  The chart column of a monomial m of W_j is
then of degree 10 (normal F)^2 + 3 (S) + 9 (W-1) = 22, and the multiples of F^2
are of degree 12 + 10 = 22: the whole system is homogeneous of degree 22, which
is the degree of the certificate functional.

Scaling: Fint = 2F and src_int = 4 * sparseSource, so every term of the chart
equation scales by 4 uniformly.  The reduced coefficients carry the denominator 4
(the divisor Fint^2 is made monic) and are scaled to integers here.

The card's own figures (A of size 12745 x 2516, rank over F101 equal to the
column count, b outside the image with row 2516 as witness) were computed with
the defective elimination and are withdrawn; this script rebuilds the system from
the model so that every one of them can be measured again.
"""
import json
import random
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "model"))
import cq2  # noqa: E402

TEN = [
    (3, 0, 0, 0, 0, 0),   # X0^3
    (2, 0, 0, 0, 1, 0),   # X0^2 X4
    (1, 1, 0, 1, 0, 0),   # X0 X1 X3
    (1, 0, 0, 1, 0, 1),   # X0 X3 X5
    (1, 0, 0, 0, 2, 0),   # X0 X4^2
    (0, 1, 0, 1, 1, 0),   # X1 X3 X4
    (0, 0, 3, 0, 0, 0),   # X2^3
    (0, 0, 1, 2, 0, 0),   # X2 X3^2
    (0, 0, 0, 1, 1, 1),   # X3 X4 X5
    (0, 0, 0, 0, 3, 0),   # X4^3
]


def S0():
    return {m: Fr(1) for m in TEN}


def check_instance():
    """The instance itself: degree, character, and the model's fidelity."""
    S = S0()
    model = cq2.Model(S)
    print("== the instance ==")
    print("  S0 has %d monomials, degree %d" % (len(S), cq2.pdeg(S)))
    chars = sorted({cq2.char_of(m) for m in S})
    print("  characters of the ten monomials:", chars, "(expect [0])")
    assert chars == [0], "S0 must be homogeneous of character 0"
    assert cq2.pdeg(S) == 3

    # the column operator is LINEAR in S: col(S0) must be the sum of the
    # columns of the ten monomials.  This is the fact that makes the
    # non-monomial denominator a genuine new instance and not a copy of the
    # ten monomial ones.
    cols, by_char = model.unknowns()
    print("  unknowns (columns): %d  per slot %s"
          % (len(cols), [len(by_char[cq2.numerator_character(j)]) for j in range(5)]))
    assert len(cols) == 2516, len(cols)

    random.seed(23)
    ok_lin = True
    for _ in range(6):
        j = random.randrange(5)
        m = random.choice(by_char[cq2.numerator_character(j)])
        total = {}
        for a in TEN:
            mm = cq2.Model({a: Fr(1)})
            total = cq2.padd(total, mm.column(j, m))
        if total != model.column(j, m):
            ok_lin = False
    print("  column(S0) == sum of the ten monomial columns:", ok_lin)
    assert ok_lin

    # fidelity: the column equals the direct polynomial evaluation of the
    # Lean formula, and it has degree 22 and character 1
    for _ in range(12):
        j = random.randrange(5)
        m = random.choice(by_char[cq2.numerator_character(j)])
        W = [dict() for _ in range(5)]
        W[j][m] = 1
        assert model.chart_divergence(W) == model.column(j, m), (j, m)
    print("  column(j,m) == direct chartDivergence (12 random samples): True")

    degs, chars = set(), set()
    for j in range(5):
        for m in by_char[cq2.numerator_character(j)][:40]:
            col = model.column(j, m)
            degs |= {cq2.pdeg(col)}
            chars |= {cq2.char_of(u) for u in col}
    print("  degrees of the chart columns:", sorted(degs), "(expect [22])")
    print("  characters of the chart columns:", sorted(chars), "(expect [1])")
    assert degs == {22} and chars == {1}

    # the source term
    src = cq2.pmul(cq2.pmul(S, S), model.src)
    print("  S0^2 * src has %d monomials, degree %d"
          % (len(src), cq2.pdeg(src)))
    return model


def main():
    t0 = time.time()
    model = check_instance()
    cols, by_char = model.unknowns()
    red = model.red2

    rows = {}
    entries = []
    nonzero = 0
    for ci, (j, m) in enumerate(cols):
        col = red(model.column(j, m))
        for mon, val in col.items():
            if not val:
                continue
            r = rows.get(mon)
            if r is None:
                r = len(rows)
                rows[mon] = r
            v = val * 4
            if v.denominator != 1:
                raise SystemExit("coefficient %s is not a multiple of 1/4" % val)
            entries.append((r, ci, int(v.numerator)))
            nonzero += 1
        if ci % 250 == 0:
            print("  column %d/%d  rows %d  nonzeros %d  %.0fs"
                  % (ci, len(cols), len(rows), nonzero, time.time() - t0), flush=True)

    rhs = red(cq2.pmul(cq2.pmul(model.S, model.S), model.src))
    rhs_terms = sorted((mon, val) for mon, val in rhs.items() if val)
    for mon, val in rhs_terms:
        if mon not in rows:
            rows[mon] = len(rows)

    print("rows: %d   columns: %d   nonzero entries: %d" % (len(rows), len(cols), nonzero))
    print("rhs monomials: %d" % len(rhs_terms))
    for mon, val in rhs_terms:
        print("  %s  %s" % (mon, val))

    out = HERE / "system_f101.json"
    out.write_text(json.dumps({
        "nrows": len(rows), "ncols": len(cols), "nonzeros": nonzero,
        "denominator": 4, "modulus": 101, "degree": 22,
        "rows": [" ".join(str(x) for x in mon) for mon, _ in
                 sorted(rows.items(), key=lambda kv: kv[1])],
        "entries": [[r, c, v] for r, c, v in entries],
        "rhs": [[rows[mon], int((val * 4).numerator)] for mon, val in rhs_terms],
    }))
    print("wrote %s  (%.0fs)" % (out, time.time() - t0))


if __name__ == "__main__":
    main()
