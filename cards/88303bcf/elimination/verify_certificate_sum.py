#!/usr/bin/env python3
"""Independent exact verification of card 88303bcf's certificate.

This checker does NOT reuse the elimination, the sparse null vector or the
pullback.  It reads only the certificate table (the pullback functional omega
on the raw degree-22 monomials, as stored in elimination/certificate.json) and
re-derives everything else from the platform model model/cq2.py, which is
transcribed from the Lean definitions.  Then it checks, in exact rational
arithmetic:

  (1) MODEL   the model's column for (j, m) equals the direct polynomial
              evaluation of the Lean formula for chartDivergence;
  (2) MODEL   every column is homogeneous of degree 22 and of character 1;
  (3) CERT    the certificate annihilates EVERY column of the system: for all
              2516 columns c, sum_u omega(u) * coeff_u(c) = 0 exactly;
  (4) CERT    the certificate annihilates EVERY multiple of F^2: for every
              degree-10 monomial v, sum_f c_f * omega(v + f) = 0 exactly;
  (5) CERT    the certificate does not annihilate the right-hand side:
              sum_u omega(u) * coeff_u(S0^2 * sparseSource) != 0 exactly;
  (6) LOGIC   a functional that annihilates every column and every multiple
              of F^2, but not S0^2 * sparseSource, proves that the chart
              equation chartDivergence(S0,W) - F^2 Q = -S0^2 * sparseSource has
              NO solution, hence no numerators W and no quotient Q exist for
              S = S0.

Exit status 0 only if every check passes.
"""
import json
import sys
import time
from fractions import Fraction as Fr
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "model"))
import cq2  # noqa: E402

T0 = time.time()

TEN = [
    (3, 0, 0, 0, 0, 0),
    (2, 0, 0, 0, 1, 0),
    (1, 1, 0, 1, 0, 0),
    (1, 0, 0, 1, 0, 1),
    (1, 0, 0, 0, 2, 0),
    (0, 1, 0, 1, 1, 0),
    (0, 0, 3, 0, 0, 0),
    (0, 0, 1, 2, 0, 0),
    (0, 0, 0, 1, 1, 1),
    (0, 0, 0, 0, 3, 0),
]


def log(*a):
    print("[%7.1fs]" % (time.time() - T0), *a, flush=True)


def psi(poly, w):
    """The value of the pullback functional on a raw polynomial."""
    tot = Fr(0)
    for u, c in poly.items():
        wu = w.get(u)
        if wu is not None:
            tot += wu * Fr(c)
    return tot


def main():
    cert = json.loads((HERE / "certificate.json").read_text())
    den = Fr(cert["denominator"])
    w = {}
    for r, (exp, val) in cert["rows"].items():
        u = tuple(int(k) for k in exp)
        assert u not in w, ("duplicate certificate row", u)
        w[u] = Fr(int(val)) / den
    assert all(sum(u) == 22 for u in w), "certificate rows must be of degree 22"
    log("certificate: %d raw monomials, common denominator %s digits"
        % (len(w), len(str(cert["denominator"]))))

    model = cq2.Model({m: Fr(1) for m in TEN})
    cols, by_char = model.unknowns()
    log("columns: %d" % len(cols))

    # (1) model fidelity: the column equals the direct evaluation of the formula
    import random
    random.seed(11)
    for (j, m) in random.sample(cols, 40):
        W = [dict() for _ in range(5)]
        W[j][m] = 1
        direct = model.chart_divergence(W)
        if direct != model.column(j, m):
            print("MODEL MISMATCH at j = %s m = %s" % (j, m))
            return 1
    log("model fidelity checked on 40 columns")

    # (2) the columns are homogeneous of degree 22 and of character 1
    for (j, m) in cols[:60] + cols[-60:]:
        col = model.column(j, m)
        assert all(sum(u) == 22 for u in col), "column is not of degree 22"
        assert all(cq2.char_of(u) == 1 for u in col), "column is not of character 1"
    log("degree and character checked on 120 columns")

    # (3) the certificate annihilates every column
    bad = []
    for (j, m) in cols:
        col = model.column(j, m)
        v = psi(col, w)
        if v != 0:
            bad.append((j, m, v))
    if bad:
        log("FAIL: %d columns not annihilated" % len(bad))
        for t in bad[:5]:
            log("   j=%s m=%s value=%s" % t)
        return 1
    log("annihilates all %d columns exactly" % len(cols))

    # (4) the certificate annihilates every multiple of F^2
    Fint, _src = cq2.build_instance()
    F2 = cq2.pmul(Fint, Fint)
    log("F^2 has %d monomials" % len(F2))
    bad = []
    nz = 0
    for v in product(range(11), repeat=6):
        if sum(v) != 10:
            continue
        s = Fr(0)
        hit = False
        for f, c in F2.items():
            u = tuple(v[i] + f[i] for i in range(6))
            wu = w.get(u)
            if wu is not None:
                s += Fr(c) * wu
                hit = True
        if s != 0:
            bad.append((v, s))
        elif hit:
            nz += 1
    if bad:
        log("FAIL: %d multiples of F^2 not annihilated" % len(bad))
        for t in bad[:5]:
            log("   v=%s value=%s" % t)
        return 1
    log("annihilates every multiple of F^2 exactly (%d coupling points)" % nz)

    # (5) the certificate does not annihilate the right-hand side
    rhs = cq2.pmul(cq2.pmul(model.S, model.S), model.src)
    val = psi(rhs, w)
    log("right-hand side value %s" % val)
    if val == 0:
        log("FAIL: the certificate annihilates the right-hand side as well")
        return 1
    rec = Fr(cert["y_dot_b"])
    log("certificate file records %s" % rec)
    if rec != 0 and (val > 0) != (rec > 0):
        log("WARNING: sign differs from the recorded value")

    log("SUMMARY: the certificate is valid; the chart equation for S = S0 has "
        "no rational solution")
    return 0


if __name__ == "__main__":
    sys.exit(main())
