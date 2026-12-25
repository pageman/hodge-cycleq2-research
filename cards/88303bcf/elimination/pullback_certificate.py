#!/usr/bin/env python3
"""The pullback of the certificate of card 88303bcf.

If lambda annihilates every REDUCED chart column and lambda . rhs != 0, then

    omega = rho^T lambda      (rho = reduction modulo F^2)

is a functional on the RAW degree-22 polynomials with

    <omega, column>   = lambda . rho(column)  = 0   (the chart condition),
    <omega, F^2 Q>    = lambda . rho(F^2 Q)   = 0   (the descent condition),
    <omega, rhs>      = lambda . rho(rhs)     != 0.

So the pullback annihilates the raw chart columns and every multiple of F^2
and does not annihilate the right-hand side: it is the certificate the Lean
packaging needs, and the descent condition comes for free.

This is pullback_sum.py for the certificate of assemble_certificate.py: it
reads the reduced functional from certificate_reduced<tag>.json (the weights
are integers over the common denominator) and writes elimination/certificate.json
for the Lean generator.

    python3 pullback_certificate.py [tag]
"""
import json, sys, time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "model"))
import cq2  # noqa: E402

TEN = [
    (3, 0, 0, 0, 0, 0), (2, 0, 0, 0, 1, 0), (1, 1, 0, 1, 0, 0),
    (1, 0, 0, 1, 0, 1), (1, 0, 0, 0, 2, 0), (0, 1, 0, 1, 1, 0),
    (0, 0, 3, 0, 0, 0), (0, 0, 1, 2, 0, 0), (0, 0, 0, 1, 1, 1),
    (0, 0, 0, 0, 3, 0),
]
DEG = 22

def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)

def main():
    tag = sys.argv[1] if len(sys.argv) > 1 else "rhs"
    t0 = time.time()
    cert = json.loads((HERE / ("certificate_reduced%s.json" % tag)).read_text())
    assert cert["verdict"] == "PASS", cert["verdict"]
    den0 = int(cert["denominator"])
    scaled = dict(cert["rows"])
    if cert.get("free_rows"):
        scaled.update(cert["free_rows"])
    # the certificate is indexed by the ROW of the reduced system, but the
    # pullback is indexed by the EXPONENT VECTOR of the monomial; the two are
    # translated through the reduced monomial list of the system
    sysd = json.loads((HERE / "system_f101.json").read_text())
    rowsmono = [tuple(int(x) for x in s.split()) for s in sysd["rows"]]
    lam = {}
    for r, w in scaled.items():
        mono = rowsmono[int(r)]
        lam[mono] = lam.get(mono, Fr(0)) + Fr(int(w), den0)
    print("lambda: %d non-zero reduced rows, lambda . b = %s"
          % (len(lam), cert["y_dot_b"]), flush=True)

    model = cq2.Model({m: Fr(1) for m in TEN})
    red = model.red2

    omega = {}
    checked = 0

    def compositions(total, k, prefix=()):
        if k == 1:
            yield prefix + (total,)
            return
        for i in range(total + 1):
            yield from compositions(total - i, k - 1, prefix + (i,))

    for u in compositions(DEG, 6):
        checked += 1
        if u[0] <= 11:
            w = lam.get(u)
            if w:
                omega[u] = w
            continue
        red_u = red({u: Fr(1)})
        s = Fr(0)
        for v, c in red_u.items():
            w = lam.get(v)
            if w:
                s += w * c
        if s:
            omega[u] = s
        if checked % 10000 == 0:
            print("  %d monomials, %.0fs" % (checked, time.time() - t0), flush=True)
    print("omega: %d non-zero raw monomials (%.0fs)" % (len(omega), time.time() - t0), flush=True)

    den = 1
    for w in omega.values():
        den = den * w.denominator // gcd(den, w.denominator)
    scaled = {u: int(w * den) for u, w in omega.items()}
    print("common denominator:", den, flush=True)

    rhs = model.build(mod=2)[2]
    val = Fr(0)
    for u, c in rhs.items():
        w = omega.get(u)
        if w:
            val += w * c
    print("omega(rhs) =", val, flush=True)
    if val == 0:
        print("the pullback annihilates the right-hand side")
        return 1

    out = {
        "rows": {str(i): [list(u), scaled[u]] for i, u in enumerate(sorted(omega))},
        "row_monomials": {str(i): list(u) for i, u in enumerate(sorted(omega))},
        "denominator": den,
        "y_dot_b": str(val),
        "y_dot_b_scaled": int(val * den),
        "target_row": cert["rhs_rows"][0] if cert.get("rhs_rows") else 0,
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / "certificate.json").write_text(json.dumps(out, indent=1))
    print("wrote certificate.json (%.0fs)" % (time.time() - t0), flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())
