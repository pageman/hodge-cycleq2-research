#!/usr/bin/env python3
"""The descent condition of a certificate for card cbdcdbc9.

A certificate for the chart equation is a functional psi on the raw degree-28
polynomials, read off a finite list of (exponent, weight) pairs.  Besides
annihilating every column of the chart system, psi must annihilate every
multiple of F^2, because the chart equation is

    chartDivergence(S, W) - F^2 Q = -S^2 sparseSource

and Q is free.  For a monomial v of degree 16 (the degree of Q here) that
condition reads

    sum_{f in mon(F^2)} c_f * w[v + f] = 0,

where c_f are the coefficients of F^2 and w the certificate weights (zero
outside the support).  This script checks it exactly, in rational arithmetic,
and reports the monomials where it fails.

The F^2 here is the integer scaling 4 F^2 (Fint = 2 F), which has the same
monomials and the same zeros.
"""
import json
import sys
from fractions import Fraction as Fr
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "model"))
import cq2  # noqa: E402


def main():
    cert = json.loads((HERE / "certificate.json").read_text())
    w = {}
    for r, (exp, val) in cert["rows"].items():
        w[tuple(exp)] = Fr(int(val)) / Fr(cert["denominator"])
    print(f"certificate: {len(w)} rows, denominator {cert['denominator']}", flush=True)

    Fint, _src = cq2.build_instance()
    F2 = cq2.pmul(Fint, Fint)
    print(f"F^2 has {len(F2)} monomials", flush=True)

    bad = []
    nz = 0
    for v in product(range(17), repeat=6):
        if sum(v) != 16:
            continue
        s = Fr(0)
        hit = False
        for f, c in F2.items():
            u = tuple(v[i] + f[i] for i in range(6))
            if u in w:
                s += Fr(c) * w[u]
                hit = True
        if s != 0:
            bad.append((v, s))
        elif hit:
            nz += 1
    print(f"coupling points that cancel: {nz}", flush=True)
    print(f"degree-16 monomials where the descent condition fails: {len(bad)}", flush=True)
    for v, s in bad[:20]:
        print(f"   v = {v}   sum = {s}")
    out = {
        "descent_violations": [[list(v), str(s)] for v, s in bad],
        "coupling_points": nz,
        "rows": len(w),
    }
    (HERE / "descent_check.json").write_text(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
