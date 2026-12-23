#!/usr/bin/env python3
"""The pullback: turn a rational certificate of the reduced system into the
raw functional that the Lean proof consumes.

If lambda annihilates every REDUCED chart column and lambda . rhs != 0, then

    omega = rho^T lambda      (rho = reduction modulo F^2)

is a functional on the RAW degree-28 polynomials with

    <omega, column>   = lambda . rho(column)  = 0   (the chart condition),
    <omega, F^2 Q>    = lambda . rho(F^2 Q)   = 0   (the descent condition),
    <omega, rhs>      = lambda . rho(rhs)     != 0.

So the pullback annihilates the raw chart columns and every multiple of F^2
and does not annihilate the right-hand side: it is the certificate the Lean
packaging needs, and the descent condition comes for free.

This script computes omega exactly (rational arithmetic, no floating point)
and writes elimination/certificate.json in the format the generator reads.
"""
import json, sys, time
from fractions import Fraction as Fr
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "model"))
import cq2  # noqa: E402


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def main():
    target = int(sys.argv[1]) if len(sys.argv) > 1 else 4885
    rel = json.loads((HERE / f"exact_relation_{target}.json").read_text())
    assert rel["verdict"] == "PASS", rel["verdict"]
    support = json.loads((HERE / "selected_rows.json").read_text())["selected"]
    x = [Fr(v) for v in rel["solution"]]

    lam = {target: Fr(1)}
    for i, r in enumerate(support):
        if x[i]:
            lam[r] = -x[i]
    print(f"lambda: {len(lam)} non-zero rows", flush=True)

    d = json.loads((HERE / "system_f101.json").read_text())
    rows_mono = [tuple(int(v) for v in s.split()) for s in d["rows"]]
    lam_by_mono = {rows_mono[r]: w for r, w in lam.items()}

    model = cq2.Model({(0, 0, 6, 0, 0, 0): Fr(1)})
    red = model.red2

    # omega(u) = sum_v lambda_v * [X^v] rho(X^u)
    omega = {}
    t0 = time.time()
    checked = 0

    def compositions(total, k, prefix=()):
        if k == 1:
            yield prefix + (total,)
            return
        for i in range(total + 1):
            yield from compositions(total - i, k - 1, prefix + (i,))

    for u in compositions(28, 6):
        checked += 1
        if u[0] <= 11:
            w = lam_by_mono.get(u)
            if w:
                omega[u] = w
            continue
        red_u = red({u: Fr(1)})
        s = Fr(0)
        for v, c in red_u.items():
            w = lam_by_mono.get(v)
            if w:
                s += w * c
        if s:
            omega[u] = s
        if checked % 5000 == 0:
            print(f"  {checked} monomials, {time.time()-t0:.0f}s", flush=True)
    print(f"omega: {len(omega)} non-zero raw monomials ({time.time()-t0:.0f}s)",
          flush=True)

    den = 1
    for w in omega.values():
        den = den * w.denominator // gcd(den, w.denominator)
    scaled = {u: int(w * den) for u, w in omega.items()}
    print("common denominator:", den, flush=True)

    # the pairing with the right-hand side
    rhs = model.build(mod=2)[2]
    val = sum(w * c for u, c in rhs.items() for w in [omega.get(u)])
    print("omega(rhs) =", val, flush=True)
    if val == 0:
        print("the pullback annihilates the right-hand side")
        return 1

    out = {
        "rows": {str(i): [list(u), scaled[u]] for i, u in
                 enumerate(sorted(omega))},
        "row_monomials": {str(i): list(u) for i, u in enumerate(sorted(omega))},
        "denominator": den,
        "y_dot_b": str(val),
        "y_dot_b_scaled": int(val * den),
        "target_row": target,
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / "certificate.json").write_text(json.dumps(out, indent=1))
    print("wrote certificate.json", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
