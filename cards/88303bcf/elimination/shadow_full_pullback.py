#!/usr/bin/env python3
"""The ten shadow certificates, pulled back COMPLETELY, against the sum instance.

reuse_shadows.py tested the shadows with a TRUNCATED pullback: it kept only the
raw monomials whose X_0 exponent is at most 11 (those are already normal forms
modulo F^2) and dropped the rest.  The full pullback is

    lambda_full = rho^T omega_k,   rho = reduction modulo F^2,

and it also receives the contribution of every raw monomial of the shadow whose
X_0 exponent is at least 12.  This script computes that full pullback exactly
and asks the two questions that matter:

  1. does lambda_full annihilate all 2516 columns of the SUM instance?
  2. does lambda_full have a non-zero pairing with the right-hand side?

(omega_k . raw_rhs = lambda_full . reduced_rhs, because omega_k = rho^T lambda_full
and rho(raw_rhs) = reduced_rhs.)

If both hold for some k, omega_k is a certificate for card 88303bcf with a
support of a few hundred raw monomials.

    python3 shadow_full_pullback.py
"""
import json, sys, time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
SHADOWS = HERE.parent.parent / "3f8b747a" / "certificates"
sys.path.insert(0, str(HERE.parent / "model"))
import cq2  # noqa: E402

TEN = [
    (3, 0, 0, 0, 0, 0), (2, 0, 0, 0, 1, 0), (1, 1, 0, 1, 0, 0),
    (1, 0, 0, 1, 0, 1), (1, 0, 0, 0, 2, 0), (0, 1, 0, 1, 1, 0),
    (0, 0, 3, 0, 0, 0), (0, 0, 1, 2, 0, 0), (0, 0, 0, 1, 1, 1),
    (0, 0, 0, 0, 3, 0),
]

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
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    cols = [[] for _ in range(ncols)]
    for r, c, v in d["entries"]:
        cols[c].append((r, int(v)))
    print("system %d x %d loaded (%.0fs)" % (nrows, ncols, time.time()-t0), flush=True)

    model = cq2.Model({m: Fr(1) for m in TEN})
    red = model.red2
    print("model built (%.0fs)" % (time.time()-t0), flush=True)

    out = {}
    scaled_all = []
    for k in range(10):
        sh = json.loads((SHADOWS / ("shadow_J%d.json" % k)).read_text())
        omega = {tuple(e["exp"]): Fr(e["w"]) for e in sh["cert_rows"]}
        lam = {}
        for u, w in omega.items():
            for v, c in red({u: Fr(1)}).items():
                lam[v] = lam.get(v, Fr(0)) + w * c
        den = 1
        for w in lam.values():
            den = den * w.denominator // gcd(den, w.denominator)
        scaled = {index_of[v]: int(w * den) for v, w in lam.items() if v in index_of}
        missing = [v for v in lam if v not in index_of]
        viol = []
        for c in range(ncols):
            s = 0
            for r, v in cols[c]:
                w = scaled.get(r)
                if w:
                    s += w * v
            viol.append(s)
        bad = sum(1 for s in viol if s)
        pair = sum(scaled.get(r, 0) * v for r, v in rhs.items())
        scaled_all.append(scaled)
        out[k] = {
            "S_exp": sh.get("S_exp"),
            "support_raw": len(omega),
            "support_reduced_full": len(lam),
            "support_reduced_indexed": len(scaled),
            "rows_not_in_system": len(missing),
            "denominator": den,
            "columns_violated": bad,
            "first_violations": [[c, viol[c]] for c in range(ncols) if viol[c]][:3],
            "pairing_scaled": pair,
            "violation_vector": viol,
        }
        print("J%d: raw %d, full pullback %d (indexed %d, missing %d), den %d"
              % (k, len(omega), len(lam), len(scaled), len(missing), den), flush=True)
        print("      columns violated %d, pairing_scaled %d (%.0fs)"
              % (bad, pair, time.time()-t0), flush=True)
    (HERE / "shadow_full_pullback.json").write_text(json.dumps(out, indent=1))
    print("wrote shadow_full_pullback.json (%.0fs)" % (time.time()-t0), flush=True)

if __name__ == "__main__":
    main()
