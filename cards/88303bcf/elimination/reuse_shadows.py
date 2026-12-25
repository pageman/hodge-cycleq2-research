#!/usr/bin/env python3
"""Can the ten verified monomial certificates be reused for the sum instance?

The ten degree-three character-zero monomials M_1..M_10 of card 3f8b747a each
carry a verified certificate: a functional psi_k on the RAW degree-22 monomials
that annihilates the chart columns of the monomial instance and does not
annihilate M_k^2 * 4 * sparseSource.  The sum instance of card 88303bcf is
S0 = M_1 + ... + M_10, and the chart column is LINEAR in the denominator:

    col_{S0}(j, m) = sum_k col_{M_k}(j, m).

So psi_k annihilates the sum instance's columns as soon as it annihilates the
columns of the other nine monomials as well, and the certificate of the sum
instance is then psi_k itself - with a support of a few hundred rows instead
of the thousands an elimination would produce.

This script tests, exactly, for every k:

  * psi_k(col_{S0}(j, m)) = 0 for all 2516 columns   (in the reduced space),
  * psi_k(S0^2 * 4 * sparseSource) != 0.

The weights are read off the shadow certificates.  A raw monomial whose X_0
exponent is at most 11 is already a normal form modulo F^2 (the leading term
of the divisor is X_0^12), so the pullback of a reduced weight at such a
monomial is that weight itself.

usage: reuse_shadows.py
"""
import json, sys, time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
SHADOWS = HERE.parent.parent / "3f8b747a" / "certificates"


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rows_mono = [tuple(int(x) for x in s.split()) for s in d["rows"]]
    index_of = {}
    for i, m in enumerate(rows_mono):
        index_of[m] = i
    print(f"system: {nrows} rows x {ncols} columns, {len(index_of)} distinct "
          f"row monomials  ({time.time()-t0:.0f}s)", flush=True)

    # the columns, as sparse lists of (row, value)
    cols = [[] for _ in range(ncols)]
    for r, c, v in d["entries"]:
        cols[c].append((r, int(v)))
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    print(f"columns built: {sum(len(c) for c in cols)} entries  "
          f"({time.time()-t0:.0f}s)", flush=True)

    out = {}
    for k in range(10):
        path = SHADOWS / ("shadow_J%d.json" % k)
        if not path.exists():
            print("missing", path)
            continue
        sh = json.loads(path.read_text())
        lam = {}
        raw = []
        for entry in sh["cert_rows"]:
            exp = tuple(entry["exp"])
            w = Fr(entry["w"])
            raw.append((exp, w))
            if exp[0] <= 11:
                lam[index_of[exp]] = w
        # the common denominator of the reduced weights
        den = 1
        for w in lam.values():
            den = den * w.denominator // _gcd(den, w.denominator)
        scaled = {r: int(w * den) for r, w in lam.items()}
        # psi_k . (the columns)
        bad = []
        for c in range(ncols):
            s = 0
            for r, v in cols[c]:
                w = scaled.get(r)
                if w:
                    s += w * v
            if s:
                bad.append((c, s))
        pairing = 0
        for r, w in scaled.items():
            if r in rhs:
                pairing += w * rhs[r]
        out[k] = {
            "S_exp": sh.get("S_exp"),
            "support_raw": len(raw),
            "support_reduced": len(lam),
            "denominator": den,
            "columns_violated": len(bad),
            "first_violations": [[c, s] for c, s in bad[:3]],
            "pairing_scaled": pairing,
        }
        print(f"  J{k}: S={sh.get('S_exp')} raw support {len(raw)}, reduced support "
              f"{len(lam)}, columns violated {len(bad)}, pairing (scaled) {pairing}"
              f"  [{time.time()-t0:.0f}s]", flush=True)
    (HERE / "reuse_shadows.json").write_text(json.dumps(out, indent=1))
    print(f"wrote reuse_shadows.json  ({time.time()-t0:.0f}s)", flush=True)
    return 0


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


if __name__ == "__main__":
    sys.exit(main())
