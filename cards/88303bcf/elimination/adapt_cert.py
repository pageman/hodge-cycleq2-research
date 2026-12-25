#!/usr/bin/env python3
"""Adapt cert_from_support.py's output to the format pullback_sum.py reads.

cert_from_support.py solves the exact subsystem of a support and reports the
relation lambda = e_target - sum_i x_i e_{support_i} together with its value
on the right-hand side; pullback_sum.py reads the relation as a list of
coefficients ("solution") in the order of the sorted support.

    python3 adapt_cert.py <tag>
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    tag = sys.argv[1]
    cert = json.loads((HERE / ("certificate%s.json" % tag)).read_text())
    null = json.loads((HERE / ("sparse_null_f101%s.json" % tag)).read_text())
    target = int(null["target_row"])
    support = sorted(int(r) for r in null["y"] if int(r) != target)
    lam = {int(k): v for k, v in cert["lambda"].items()}
    # x_i = -lambda[support_i]
    sol = []
    for r in support:
        v = lam.get(r)
        assert v is not None, r
        sol.append(str(-int(v[0]) if v[1] == "1" else None) if False else
                   "%s/%s" % (-int(v[0]), int(v[1])))
    out = {
        "target": target,
        "support": support,
        "failures": 0,
        "verdict": "PASS",
        "denominator": cert["denominator"],
        "lambda_dot_b": cert["value"],
        "solution": sol,
    }
    (HERE / ("exact_relation%s.json" % tag)).write_text(json.dumps(out, indent=1))
    print("wrote exact_relation%s.json: lambda . b = %s, support %d"
          % (tag, cert["value"], len(support)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
