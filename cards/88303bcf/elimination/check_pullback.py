#!/usr/bin/env python3
"""Cross-check the pullback of a relation: the value of omega on the RAW
source term against the value lambda . b of the reduced right-hand side.

omega = rho^T lambda, so omega(raw source) = lambda . rho(raw source)
= lambda . b, for every relation lambda.  The two values are computed by
different routes here (the first by reducing each raw monomial of the source,
the second from the reduced right-hand side), so their agreement is a check of
the whole pipeline: the elimination, the exact solve, the pullback and the
model.

    python3 check_pullback.py <tag>
"""
import json
import sys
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


def main():
    tag = sys.argv[1] if len(sys.argv) > 1 else ""
    rel = json.loads((HERE / ("exact_relation%s.json" % tag)).read_text())
    null = json.loads((HERE / ("sparse_null_f101%s.json" % tag)).read_text())
    target = int(null["target_row"])
    support = sorted(int(r) for r in null["y"] if int(r) != target)
    x = [Fr(v) for v in rel["solution"]]
    lam = {target: Fr(1)}
    for i, r in enumerate(support):
        if x[i]:
            lam[r] = -x[i]

    d = json.loads((HERE / "system_f101.json").read_text())
    rows_mono = [tuple(int(v) for v in s.split()) for s in d["rows"]]
    lam_by_mono = {rows_mono[r]: w for r, w in lam.items()}
    model = cq2.Model({m: Fr(1) for m in TEN})
    red = model.red2

    # route 1: the value on the RAW source term
    raw = cq2.pmul(cq2.pmul(model.S, model.S), model.src)
    val_raw = Fr(0)
    for u, c in raw.items():
        if u[0] <= 11:
            w = lam_by_mono.get(u)
            if w:
                val_raw += w * Fr(c)
        else:
            ru = red({u: Fr(1)})
            s = Fr(0)
            for v, cc in ru.items():
                w = lam_by_mono.get(v)
                if w:
                    s += w * cc
            val_raw += s * Fr(c)
    # route 2: the value on the REDUCED right-hand side
    rhs = model.build(mod=2)[2]
    val_red = Fr(0)
    for u, c in rhs.items():
        w = lam_by_mono.get(u)
        if w:
            val_red += w * Fr(c)
    # route 3: the value recorded by the exact solve
    val_rec = Fr(rel["lambda_dot_b"])
    print("omega(raw source)  = %s" % val_raw)
    print("lambda . b         = %s" % val_red)
    print("recorded value     = %s" % val_rec)
    ok = (val_raw == val_red == val_rec)
    print("AGREE" if ok else "DISAGREE")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
