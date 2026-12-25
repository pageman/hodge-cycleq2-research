#!/usr/bin/env python3
"""Two rows proportional over Q are a two-row Farkas certificate.

If the rows A[r1] and A[r2] are proportional over Q with a factor c != 1,
then

    y = e_{r1} - c e_{r2}

annihilates every column (y^T A = 0), and its value on the right-hand side
is b[r1] - c b[r2], which is non-zero as soon as the two rows carry
different source values.

The earlier search for proportional rows worked modulo 101, where a factor
c with c = 1 (mod 101) hides a factor c != 1 over Q: the modular relation
e_{r1} - e_{r2} then cancels the right-hand side exactly, while the rational
relation does not.  This script groups the rows by their rational signature
(the row normalised by its leading coefficient) and reports every pair whose
factor is not 1.

    python3 prop_pairs.py
"""
import json
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rows = {}
    for r, c, v in d["entries"]:
        rows.setdefault(r, []).append((c, int(v)))
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    print("rows %d, columns %d, loaded in %.0fs" % (nrows, ncols, time.time() - t0),
          flush=True)

    groups = {}
    for r, ent in rows.items():
        ent.sort()
        lead = Fr(ent[0][1])
        sig = tuple((c, Fr(v) / lead) for c, v in ent)
        groups.setdefault(sig, []).append(r)
    print("groups: %d (rows %d)  %.0fs"
          % (len(groups), sum(len(v) for v in groups.values()), time.time() - t0),
          flush=True)

    multi = {k: v for k, v in groups.items() if len(v) > 1}
    print("groups with more than one row: %d" % len(multi), flush=True)

    found = []
    for sig, rs in multi.items():
        lead = sig[0][1]
        r0 = rs[0]
        b0 = Fr(rhs.get(r0, 0))
        for r in rs[1:]:
            # A[r] = c A[r0] with c = (leading coefficient of r) / (that of r0)
            c = Fr(rows[r][0][1]) / Fr(rows[r0][0][1])
            if c == 1:
                continue
            val = b0 - c * Fr(rhs.get(r, 0))
            if val != 0:
                found.append((r0, r, c, val))
    print("candidate pairs: %d" % len(found), flush=True)
    for r0, r, c, val in found[:20]:
        print("  rows %d and %d: factor %s, b-value %s" % (r0, r, c, val), flush=True)

    out = []
    for r0, r, c, val in found:
        # verify the relation exactly over Q on every column
        e0 = dict((col, v) for col, v in rows[r0])
        e1 = dict((col, v) for col, v in rows[r])
        bad = 0
        for col in set(e0) | set(e1):
            if Fr(e0.get(col, 0)) - c * Fr(e1.get(col, 0)) != 0:
                bad += 1
        assert bad == 0, (r0, r, c, bad)
        out.append({"row1": r0, "row2": r, "factor": "%s/%s" % (c.numerator, c.denominator),
                    "b_value": "%s/%s" % (val.numerator, val.denominator),
                    "b1": rhs.get(r0, 0), "b2": rhs.get(r, 0)})
    print("all candidate pairs verified exactly over Q", flush=True)
    (HERE / "prop_pairs.json").write_text(json.dumps(out, indent=1))
    print("wrote prop_pairs.json (%d pairs)" % len(out), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
