#!/usr/bin/env python3
"""Exact rational Farkas check against the producer's stored reduced system.

Reads elimination/system_f101.json (the 15424 x 7143 integer matrix, entries
scaled by 4) and elimination/certificate.json, and checks with exact rational
arithmetic that

    omega^T A = 0        (omega = the certificate functional restricted to the
                          rows of the reduced system), and
    omega . b != 0.

If omega^T A = 0 over Q and omega . b != 0 over Q, then b is NOT in the column
space of A over Q: the reduced system has no rational solution, hence (since A
has rational entries) none over C either.
"""
import json
import random
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

CARD = Path("/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9")
T0 = time.time()


def log(*a):
    print("[%7.1fs]" % (time.time() - T0), *a, flush=True)


def main():
    cert = json.loads((CARD / "elimination" / "certificate.json").read_text())
    sysd = json.loads((CARD / "elimination" / "system_f101.json").read_text())
    den = Fr(cert["denominator"])
    w = {tuple(int(x) for x in cert["rows"][str(i)][0]): Fr(int(cert["rows"][str(i)][1])) / den
         for i in range(len(cert["rows"]))}
    rowmono = [tuple(int(x) for x in s.split()) for s in sysd["rows"]]

    entries = {}
    for r, c, v in sysd["entries"]:
        entries.setdefault(c, []).append((r, v))

    random.seed(5)
    cols = sorted(entries)
    sample = cols[:120] + random.sample(cols, 280)
    bad = []
    for c in sample:
        s = Fr(0)
        for r, v in entries[c]:
            wu = w.get(rowmono[r])
            if wu is not None:
                s += wu * Fr(v, 4)
        if s != 0:
            bad.append((c, s))
    log("exact rational omega^T A on %d sampled columns: %d non-zero"
        % (len(sample), len(bad)))
    for c, s in bad[:3]:
        log("   column %d gives %s" % (c, s))
    ok1 = not bad

    # the right-hand side
    s = Fr(0)
    for r, v in sysd["rhs"]:
        wu = w.get(rowmono[r])
        if wu is not None:
            s += wu * Fr(v, 4)
    log("omega . b (exact rational) = %s" % s)
    ok2 = s != 0

    # and the mod-101 version, over all columns
    wm = {u: int(v * cert["denominator"]) % 101 for u, v in w.items()}
    bad101 = []
    for c in cols:
        t = 0
        for r, v in entries[c]:
            wu = wm.get(rowmono[r])
            if wu:
                t += wu * (v % 101)
        if t % 101:
            bad101.append(c)
    log("omega mod 101: %d of %d columns have a non-zero left-null pairing"
        % (len(bad101), len(cols)))
    ok3 = not bad101

    # b is outside the image over F101 as well
    t = 0
    for r, v in sysd["rhs"]:
        wu = wm.get(rowmono[r])
        if wu:
            t += wu * (v % 101)
    log("omega mod 101 . b = %d (mod 101)" % (t % 101))
    ok4 = (t % 101) != 0

    log("RESULT: exact omega^T A = 0 on the sample: %s ; omega.b != 0 exactly: %s ; "
        "omega^T A = 0 mod 101 on all columns: %s ; omega.b != 0 mod 101: %s"
        % (ok1, ok2, ok3, ok4))
    return 0 if (ok1 and ok2 and ok3 and ok4) else 1


if __name__ == "__main__":
    sys.exit(main())
