#!/usr/bin/env python3
"""FULL exact rational check that omega^T A = 0 over Q on ALL 7143 columns
of the producer's stored reduced system, and that omega . b != 0."""
import json, sys, time
from fractions import Fraction as Fr
from pathlib import Path

CARD = Path("/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9")
t0 = time.time()
cert = json.loads((CARD / "elimination" / "certificate.json").read_text())
d = json.loads((CARD / "elimination" / "system_f101.json").read_text())
den = Fr(cert["denominator"])
w = {tuple(int(x) for x in cert["rows"][str(i)][0]): Fr(int(cert["rows"][str(i)][1])) / den
     for i in range(len(cert["rows"]))}
rowmono = [tuple(int(x) for x in s.split()) for s in d["rows"]]
acc = {}
for r, c, v in d["entries"]:
    acc.setdefault(c, []).append((r, v))
bad = 0
for c, lst in acc.items():
    s = Fr(0)
    for r, v in lst:
        wu = w.get(rowmono[r])
        if wu is not None:
            s += wu * Fr(v, 4)
    if s != 0:
        bad += 1
        if bad < 4:
            print("   column %d gives %s" % (c, s))
s = Fr(0)
for r, v in d["rhs"]:
    wu = w.get(rowmono[r])
    if wu is not None:
        s += wu * Fr(v, 4)
print("full rational omega^T A over all %d columns: %d non-zero  (%.0fs)"
      % (len(acc), bad, time.time() - t0))
print("omega . b (exact rational) = %s" % s)
print("recorded y_dot_b           = %s" % cert["y_dot_b"])
print("omega . b == y_dot_b       :", s == Fr(cert["y_dot_b"]))
sys.exit(0 if bad == 0 and s != 0 else 1)
