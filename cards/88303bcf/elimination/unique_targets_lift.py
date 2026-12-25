#!/usr/bin/env python3
"""Search the targets whose right-hand-side value is unique, and lift each
relation exactly.

This card's right-hand side has 122 non-zero rows but only seven distinct
values.  Every relation found so far is neutral on the right-hand side: the
contributions of the support cancel the target's own value exactly.  A target
whose value is carried by no other row is the best chance, because the
relation then needs a genuine combination of the other values to cancel it.

For each target: the modular greedy (the "same" pool, which excludes the
rows carrying the target's own value), then the exact rational lift.  The
first target whose lifted relation has a non-zero value on the right-hand
side is the certificate.

    python3 unique_targets_lift.py
"""
import json
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
TARGETS = [6300, 2530, 2513, 6510, 2512, 2514]


def run(cmd, timeout):
    print("=== %s" % " ".join(cmd), flush=True)
    try:
        p = subprocess.run(cmd, cwd=HERE, timeout=timeout,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    except subprocess.TimeoutExpired:
        print("   timed out after %ds" % timeout, flush=True)
        return None
    out = p.stdout.decode()
    for line in out.strip().split("\n")[-14:]:
        print("   " + line, flush=True)
    return out


def main():
    t0 = time.time()
    for target in TARGETS:
        print("===== target %d  (%.0fs elapsed)" % (target, time.time() - t0), flush=True)
        out = run([sys.executable, "farkas_sum2.py", "101", "4000", str(-(target + 1)), "same"],
                  timeout=1500)
        if out is None or "residual nnz 0" not in out:
            print("   the greedy did not converge", flush=True)
            continue
        rel = HERE / ("exact_relation_d%d.json" % target)
        out = run([sys.executable, "exact_relation_sum.py", "_d%d" % target], timeout=2400)
        if out is None or not rel.exists():
            print("   the exact lift did not finish", flush=True)
            continue
        d = json.loads(rel.read_text())
        val = d.get("lambda_dot_b")
        print("   verdict %s, lambda . b = %s" % (d.get("verdict"), val), flush=True)
        if d.get("verdict") == "PASS" and val not in (None, "0"):
            print("===== SUCCESS: target %d, lambda . b = %s" % (target, val), flush=True)
            return 0
    print("===== no target produced a non-neutral relation", flush=True)
    return 1


if __name__ == "__main__":
    sys.exit(main())
