#!/usr/bin/env python3
"""Relations whose TARGET carries a source term.

The relations the greedy finds on source-free targets are supported on
source-free rows, and their value on the right-hand side is zero for that
reason.  A certificate must touch a row that carries a source term, so the
target is taken from the source-bearing rows here, and the exact rational
solution of the support's subsystem is computed afterwards.

    python3 collect_source_targets.py [n] [limit]
"""
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    limit = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    d = json.loads((HERE / "system_f101.json").read_text())
    rhs = sorted(int(r) for r, _v in d["rhs"])
    step = max(1, len(rhs) // n)
    targets = rhs[::step][:n]
    print("source-bearing targets:", targets, flush=True)
    for t in targets:
        tag = "_d%d" % t
        out = HERE / ("sparse_null_f101%s.json" % tag)
        if not out.exists():
            r = subprocess.run([sys.executable, str(HERE / "farkas_sum2.py"),
                                "101", str(limit), str(-t - 1), "all"],
                               capture_output=True, text=True)
            tail = [l for l in r.stdout.splitlines() if "phase 1" in l]
            print("target %d: %s" % (t, " | ".join(tail)), flush=True)
        if not out.exists():
            continue
        r = subprocess.run([sys.executable, str(HERE / "cert_from_support.py"), tag],
                           capture_output=True, text=True)
        for l in r.stdout.splitlines():
            if ("value on the right" in l) or ("FOUND" in l) or ("failures" in l):
                print("   %s :: %s" % (tag, l), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
