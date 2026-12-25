#!/usr/bin/env python3
"""Collect many small supports of the reduced chart system.

Each run of farkas_sum2.py expresses one row in the span of a small set of
other rows; the set is a "support".  The union of many such supports is a
large subspace of the row space of the system, and a source-bearing row that
lies in that subspace gives a certificate whose value on the right-hand side
is that row's own (non-zero) right-hand side value.

    python3 collect_supports.py [n_targets] [limit]
"""
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 25
    limit = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    d = json.loads((HERE / "system_f101.json").read_text())
    rhs = {int(r) for r, _v in d["rhs"]}
    bz = [r for r in range(d["nrows"]) if r not in rhs]
    step = max(1, len(bz) // n)
    targets = bz[::step][:n]
    print("targets:", targets, flush=True)
    supports = {}
    for t in targets:
        tag = "_d%d" % t
        out = HERE / ("sparse_null_f101%s.json" % tag)
        if not out.exists():
            r = subprocess.run([sys.executable, str(HERE / "farkas_sum2.py"),
                                "101", str(limit), str(-t - 1), "all"],
                               capture_output=True, text=True)
            tail = [l for l in r.stdout.splitlines() if "phase 1" in l or "wrote" in l]
            print("target %d: %s" % (t, " | ".join(tail)), flush=True)
        if out.exists():
            j = json.loads(out.read_text())
            supports[str(t)] = j["support"]
    (HERE / "supports.json").write_text(json.dumps(supports, indent=1))
    allrows = sorted({r for v in supports.values() for r in v})
    print("supports: %d, distinct rows: %d" % (len(supports), len(allrows)), flush=True)
    print("wrote supports.json", flush=True)

if __name__ == "__main__":
    main()
