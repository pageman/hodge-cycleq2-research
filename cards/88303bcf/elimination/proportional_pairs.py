#!/usr/bin/env python3
"""Two-row certificates from PROPORTIONAL rows.

If row_r = f * row_s with a rational f != 1, then row_r - f row_s = 0 is a left
null vector with support {r, s} and pairing b_r - f b_s, which is non-zero
unless the right-hand-side values happen to satisfy the same ratio.

Rows are grouped by their primitive direction (the integer vector divided by
the gcd of its entries, with a fixed sign), so every proportional pair lands
in one group; the factor of a pair is the ratio of the two contents.
"""
import json, sys, time
from collections import defaultdict
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    rows_mono = [tuple(int(x) for x in s.split()) for s in d["rows"]]
    cur = defaultdict(list)
    for r, c, v in d["entries"]:
        cur[r].append((c, v))

    groups = defaultdict(list)
    for r, ents in cur.items():
        g = 0
        for c, v in ents:
            g = gcd(g, abs(v))
        if g == 0:
            continue
        norm = tuple((c, v // g) for c, v in sorted(ents))
        groups[norm].append((r, g))
    print(f"{len(groups)} primitive directions ({time.time()-t0:.0f}s)", flush=True)

    multi = {k: v for k, v in groups.items() if len(v) > 1}
    print(f"directions with more than one row: {len(multi)}", flush=True)

    hits = []
    checked = 0
    for norm, members in multi.items():
        for i in range(len(members)):
            for j in range(i + 1, len(members)):
                r1, g1 = members[i]
                r2, g2 = members[j]
                checked += 1
                # row_r1 = (g1/g2) * row_r2
                f = Fr(g1, g2)
                if f == 1:
                    continue
                b1 = Fr(rhs.get(r1, 0))
                b2 = Fr(rhs.get(r2, 0))
                pairing = b1 - f * b2
                if pairing != 0:
                    hits.append({
                        "rows": [r1, r2],
                        "monomials": [list(rows_mono[r1]), list(rows_mono[r2])],
                        "factor": str(f),
                        "b": [rhs.get(r1, 0), rhs.get(r2, 0)],
                        "pairing": str(pairing),
                    })
    print(f"proportional pairs checked: {checked}", flush=True)
    print(f"pairs with a non-zero pairing: {len(hits)}", flush=True)
    for h in hits[:20]:
        print(f"  rows {h['rows']} b {h['b']} factor {h['factor']} "
              f"pairing {h['pairing']}", flush=True)
    (HERE / "proportional_pairs.json").write_text(json.dumps(
        {"checked": checked, "hits": hits}, indent=1))
    print(f"done ({time.time()-t0:.0f}s)", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
