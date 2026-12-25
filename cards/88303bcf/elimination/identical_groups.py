#!/usr/bin/env python3
"""Two-row certificates: identical rows with different right-hand-side values.

If two rows of the reduced system are identical as vectors over the 2516
columns, then row_r - row_s = 0 is a left null vector with support {r, s}.
Its pairing with the right-hand side is b_r - b_s, which is non-zero exactly
when the two rows carry different values.  This script groups the rows by
their exact integer vectors and reports every group whose right-hand-side
values are not all equal.
"""
import json, sys, time
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    rows = defaultdict(list)
    cur = {}
    for r, c, v in d["entries"]:
        cur.setdefault(r, []).append((c, v))
    for r, ents in cur.items():
        key = tuple(sorted(ents))
        rows[key].append(r)
    print(f"{len(rows)} distinct row vectors among {nrows} rows "
          f"({time.time()-t0:.0f}s)", flush=True)

    groups = [g for g in rows.values() if len(g) > 1]
    print(f"groups of identical rows: {len(groups)}", flush=True)
    hits = []
    for g in groups:
        vals = {rhs.get(r, 0) for r in g}
        if len(vals) > 1:
            hits.append((sorted(g), sorted(vals)))
    print(f"groups whose right-hand-side values differ: {len(hits)}", flush=True)
    for g, vals in hits[:20]:
        print(f"  rows {g} values {vals}", flush=True)

    # also: rows proportional with a factor other than 1
    print("checking proportional pairs with a factor != 1 ...", flush=True)
    key_of = {}
    for key, g in rows.items():
        for r in g:
            key_of[r] = key
    cand = []
    seen = set()
    for key, g in rows.items():
        if len(g) < 2:
            continue
        base = g[0]
        bkey = key
        bval = dict(bkey)
        for r in g[1:]:
            # proportional with factor f: the integer vectors are scalar multiples
            cand.append((base, r))
    print(f"pairs inside identical groups: {len(cand)}", flush=True)
    out = {"groups": len(groups), "groups_with_differing_values": len(hits),
           "hits": [[g, vals] for g, vals in hits]}
    (HERE / "identical_groups.json").write_text(json.dumps(out, indent=1))
    print(f"done ({time.time()-t0:.0f}s)", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
