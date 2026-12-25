#!/usr/bin/env python3
"""Proportional right-hand-side pairs modulo a small span of free rows.

The exact relation of exact_relation_d884.json is

    A_884 - (1/2) A_5295 = sum of 25 free rows,

so modulo the span of those 25 free rows the right-hand-side row 884 is half
the row 5295.  The coefficient 1/2 is exactly b_884 / b_5295 (144 / 288), and
that is why the pairing of this relation is zero.

The certificate of this card is a relation whose right-hand-side part is NOT
proportional to the right-hand-side values.  The cheapest way to get one is to
find a right-hand-side row t and a ratio c with

    A_t - c A_u  in  span(F)

for a SMALL span F of free rows and c != b_t / b_u: the relation
e_t - c e_u + (free part) then annihilates every column and its pairing with
the right-hand side is b_t - c b_u != 0.

This script reduces the 122 right-hand-side rows modulo each candidate span of
free rows (over F_101), lists every proportional pair with its ratio, and
flags the pairs whose ratio differs from the ratio of the right-hand-side
values.

    python3 rhs_pairs_mod_span.py
"""
import json, sys, time
from fractions import Fraction as Fr
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
P = 101

def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, int(v)))
    rhs_rows = sorted(rhs)

    # --- the candidate spans of free rows ---
    spans = {}
    rel = json.loads((HERE / "exact_relation_d884.json").read_text())
    sup = rel["support"]
    sol = [Fr(v) for v in rel["solution"]]
    spans["d884"] = [sup[i] for i in range(len(sup)) if sol[i] and sup[i] not in rhs]
    for name in ["exact_relation_rhsrows.json"]:
        p = HERE / name
        if p.exists():
            j = json.loads(p.read_text())
            s = j.get("support") or []
            spans["rhsrows"] = [r for r in s if r not in rhs]
    # the free rows of the rel403 / rel25 relations, if their files are around
    for p in sorted(HERE.glob("sparse_null_f101_*.json")):
        j = json.loads(p.read_text())
        tgt = int(j.get("target_row", -1))
        free = [int(r) for r in j.get("support", []) if int(r) != tgt and int(r) not in rhs]
        if free:
            spans[p.stem.replace("sparse_null_f101_", "sw_")] = free
    print("candidate spans: %s" % {k: len(v) for k, v in spans.items()}, flush=True)

    out = {}
    for name, F in spans.items():
        F = sorted(set(F))
        if not F:
            continue
        # echelon basis of the span over F_101
        E = np.zeros((len(F), ncols), dtype=np.int32)
        for i, r in enumerate(F):
            for c, v in byrow[r]:
                E[i, c] = int(v) % P
        pivcols = []
        ech = []
        rank = 0
        for c in range(ncols):
            nz = np.nonzero(E[rank:, c])[0]
            if len(nz) == 0:
                continue
            rr = rank + int(nz[0])
            if rr != rank:
                E[[rank, rr]] = E[[rr, rank]]
            inv = pow(int(E[rank, c]) % P, P - 2, P)
            E[rank] = (E[rank].astype(np.int64) * inv % P).astype(np.int32)
            below = np.nonzero(E[rank+1:, c])[0] + rank + 1
            if len(below):
                f = E[below, c].astype(np.int32)[:, None]
                E[below] = (E[below].astype(np.int64) - f * E[rank].astype(np.int64)[None, :]) % P
                E[rank+1:, c] = 0
            ech.append(E[rank].copy())
            pivcols.append(c)
            rank += 1
            if rank == len(F):
                break
        # reduce the right-hand-side rows modulo the span
        Q = np.zeros((len(rhs_rows), ncols), dtype=np.int32)
        for i, r in enumerate(rhs_rows):
            for c, v in byrow[r]:
                Q[i, c] = int(v) % P
        for i, v in enumerate(ech):
            p = pivcols[i]
            f = Q[:, p].astype(np.int64) * pow(int(v[p]) % P, P - 2, P) % P
            nzr = np.nonzero(f)[0]
            if len(nzr):
                Q[nzr] = (Q[nzr].astype(np.int64)
                          - f[nzr][:, None] * v.astype(np.int64)[None, :]) % P
            Q[:, p] = 0
        # proportional pairs
        pairs = []
        for i in range(len(rhs_rows)):
            for j in range(i + 1, len(rhs_rows)):
                qi = Q[i]
                qj = Q[j]
                if not qi.any():
                    continue
                if not qj.any():
                    continue
                k = int(np.nonzero(qj)[0][0])
                if qj[k] == 0:
                    continue
                k = int(np.nonzero(qj)[0][0])
                if qj[k] == 0:
                    continue
                c = int(qi[k]) * pow(int(qj[k]) % P, P - 2, P) % P
                # the direct check: qi == c * qj  (NOT c*qi == c*qj)
                if not np.array_equal(qi.astype(np.int64) % P,
                                      (qj.astype(np.int64) * c) % P):
                    continue
                bt, bu = rhs[rhs_rows[i]], rhs[rhs_rows[j]]
                # the ratio c is such that qi = c qj, i.e. A_t = c A_u mod span
                ratio_b = Fr(bt, bu) if bu else None
                cand = (c != 0 and (ratio_b is None or Fr(c) != ratio_b))
                pairs.append({"t": rhs_rows[i], "u": rhs_rows[j], "c_mod": c,
                              "b_t": bt, "b_u": bu, "b_ratio": str(ratio_b),
                              "non_b_matching": bool(cand)})
        out[name] = {"span_size": len(F), "rank": rank, "pairs": pairs}
        print("%-10s span %d rows (rank %d): %d proportional pairs, %d with a "
              "non-b-matching ratio (%.0fs)"
              % (name, len(F), rank, len(pairs), sum(1 for p in pairs if p["non_b_matching"]),
                 time.time()-t0), flush=True)
        for p in pairs:
            print("    t=%d u=%d c=%d  b=%d,%d  b-ratio=%s  %s"
                  % (p["t"], p["u"], p["c_mod"], p["b_t"], p["b_u"], p["b_ratio"],
                     "*** NON-B-MATCHING ***" if p["non_b_matching"] else ""), flush=True)
    (HERE / "rhs_pairs_mod_span.json").write_text(json.dumps(out, indent=1))
    print("wrote rhs_pairs_mod_span.json (%.0fs)" % (time.time()-t0), flush=True)
    return 0

if __name__ == "__main__":
    main()
