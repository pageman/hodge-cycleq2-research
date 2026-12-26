#!/usr/bin/env python3
"""The slot system of card 88303bcf: the chart conditions in RAW form.

The Lean packaging (lean/gen_sum.py) proves the chart condition with the
'contrib' lists of the template: for every numerator index j and every slot
monomial m (of degree 10) the weighted contributions of the certificate rows
to that slot must sum to zero, and the same for the F^2 descent (the 'f2'
slots).  This script computes exactly those conditions.

  chart slot (j, m):   sum_r w_r * contrib(hExp, r, j+1)        at m
                     + sum_r w_r * contrib(h2Exp j, r, 0)        at m
                     + sum_r w_r * contrib0(cExp j, r)           at m   = 0
  f2 slot (m):        sum_r w_r * contrib0(f2Exp, r)              at m   = 0

with

  hExp   = (normal F)^2 * S
  h2Exp j = normal F * S * pderiv (j+1) F
  cExp j = pderiv (j+1) F * (S * pderiv 0 (normal F) + normal F * pderiv 0 S)
           - normal F * (S * pderiv (j+1) (normal F) + normal F * pderiv (j+1) S)
  f2Exp  = F^2

The script runs in two modes.

  --validate J   read the verified certificate of the sibling card 3f8b747a
                 (certificates/shadow_J{J}.json), recompute its slots from the
                 model and compare them with the stored ones: this is the
                 check that the slot conditions computed here are the ones the
                 Lean proof uses.

  --matrix       build the slot matrix of the SUM instance over a given
                 support (the union of the ten sibling supports by default),
                 over a prime, and report its rank and the dimension of the
                 kernel of the certificate.

usage:
  python3 slot_system.py --validate 0
  python3 slot_system.py --matrix 101
"""
import json
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "lean"))
import gen_sum as G  # noqa: E402

SIB = HERE.parent.parent / "3f8b747a" / "certificates"
TEN = [tuple(e) for e in G.TEN]


def eval_num(c):
    """The rational value of a Lean coefficient of the monomial-sum algebra."""
    if isinstance(c, G.Num):
        t = c.text.replace(" ", "")
        if "/" in t:
            a, b = t.split("/")
            return Fr(int(a), int(b))
        return Fr(int(t))
    if isinstance(c, G.Nat):
        return Fr(c.k)
    if isinstance(c, G.Raw):
        return Fr(-1) if c.text.strip() in ("(-1)", "-1") else None
    if isinstance(c, G.Mul):
        a = eval_num(c.a)
        b = eval_num(c.b)
        if a is None or b is None:
            return None
        return a * b
    raise TypeError(c)


def families(expS):
    """The multiplier families of the chart equation, for the denominator expS."""
    nExp = G.mlpderivS(G.EXP_F, 0)
    hExp = G.mlmulS(G.mlmulS(nExp, nExp), expS)
    h2Exp = [G.mlmulS(G.mlmulS(nExp, expS), G.mlpderivS(G.EXP_F, j + 1))
             for j in range(5)]
    brA = G.mladdS(G.mlmulS(expS, G.mlpderivS(nExp, 0)),
                   G.mlmulS(nExp, G.mlpderivS(expS, 0)))
    brB = [G.mladdS(G.mlmulS(expS, G.mlpderivS(nExp, j + 1)),
                    G.mlmulS(nExp, G.mlpderivS(expS, j + 1))) for j in range(5)]
    cExp = [G.mladdS(G.mlmulS(G.mlpderivS(G.EXP_F, j + 1), brA),
                     G.mlmulS(G.mlscaleS(G.Raw("(-1)"), nExp), brB[j]))
            for j in range(5)]
    f2Exp = G.mlmulS(G.EXP_F, G.EXP_F)
    return hExp, h2Exp, cExp, f2Exp


def merge_terms(terms):
    """The terms of one slot, merged by row (the Lean list keeps duplicates)."""
    out = {}
    for (r, w) in terms:
        out[tuple(r)] = out.get(tuple(r), Fr(0)) + w
    return sorted((k, v) for k, v in out.items() if v)


def slot_terms(rows, fams):
    """The slot conditions of a certificate.

    rows   : list of (exponent vector, rational weight)
    fams   : (hExp, h2Exp, cExp, f2Exp)

    returns (chart, f2) where chart[(j, slot)] = list of (row, weight) and
    f2[slot] = list of (row, weight).

    The terms of one family are merged (the monomial-sum algebra of the Lean
    generator keeps the duplicates of a product, and the stored certificates
    merge them); the families are kept apart, which is how the stored
    certificates of card 3f8b747a list them.
    """
    hExp, h2Exp, cExp, f2Exp = fams
    chart = {}
    f2 = {}
    for (r, w) in rows:
        for j in range(5):
            for (slot, mult, coef) in G.contrib(hExp, r, j + 1):
                d = chart.setdefault((j, tuple(slot), 0), {})
                d[tuple(r)] = d.get(tuple(r), Fr(0)) + w * mult * eval_num(coef)
            for (slot, mult, coef) in G.contrib(h2Exp[j], r, 0):
                # the second summand of the chart divergence is SUBTRACTED
                d = chart.setdefault((j, tuple(slot), 1), {})
                d[tuple(r)] = d.get(tuple(r), Fr(0)) - w * mult * eval_num(coef)
            for (slot, coef) in G.contrib0(cExp[j], r):
                d = chart.setdefault((j, tuple(slot), 2), {})
                d[tuple(r)] = d.get(tuple(r), Fr(0)) + w * eval_num(coef)
        for (slot, coef) in G.contrib0(f2Exp, r):
            d = f2.setdefault(tuple(slot), {})
            d[tuple(r)] = d.get(tuple(r), Fr(0)) + w * eval_num(coef)
    out = {}
    for key, d in chart.items():
        lst = [(k, v) for k, v in d.items() if v]
        if lst:
            out[(key[0], key[1])] = out.get((key[0], key[1]), []) + lst
    outf = {}
    for key, d in f2.items():
        lst = [(k, v) for k, v in d.items() if v]
        if lst:
            outf[key] = lst
    return out, outf


def slot_matrix(rows, fams):
    """The slot matrix: rows = slots, columns = certificate rows.

    Entry (slot, r) = the total contribution of the row r to that slot.
    Chart slots and F^2 slots are stacked, chart first.
    """
    chart, f2 = slot_terms(rows, fams)
    idx = {tuple(r): i for i, (r, _w) in enumerate(rows)}
    keys = sorted(chart.keys()) + sorted(("f2", k) for k in f2.keys())
    M = []
    for key in keys:
        row = [Fr(0)] * len(rows)
        terms = f2[key[1]] if key[0] == "f2" else chart[key]
        for (r, w) in terms:
            row[idx[tuple(r)]] += w
        M.append(row)
    return keys, M


def validate(J):
    """Recompute the slots of the sibling's certificate J and compare."""
    path = SIB / ("shadow_J%d.json" % J)
    sh = json.loads(path.read_text())
    rows = [(tuple(int(x) for x in e["exp"]), Fr(e["w"])) for e in sh["cert_rows"]]
    expS = [(tuple(sh["S_exp"]), G.Num("1"))]
    fams = families(expS)
    chart, f2 = slot_terms(rows, fams)
    print("J%d: S = %s, %d certificate rows" % (J, sh["S_exp"], len(rows)))
    print("  slots computed: %d chart, %d f2" % (len(chart), len(f2)))
    bad = []
    for key, terms in chart.items():
        tot = sum((w for (_r, w) in terms), Fr(0))
        if tot:
            bad.append((key, tot, len(terms)))
    badf = []
    for key, terms in f2.items():
        tot = sum((w for (_r, w) in terms), Fr(0))
        if tot:
            badf.append((key, tot, len(terms)))
    print("  chart slots with a non-zero total: %d" % len(bad))
    print("  f2 slots with a non-zero total: %d" % len(badf))
    for b in bad[:5]:
        print("    ", b)
    for b in badf[:5]:
        print("    ", b)
    # compare with the stored slots
    stored = {}
    for s in sh["chart_slots"]:
        stored[(s["j"], tuple(s["slot"]))] = s
    print("  stored chart slots: %d" % len(stored))
    same = 0
    diff = []
    for key, terms in chart.items():
        st = stored.get(key)
        if st is None:
            diff.append(("missing", key))
            continue
        stterms = sorted((tuple(t["exp"]), Fr(t["w"])) for t in st["terms"])
        myterms = sorted((tuple(r), w) for (r, w) in terms)
        if stterms == myterms:
            same += 1
        else:
            diff.append(("different", key, stterms[:2], myterms[:2]))
    print("  slots that agree with the stored certificate: %d of %d"
          % (same, len(chart)))
    for d in diff[:3]:
        print("    ", d)
    stf = {}
    for s in sh["f2_slots"]:
        stf[tuple(s["slot"])] = s
    samef = 0
    difff = []
    for key, terms in f2.items():
        st = stf.get(key)
        if st is None:
            difff.append(("missing", key))
            continue
        stterms = sorted((tuple(t["exp"]), Fr(t["w"])) for t in st["terms"])
        myterms = sorted((tuple(r), w) for (r, w) in terms)
        if stterms == myterms:
            samef += 1
        else:
            difff.append(("different", key, stterms[:2], myterms[:2]))
    print("  f2 slots that agree with the stored certificate: %d of %d"
          % (samef, len(f2)))
    for d in difff[:3]:
        print("    ", d)
    return {"chart_slots": len(chart), "f2_slots": len(f2),
            "chart_totals_zero": len(bad) == 0, "f2_totals_zero": len(badf) == 0,
            "chart_agree": same, "f2_agree": samef,
            "chart_differences": len(diff), "f2_differences": len(difff)}


def sibling_support():
    """The union of the ten verified sibling supports (raw degree-22 monomials)."""
    sup = []
    seen = set()
    for J in range(10):
        sh = json.loads((SIB / ("shadow_J%d.json" % J)).read_text())
        for e in sh["cert_rows"]:
            x = tuple(int(v) for v in e["exp"])
            if x not in seen:
                seen.add(x)
                sup.append(x)
    return sup


def sum_families():
    return families([(tuple(e), G.Num("1")) for e in TEN])


def matrix_mode(P):
    """The slot matrix of the sum instance over the union sibling support."""
    t0 = time.time()
    sup = sibling_support()
    print("support: %d raw monomials (union of the ten sibling supports)"
          % len(sup), flush=True)
    fams = sum_families()
    print("families: hExp %d, h2Exp %s, cExp %s, f2Exp %d terms"
          % (len(fams[0]), [len(x) for x in fams[1]], [len(x) for x in fams[2]],
             len(fams[3])), flush=True)
    rows = [(r, Fr(1)) for r in sup]
    chart, f2 = slot_terms(rows, fams)
    print("slots: %d chart, %d f2  (%.0fs)"
          % (len(chart), len(f2), time.time() - t0), flush=True)
    idx = {r: i for i, r in enumerate(sup)}
    keys = sorted(chart.keys()) + sorted(("f2", k) for k in f2.keys())
    entries = []
    for i, key in enumerate(keys):
        terms = f2[key[1]] if key[0] == "f2" else chart[key]
        for (r, w) in terms:
            v = w.numerator * pow(w.denominator, P - 2, P) % P
            entries.append((i, idx[tuple(r)], v))
    print("matrix entries: %d" % len(entries), flush=True)
    # the pairing with the inhomogeneous term, per support row
    inh = {}
    sq = G.mlmul_pairs([(e, G.Num("1"), Fr(1)) for e in TEN],
                       [(e, G.Num("1"), Fr(1)) for e in TEN])
    prod = G.mlmul_pairs(sq, [(G.EXP_SRC[0][0], G.EXP_SRC[0][1], Fr(-9)),
                              (G.EXP_SRC[1][0], G.EXP_SRC[1][1], Fr(1, 2))])
    for (e, _c, v) in prod:
        inh[tuple(e)] = inh.get(tuple(e), Fr(0)) + v
    # the rhs is reduced modulo F^2 by the model
    sys.path.insert(0, str(HERE.parent / "model"))
    import cq2
    model = cq2.Model({m: Fr(1) for m in TEN})
    redrhs = model.build(mod=2)[2]
    print("reduced rhs rows: %d" % len(redrhs), flush=True)
    npair = [(r, redrhs.get(r, Fr(0))) for r in sup]
    print("support rows that carry a right-hand-side value: %d"
          % sum(1 for (_r, v) in npair if v), flush=True)
    # rank over F_p
    import numpy as np
    rowsidx = {}
    adj = {}
    for (i, j, v) in entries:
        if v:
            adj.setdefault(i, []).append((j, v))
    order = sorted(adj)
    pivots = {}          # pivot column -> the SCALED pivot row
    rnk = 0
    for i in order:
        cur = {j: v for (j, v) in adj[i]}
        for pc in list(pivots):
            f = cur.get(pc)
            if f:
                for (j2, v2) in pivots[pc].items():
                    cur[j2] = (cur.get(j2, 0) - f * v2) % P
        nz = sorted((j, v) for (j, v) in cur.items() if v)
        if nz:
            j, v = nz[0]
            inv = pow(v, P - 2, P)
            pivots[j] = {j2: v2 * inv % P for (j2, v2) in cur.items() if v2}
            rnk += 1
    print("rank of the slot matrix over F_%d: %d of %d rows, %d columns"
          % (P, rnk, len(keys), len(sup)), flush=True)
    print("kernel dimension over F_%d: %d" % (P, len(sup) - rnk), flush=True)
    return 0


def rank_mod(entries, ncols, P):
    """The rank of a sparse matrix over F_P (entries: (row, col, value))."""
    adj = {}
    for (i, j, v) in entries:
        if v:
            adj.setdefault(i, []).append((j, v))
    pivots = {}
    rnk = 0
    for i in sorted(adj):
        cur = {j: v for (j, v) in adj[i]}
        for pc in list(pivots):
            f = cur.get(pc)
            if f:
                for (j2, v2) in pivots[pc].items():
                    cur[j2] = (cur.get(j2, 0) - f * v2) % P
        nz = sorted((j, v) for (j, v) in cur.items() if v)
        if nz:
            j, v = nz[0]
            inv = pow(v, P - 2, P)
            pivots[j] = {j2: v2 * inv % P for (j2, v2) in cur.items() if v2}
            rnk += 1
    return rnk


def support_matrix(sup, fams, P):
    """The slot matrix of the sum instance over a given support."""
    rows = [(r, Fr(1)) for r in sup]
    chart, f2 = slot_terms(rows, fams)
    keys = sorted(chart.keys()) + sorted(("f2", k) for k in f2.keys())
    idx = {r: i for i, r in enumerate(sup)}
    ent = []
    for i, key in enumerate(keys):
        terms = f2[key[1]] if key[0] == "f2" else chart[key]
        for (r, w) in terms:
            v = w.numerator * pow(w.denominator, P - 2, P) % P
            ent.append((i, idx[tuple(r)], v))
    return keys, ent


def findings(P):
    """The findings of this attempt, in one run."""
    t0 = time.time()
    out = {"prime": P}
    print("== the slot conditions of the sum instance ==", flush=True)
    fams = sum_families()
    # 1. the validation against the verified sibling certificates
    print("-- the sibling certificates, recomputed from the model --", flush=True)
    for J in (0, 9):
        v = validate(J)
        out["validate_J%d" % J] = v
    # 2. the slot matrix on the sibling supports
    print("-- the slot matrix of the sum on the sibling supports --", flush=True)
    res = {}
    for J in range(10):
        sh = json.loads((SIB / ("shadow_J%d.json" % J)).read_text())
        sup = sorted(set(tuple(int(v) for v in e["exp"]) for e in sh["cert_rows"]))
        keys, ent = support_matrix(sup, fams, P)
        rnk = rank_mod(ent, len(sup), P)
        res["J%d" % J] = {"support": len(sup), "slots": len(keys),
                          "rank": rnk, "kernel": len(sup) - rnk}
        print("  J%d: support %d, slots %d, rank %d, kernel dimension %d"
              % (J, len(sup), len(keys), rnk, len(sup) - rnk), flush=True)
    sup = sibling_support()
    keys, ent = support_matrix(sup, fams, P)
    rnk = rank_mod(ent, len(sup), P)
    res["union"] = {"support": len(sup), "slots": len(keys), "rank": rnk,
                    "kernel": len(sup) - rnk}
    print("  union of the ten supports: support %d, slots %d, rank %d, "
          "kernel dimension %d" % (len(sup), len(keys), rnk, len(sup) - rnk),
          flush=True)
    out["slot_matrix"] = res
    print("done (%.0fs)" % (time.time() - t0), flush=True)
    (HERE / "slot_findings.json").write_text(json.dumps(out, indent=1))
    print("wrote slot_findings.json", flush=True)
    return 0


def main():
    t0 = time.time()
    if "--validate" in sys.argv:
        J = int(sys.argv[sys.argv.index("--validate") + 1])
        return validate(J)
    if "--matrix" in sys.argv:
        P = int(sys.argv[sys.argv.index("--matrix") + 1])
        return matrix_mode(P)
    if "--findings" in sys.argv:
        i = sys.argv.index("--findings")
        P = int(sys.argv[i + 1]) if len(sys.argv) > i + 1 else 1000003
        return findings(P)
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
