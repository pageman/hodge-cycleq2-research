#!/usr/bin/env python3
"""Independent check of the findings of card 88303bcf, attempt 2.

This script does NOT import the prover's elimination/slot_system.py.  It
re-derives the certificate conditions on a different path:

  * the multiplier families are built with the platform model's own polynomial
    algebra (cards/88303bcf/model/cq2.py), which works with Fint = 2F and
    src_int = 4 * sparseSource, so every family is 4 times the Lean one and
    every slot condition is 4 times the Lean one - the conditions are the
    same;
  * the contribution lists contrib / contrib0 are re-implemented here from
    their Lean definitions,
    contrib(L, r, i) = [(r - e + e_i, r_i - e_i + 1, coef(e)) for e in L, e <= r]
    contrib0(L, r)  = [(r - e, coef(e)) for e in L, e <= r];
  * the certificate is checked against the model's own chart columns, which
    does not involve the slot algebra at all.

Every verdict is computed in exact rational arithmetic; the only modular
arithmetic is the rank of a matrix, and the prime is stated.

  python3 lean_check.py            (from the card's independent/ directory)
"""
import json
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
CARD = HERE.parent
sys.path.insert(0, str(CARD / "model"))
import cq2  # noqa: E402

SIB = CARD.parent / "3f8b747a" / "certificates"
TEN = [(3, 0, 0, 0, 0, 0), (2, 0, 0, 0, 1, 0), (1, 1, 0, 1, 0, 0),
       (1, 0, 0, 1, 0, 1), (1, 0, 0, 0, 2, 0), (0, 1, 0, 1, 1, 0),
       (0, 0, 3, 0, 0, 0), (0, 0, 1, 2, 0, 0), (0, 0, 0, 1, 1, 1),
       (0, 0, 0, 0, 3, 0)]


def le(e, r):
    return all(e[k] <= r[k] for k in range(6))


def contrib(L, r, i):
    """The contribution list of a row to the slots of a derivative family."""
    out = []
    for (e, c) in L.items():
        if le(e, r):
            slot = tuple(r[k] - e[k] for k in range(6))
            slot = slot[:i] + (slot[i] + 1,) + slot[i + 1:]
            out.append((slot, r[i] - e[i] + 1, c))
    return out


def contrib0(L, r):
    out = []
    for (e, c) in L.items():
        if le(e, r):
            out.append((tuple(r[k] - e[k] for k in range(6)), c))
    return out


def families(model, S):
    """The multiplier families, from the model's own polynomials."""
    Nm, N2 = model.Nm, model.N2
    hExp = cq2.pmul(N2, S)
    h2Exp = [cq2.pmul(cq2.pmul(Nm, S), model.Fj[j]) for j in range(5)]
    cExp = [model._Pj(j) for j in range(5)]
    f2Exp = model.F2
    return hExp, h2Exp, cExp, f2Exp


def slot_terms(rows, fams):
    """The slot conditions, with the terms of one family merged."""
    hExp, h2Exp, cExp, f2Exp = fams
    chart = {}
    f2 = {}
    for (r, w) in rows:
        for j in range(5):
            for (slot, mult, coef) in contrib(hExp, r, j + 1):
                d = chart.setdefault((j, slot, 0), {})
                d[r] = d.get(r, Fr(0)) + w * mult * coef
            for (slot, mult, coef) in contrib(h2Exp[j], r, 0):
                d = chart.setdefault((j, slot, 1), {})
                d[r] = d.get(r, Fr(0)) - w * mult * coef
            for (slot, coef) in contrib0(cExp[j], r):
                d = chart.setdefault((j, slot, 2), {})
                d[r] = d.get(r, Fr(0)) + w * coef
        for (slot, coef) in contrib0(f2Exp, r):
            d = f2.setdefault(slot, {})
            d[r] = d.get(r, Fr(0)) + w * coef
    out = {}
    for key, d in chart.items():
        lst = [(k, v) for k, v in d.items() if v]
        if lst:
            out[(key[0], key[1])] = out.get((key[0], key[1]), []) + lst
    outf = {k: [(kk, v) for kk, v in d.items() if v] for k, d in f2.items()}
    return out, outf


def check_sibling(J):
    """The slot conditions of a verified sibling certificate."""
    sh = json.loads((SIB / ("shadow_J%d.json" % J)).read_text())
    rows = [(tuple(int(x) for x in e["exp"]), Fr(e["w"])) for e in sh["cert_rows"]]
    S = {tuple(sh["S_exp"]): Fr(1)}
    model = cq2.Model(S)
    fams = families(model, S)
    chart, f2 = slot_terms(rows, fams)
    bad = [k for k, t in chart.items() if sum((w for (_r, w) in t), Fr(0))]
    badf = [k for k, t in f2.items() if sum((w for (_r, w) in t), Fr(0))]
    stored = {}
    for s in sh["chart_slots"]:
        stored[(s["j"], tuple(s["slot"]))] = s
    same = 0
    for key, terms in chart.items():
        st = stored.get(key)
        if st is None:
            continue
        stt = sorted((tuple(t["exp"]), Fr(t["w"])) for t in st["terms"])
        mine = sorted((k, v / 4) for (k, v) in terms)
        if stt == mine:
            same += 1
    storedf = {}
    for s in sh["f2_slots"]:
        storedf[tuple(s["slot"])] = s
    samef = 0
    for key, terms in f2.items():
        st = storedf.get(key)
        if st is None:
            continue
        stt = sorted((tuple(t["exp"]), Fr(t["w"])) for t in st["terms"])
        mine = sorted((k, v / 4) for (k, v) in terms)
        if stt == mine:
            samef += 1
    return {"J": J, "chart_slots": len(chart), "f2_slots": len(f2),
            "chart_totals_zero": not bad, "f2_totals_zero": not badf,
            "chart_agree": same, "f2_agree": samef,
            "chart_stored": len(stored), "f2_stored": len(storedf)}


def check_columns(J):
    """The certificate against the model's own chart columns."""
    sh = json.loads((SIB / ("shadow_J%d.json" % J)).read_text())
    rows = [(tuple(int(x) for x in e["exp"]), Fr(e["w"])) for e in sh["cert_rows"]]
    w = {}
    for (r, ww) in rows:
        w[r] = w.get(r, Fr(0)) + ww
    S = {tuple(sh["S_exp"]): Fr(1)}
    model = cq2.Model(S)
    cols, _bychar = model.unknowns()
    worst = Fr(0)
    bad = 0
    for (j, m) in cols:
        col = model.column(j, m)
        s = Fr(0)
        for (mm, cc) in col.items():
            ww = w.get(mm)
            if ww:
                s += ww * cc
        if s:
            bad += 1
            if abs(s) > worst:
                worst = abs(s)
    rhs = model.build(mod=2)[2]
    val = Fr(0)
    for (mm, cc) in rhs.items():
        ww = w.get(mm)
        if ww:
            val += ww * cc
    return {"J": J, "columns": len(cols), "columns_violated": bad,
            "max_abs_value": worst, "pairing_on_reduced_rhs": val}


def rank_mod(entries, P):
    adj = {}
    for (i, j, v) in entries:
        if v:
            adj.setdefault(i, []).append((j, v))
    pivots = {}
    rnk = 0
    for i in sorted(adj):
        cur = dict(adj[i])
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


def slot_matrix(sup, fams, P):
    chart, f2 = slot_terms([(r, Fr(1)) for r in sup], fams)
    keys = sorted(chart.keys()) + sorted(("f2", k) for k in f2.keys())
    idx = {r: i for i, r in enumerate(sup)}
    ent = []
    for i, key in enumerate(keys):
        terms = f2[key[1]] if key[0] == "f2" else chart[key]
        for (r, w) in terms:
            v = w.numerator * pow(w.denominator, P - 2, P) % P
            ent.append((i, idx[r], v))
    return len(keys), ent


def check_sum_slots(P):
    """The slot matrix of the sum instance on the sibling supports."""
    model = cq2.Model({m: Fr(1) for m in TEN})
    fams = families(model, {m: Fr(1) for m in TEN})
    out = []
    union = set()
    for J in range(10):
        sh = json.loads((SIB / ("shadow_J%d.json" % J)).read_text())
        sup = sorted(set(tuple(int(v) for v in e["exp"]) for e in sh["cert_rows"]))
        union |= set(sup)
        nslots, ent = slot_matrix(sup, fams, P)
        rnk = rank_mod(ent, P)
        out.append(("J%d" % J, len(sup), nslots, rnk, len(sup) - rnk))
    sup = sorted(union)
    nslots, ent = slot_matrix(sup, fams, P)
    rnk = rank_mod(ent, P)
    out.append(("union", len(sup), nslots, rnk, len(sup) - rnk))
    return out


def check_ranks():
    out = []
    for p in (7, 13, 17, 19, 23, 101, 1000003):
        f = CARD / "elimination" / ("rank_f%d.json" % p)
        if not f.exists():
            continue
        d = json.loads(f.read_text())
        out.append((p, d["rank_A"], d["rank_aug"], d["b_outside_image"]))
    return out


def pool_size():
    """The size of the free-row pool exact_rhs_space.py reduces against."""
    E = CARD / "elimination"
    d = json.loads((E / "system_f101.json").read_text())
    rhs = {int(r) for r, v in d["rhs"]}
    rel = json.loads((E / "exact_relation_d884.json").read_text())
    sup, sol = rel["support"], rel["solution"]
    d884 = {sup[i] for i in range(len(sup)) if sol[i] and sup[i] not in rhs}
    supp = json.loads((E / "supports.json").read_text())
    supports = set()
    for v in supp.values():
        supports |= {int(x) for x in v}
    everything = set(d884) | supports
    for p in sorted(E.glob("sparse_null_f101_*.json")):
        j = json.loads(p.read_text())
        tgt = int(j.get("target_row", -1))
        everything |= {int(r) for r in j.get("support", [])
                       if int(r) != tgt and int(r) not in rhs}
    return len(d884), len(supports), len(everything), len(rhs)


def main():
    t0 = time.time()
    print("== independent check of card 88303bcf, attempt 2 ==")
    print("path: the model's own polynomial algebra and a re-implementation of")
    print("       contrib/contrib0; the prover's elimination/slot_system.py is")
    print("       NOT imported.")
    ok = True
    print()
    print("-- A. the sibling certificates, slot conditions --")
    for J in (0, 9, 5):
        r = check_sibling(J)
        print("   J%d: %d chart slots (stored %d), %d f2 slots (stored %d);" % (
            J, r["chart_slots"], r["chart_stored"], r["f2_slots"],
            r["f2_stored"]))
        print("        totals zero: %s / %s; terms agree: %d / %d and %d / %d" % (
            r["chart_totals_zero"], r["f2_totals_zero"], r["chart_agree"],
            r["chart_slots"], r["f2_agree"], r["f2_slots"]))
        ok = ok and r["chart_totals_zero"] and r["f2_totals_zero"]
        ok = ok and r["chart_agree"] == r["chart_slots"]
        ok = ok and r["f2_agree"] == r["f2_slots"]
    print()
    print("-- A2. the sibling certificates against the model's own columns --")
    for J in (0, 9):
        r = check_columns(J)
        print("   J%d: %d chart columns, %d violated (max |value| %s); the" % (
            J, r["columns"], r["columns_violated"], r["max_abs_value"]))
        print("        pairing on the reduced right-hand side is %s" % (
            r["pairing_on_reduced_rhs"],))
        ok = ok and r["columns_violated"] == 0
        ok = ok and r["pairing_on_reduced_rhs"] != 0
    print()
    print("-- B. the slot matrix of the sum on the sibling supports (prime 10007) --")
    for row in check_sum_slots(10007):
        print("   %-6s support %4d, slots %5d, rank %4d, kernel %d" % row)
        ok = ok and row[4] == 0
    print()
    print("-- C. the ranks of the card --")
    for row in check_ranks():
        print("   prime %-8d rank(A) = %d, rank[A|b] = %d, b outside: %s" % row)
        ok = ok and row[1] == 2316 and row[2] == 2317 and row[3]
    d884, supports, everything, nrh = pool_size()
    print("   the pool exact_rhs_space.py reduces against: %d d884 rows, %d" % (
        d884, supports))
    print("   supports.json rows, %d in all (%d right-hand-side rows in the system)" % (
        everything, nrh))
    q = json.loads((CARD / "elimination" / "quotient_space_f101.json").read_text())
    print("   quotient_space_f101.json: rank_free = %d, rhs_rank = %d, relation_dim = %d" % (
        q["rank_free"], q["rhs_rank"], q["relation_dim"]))
    ok = ok and q["rhs_rank"] == 0 and q["relation_dim"] == 122
    print()
    print("VERDICT: %s" % ("PASS" if ok else "FAIL"))
    print("(%.0fs)" % (time.time() - t0))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
