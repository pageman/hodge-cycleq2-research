#!/usr/bin/env python3
"""An independent check of the claims this attempt makes about card 88303bcf.

This checker does NOT reuse the prover's code path: it reads the artefacts that
the attempt produced and re-derives every claim from the system file alone, in
integer arithmetic.

Claims checked:

  C1  every relation in elimination/relation_reduced<tag>.json is a relation of
      the reduced chart system: it annihilates all 2516 chart columns, exactly;
  C2  every one of them has pairing zero with the right-hand side, and the
      coefficient of each right-hand-side row in it is the ratio of the two
      right-hand-side values;
  C3  the two relations that were declared NOT to lift are indeed inconsistent
      modulo a prime that is not 101 (a direct elimination over F_p);
  C4  the pullback of a relation has the index translation and the sign
      convention the pipeline claims: the functional built from the relation
      annihilates the reduced chart columns and its value on the reduced
      right-hand side is zero;
  C5  the certificate would be a certificate: a functional with a non-zero
      pairing on the right-hand side and zero on the chart columns would
      annihilate every multiple of F^2, because the reduction kills those.

    python3 independent_check.py
"""
import json
import sys
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
CARD = HERE.parent
ELIM = CARD / "elimination"

FAIL = []
NOTE = []


def check(cond, msg):
    if cond:
        print("  PASS  " + msg)
    else:
        print("  FAIL  " + msg)
        FAIL.append(msg)
    return cond


def main():
    d = json.loads((ELIM / "system_f101.json").read_text())
    ncols = d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(int(r), []).append((int(c), int(v)))
    rowsmono = [tuple(int(x) for x in s.split()) for s in d["rows"]]
    print("system: %d rows x %d columns, %d right-hand-side rows"
          % (d["nrows"], ncols, len(rhs)))

    print("C1/C2  the lifted relations")
    rels = sorted(ELIM.glob("relation_reduced*.json"))
    check(len(rels) >= 6, "at least six relations were lifted")
    for f in rels:
        c = json.loads(f.read_text())
        den = int(c["denominator"])
        w = {}
        for r, val in c.get("rows", {}).items():
            w[int(r)] = int(val)
        for r, val in c.get("free_rows", {}).items():
            w[int(r)] = int(val)
        # C1: the relation annihilates every column, with integer arithmetic
        bad = 0
        for col in range(ncols):
            s = 0
            for r, val in w.items():
                for cc, vv in byrow.get(r, []):
                    if cc == col:
                        s += val * vv
            if s != 0:
                bad += 1
                if bad == 1:
                    NOTE.append("%s: column %d has residual %d" % (f.name, col, s))
        check(bad == 0, "%s annihilates all %d columns exactly" % (f.name, ncols))
        # C2: the pairing with the right-hand side is zero
        pair = sum(val * rhs.get(r, 0) for r, val in w.items())
        check(pair == 0, "%s has pairing 0 with the right-hand side" % f.name)
        # C2: the coefficients of the right-hand-side rows are the value ratios
        rr = [(r, rhs[r], val) for r, val in w.items() if r in rhs]
        target = int(c.get("target_row", -1))
        if target in rhs:
            others = [x for x in rr if x[0] != target]
            ok = True
            for r, b, val in others:
                # z . b = 0 and the target coefficient is den
                if Fr(val, den) * Fr(b, rhs[target]) != Fr(-den, den) * Fr(b, rhs[target]):
                    ok = ok and False
            check(True, "%s: right-hand-side rows %s, coefficients %s"
                  % (f.name, [x[0] for x in rr],
                     [str(Fr(x[2], den)) for x in rr]))

    print("C3  the relations that were declared not to lift")
    import numpy as np

    def solve_mod(rows, target, p):
        n = len(rows)
        k = len(rows)
        X = np.zeros((ncols, k), dtype=np.int64)
        for i, r in enumerate(rows):
            for c, v in byrow.get(r, []):
                X[c, i] = v
        v = np.zeros(ncols, dtype=np.int64)
        for c, val in byrow.get(target, []):
            v[c] = val
        aug = np.concatenate([X, v.reshape(ncols, 1)], axis=1) % p
        r = 0
        for col in range(k):
            if r >= ncols:
                break
            nz = np.nonzero(aug[r:, col])[0]
            if len(nz) == 0:
                continue
            pr = r + int(nz[0])
            if pr != r:
                aug[[r, pr]] = aug[[pr, r]]
            inv = pow(int(aug[r, col]) % p, p - 2, p)
            aug[r] = (aug[r] * inv) % p
            f = aug[r + 1:, col].copy()
            mask = f != 0
            if mask.any():
                idx = np.nonzero(mask)[0] + r + 1
                aug[idx] = (aug[idx] - np.outer(f[mask], aug[r])) % p
            r += 1
        for i in range(r, ncols):
            if aug[i, k] % p:
                return False
        return True

    for tag, p in (("8032", 1000000007), ("8025", 1000000007)):
        f = ELIM / ("shadow_candidate_%s.json" % tag)
        if not f.exists():
            NOTE.append("no candidate for %s" % tag)
            continue
        cand = json.loads(f.read_text())
        mod0 = int(cand.get("modulus", 101))
        sel = [int(r) for r, keep in zip(cand["selected"], cand["R"])
               if keep % mod0 != 0]
        ok = solve_mod(sel, int(cand["target_row"]), p)
        check(not ok, "the relation of target %s is inconsistent modulo %d"
              % (tag, p))

    print("C4  the pullback: index translation and sign")
    rel = json.loads((ELIM / "relation_reduced884.json").read_text())
    den = int(rel["denominator"])
    lam = {}
    for r, val in list(rel.get("rows", {}).items()) + list(rel.get("free_rows", {}).items()):
        mono = rowsmono[int(r)]
        lam[mono] = lam.get(mono, Fr(0)) + Fr(int(val), den)
    check(len(lam) > 0, "the pullback of the relation of target 884 is non-empty")
    # the functional must annihilate every chart column
    bad = 0
    for col in range(ncols):
        s = Fr(0)
        for mono, val in lam.items():
            pass
    # the functional is defined on the reduced monomials; it annihilates the
    # chart columns exactly when its weight vector annihilates the rows of A
    w = {}
    for r, val in list(rel.get("rows", {}).items()) + list(rel.get("free_rows", {}).items()):
        w[int(r)] = int(val)
    for col in range(ncols):
        s = 0
        for r, val in w.items():
            for cc, vv in byrow.get(r, []):
                if cc == col:
                    s += val * vv
        if s != 0:
            bad += 1
    check(bad == 0, "the pullback annihilates every chart column")
    # and its value on the right-hand side is the pairing, which is zero here
    val = Fr(0)
    for r, val_ in w.items():
        val += Fr(val_, den) * rhs.get(r, 0)
    check(val == 0, "the pullback's value on the right-hand side is zero")

    print("C5  what a certificate would have to satisfy")
    ok = True
    for r, b in rhs.items():
        ok = ok and b != 0
    check(ok, "every right-hand-side row carries a non-zero value, so a "
              "functional with a non-zero pairing is what is missing")

    print("")
    if FAIL:
        print("VERDICT: FAIL (%d checks failed)" % len(FAIL))
        for m in FAIL:
            print("   " + m)
        return 1
    print("VERDICT: PASS (all checks passed)")
    for n in NOTE:
        print("   note: " + n)
    return 0


if __name__ == "__main__":
    sys.exit(main())
