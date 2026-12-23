#!/usr/bin/env python3
"""Faithfulness check of the Lean packaging of card cbdcdbc9.

Parses lean/Sol_X2Sixth.lean and compares EVERY generated data table against
an independent computation from the Lean definitions in
/workspace/leanenv/Definitions/:

  def rows                        -- the 715 certificate rows vs certificate.json
  def expF / expS / expSrc        -- vs the platform's F, S, sparseSource
  lemma contrib0_f2Exp_K   (715)  -- vs contrib0 (F^2) r
  lemma contrib_hExp_i_K   (5*715) -- vs contrib (N^2 S) r i
  lemma contrib_h2ExpJ_i_K (5*715) -- vs contrib ((N S) (d_{j+1} F)) r 0
  lemma contrib0_cExpJ_K   (5*715) -- vs contrib0 C_j r

All arithmetic is exact rational (fractions.Fraction); no floating point.
"""
import json
import re
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

CARD = Path("/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9")
NV = 6
T0 = time.time()
RESULTS = []
SUP1 = chr(0x207b) + chr(0xb9)          # the Lean unicode superscript "inverse"


def log(*a):
    print("[%7.1fs]" % (time.time() - T0), *a, flush=True)


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok), detail))
    log(("PASS  " if ok else "FAIL  ") + name + ((" :: " + detail) if detail else ""))
    return bool(ok)


# ------------------------------------------------------------------ Lean numerals
def strip_outer(t):
    t = t.strip()
    while len(t) > 1 and t[0] == "(" and t[-1] == ")":
        depth = 0
        ok = True
        for i, ch in enumerate(t):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i != len(t) - 1:
                    ok = False
                    break
        if not ok:
            break
        t = t[1:-1].strip()
    return t


def split_top(t, op):
    parts, depth, cur = [], 0, ""
    for ch in t:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == op and depth == 0:
            parts.append(cur)
            cur = ""
        else:
            cur += ch
    parts.append(cur)
    return [p.strip() for p in parts]


def eval_num(t):
    """'(1 / 2 : C)' -> 1/2 ; '((3 : N) : C)' -> 3 ; '2^-1 : C' -> 1/2."""
    t = strip_outer(t)
    if ":" in t:
        depth = 0
        for i, ch in enumerate(t):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            elif ch == ":" and depth == 0:
                t = t[:i].strip()
                break
        t = strip_outer(t)
    t = t.strip()
    if SUP1 in t:
        base = t.replace(SUP1, "").strip()
        return Fr(1, int(base))
    if "/" in t:
        a, b = t.split("/")
        return Fr(int(a.strip()), int(b.strip()))
    return Fr(int(t))


def eval_coeff(t):
    """A product of typed numerals, e.g. '((1/2 : C) * (1 : N)) * (1 : C)'."""
    t = strip_outer(t)
    if not t:
        return Fr(0)
    parts = split_top(t, "*")
    if len(parts) == 1:
        return eval_num(parts[0])
    out = Fr(1)
    for p in parts:
        out *= eval_coeff(p)
    return out


# --------------------------------------------------- my own polynomial algebra
def padd(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}


def pmul(a, b):
    out = {}
    for m, c in a.items():
        for n, d in b.items():
            k = tuple(m[i] + n[i] for i in range(NV))
            out[k] = out.get(k, 0) + c * d
    return {k: v for k, v in out.items() if v}


def pderiv(p, i):
    out = {}
    for m, c in p.items():
        if m[i] == 0:
            continue
        mm = list(m)
        mm[i] -= 1
        mm = tuple(mm)
        out[mm] = out.get(mm, 0) + c * m[i]
    return {k: v for k, v in out.items() if v}


def lean_F():
    F = {}

    def put(e, c):
        F[e] = F.get(e, Fr(0)) + c

    put((6, 0, 0, 0, 0, 0), Fr(1))
    put((3, 1, 0, 1, 1, 0), Fr(1, 2))
    put((1, 0, 3, 1, 0, 1), Fr(1, 2))
    put((0, 6, 0, 0, 0, 0), Fr(1))
    put((0, 3, 1, 0, 1, 1), Fr(1, 2))
    put((0, 0, 6, 0, 0, 0), Fr(1))
    put((0, 0, 0, 6, 0, 0), Fr(1))
    put((0, 0, 0, 0, 6, 0), Fr(1))
    put((0, 0, 0, 0, 0, 6), Fr(1))
    return {k: v for k, v in F.items() if v}


def le(e, r):
    return all(e[i] <= r[i] for i in range(NV))


def contrib0(L, r):
    """Lean contrib0: (r-e, c) for each (e,c) in the monomial LIST L with e <= r."""
    return [(tuple(r[i] - e[i] for i in range(NV)), c) for (e, c) in L if le(e, r)]


def contrib(L, r, i):
    """Lean contrib: (shift_i (r-e), (r_i - e_i) + 1, c) for each (e,c) with e <= r."""
    out = []
    for (e, c) in L:
        if le(e, r):
            m = list(r[k] - e[k] for k in range(NV))
            m[i] += 1
            out.append((tuple(m), (r[i] - e[i]) + 1, c))
    return out


# ------------------------------------------------------------------- parsing
def parse_block(text, opener):
    i = text.index(opener)
    j = text.index("[", i)
    depth = 0
    for k in range(j, len(text)):
        if text[k] == "[":
            depth += 1
        elif text[k] == "]":
            depth -= 1
            if depth == 0:
                return text[j + 1:k]
    raise ValueError("unterminated block")


def parse_entries(block, triple):
    """Parse a Lean list literal of (S6, c) or (S6, nat, c) entries."""
    out = []
    pat = (r"\(S6\.mk (\d+) (\d+) (\d+) (\d+) (\d+) (\d+), "
           + (r"(\d+), " if triple else ""))
    pos = 0
    while True:
        m = re.search(pat, block[pos:])
        if not m:
            break
        exp = tuple(int(m.group(i)) for i in range(1, 7))
        mult = int(m.group(7)) if triple else None
        start = pos + m.end()
        depth = 0
        k = start
        while True:
            if block[k] == "(":
                depth += 1
            elif block[k] == ")":
                depth -= 1
            k += 1
            if depth == 0:
                break
        coeff = eval_coeff(block[start:k])          # includes the outer parentheses
        if triple:
            out.append((exp, mult, coeff))
        else:
            out.append((exp, coeff))
        pos = k
    return out


def main():
    text = (CARD / "lean" / "Sol_X2Sixth.lean").read_text()
    cert = json.loads((CARD / "elimination" / "certificate.json").read_text())

    # ---- 1. the certificate table ------------------------------------------
    lrows = parse_entries(parse_block(text, "def rows : List (S6 × ℂ) :="), False)
    cexps = [tuple(int(x) for x in cert["rows"][str(i)][0]) for i in range(len(cert["rows"]))]
    csc = [int(cert["rows"][str(i)][1]) for i in range(len(cert["rows"]))]
    check("LEAN-ROWS-COUNT: the Lean table has as many rows as the certificate",
          len(lrows) == len(cexps), "lean %d, certificate %d" % (len(lrows), len(cexps)))
    check("LEAN-ROWS-EXPONENTS: Lean exponents = certificate exponents, in order",
          [e for e, _ in lrows] == cexps,
          "first mismatch at %s" % next((i for i, (a, b) in
                                        enumerate(zip([e for e, _ in lrows], cexps))
                                        if a != b), None))
    check("LEAN-ROWS-WEIGHTS-EXACT: the Lean weight is exactly 2 x the certificate "
          "scaled weight (so psi_lean = 2 x denominator x psi_certificate)",
          all(int(c) == 2 * b for (_, c), b in zip(lrows, csc)),
          "first row: lean %s, certificate %s" % (lrows[0][1], csc[0]))
    den = Fr(cert["denominator"])
    w = {e: Fr(c) for (e, c) in lrows}                 # the Lean's own psi weights

    # ---- 2. expF / expS / expSrc -------------------------------------------
    expF = parse_entries(parse_block(text, "def expF : List (S6 × ℂ) :="), False)
    expS = parse_entries(parse_block(text, "def expS : List (S6 × ℂ) :="), False)
    expSrc = parse_entries(parse_block(text, "def expSrc : List (S6 × ℂ) :="), False)
    check("LEAN-EXPF: the Lean's F equals the platform's F",
          dict(expF) == lean_F(), "%d monomials" % len(expF))
    check("LEAN-EXPS: the Lean's S is X2^6",
          dict(expS) == {(0, 0, 6, 0, 0, 0): Fr(1)}, str(expS))
    check("LEAN-EXPSRC: the Lean's sparseSource equals the platform's",
          dict(expSrc) == {(6, 2, 3, 2, 2, 1): Fr(-9), (1, 2, 6, 3, 2, 2): Fr(1, 2)},
          str(expSrc))

    # ---- 3. the monomial lists, built exactly as the Lean does ---------------
    def mlmul(L, M):
        return [(tuple(n[i] + s[i] for i in range(NV)), c * d)
                for (n, c) in L for (s, d) in M]

    def mlpderiv(L, i):
        return [(tuple(r[k] - (1 if k == i else 0) for k in range(NV)), c * r[i])
                for (r, c) in L if r[i] != 0]

    expF_L = [(e, c) for e, c in expF]
    nExp_L = mlpderiv(expF_L, 0)
    expS_L = [(e, c) for e, c in expS]
    hExp_L = mlmul(mlmul(nExp_L, nExp_L), expS_L)
    h2Exp_L = {j: mlmul(mlmul(nExp_L, expS_L), mlpderiv(expF_L, j + 1)) for j in range(5)}
    brA_L = mlmul(expS_L, mlpderiv(nExp_L, 0)) + mlmul(nExp_L, mlpderiv(expS_L, 0))
    brB_L = {j: mlmul(expS_L, mlpderiv(nExp_L, j + 1)) + mlmul(nExp_L, mlpderiv(expS_L, j + 1))
             for j in range(5)}
    cExp_L = {j: mlmul(mlpderiv(expF_L, j + 1), brA_L)
              + [(e, -c) for (e, c) in mlmul(nExp_L, brB_L[j])] for j in range(5)}
    f2Exp_L = mlmul(expF_L, expF_L)
    log("monomial lists: hExp %d, h2Exp %d, cExp %d, f2Exp %d"
        % (len(hExp_L), len(h2Exp_L[0]), len(cExp_L[0]), len(f2Exp_L)))
    rows = [e for e, _ in lrows]

    def compare(name, lemmas):
        bad = [(i, p, m) for (i, p, m) in lemmas if p != m]
        check(name, not bad,
              ("%d of %d lemmas differ; first: parsed %s vs mine %s"
               % (len(bad), len(lemmas), bad[0][1], bad[0][2])) if bad
              else "%d lemmas match exactly (same order, same values)" % len(lemmas))
        return not bad

    # ---- 4. every generated contribution lemma ------------------------------
    lemmas = []
    for m in re.finditer(r"lemma contrib0_f2Exp_(\d+) : contrib0 f2Exp "
                         r"\(S6\.mk (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)\) = "
                         r"(\[.*?\]) := by rfl", text, re.S):
        idx = int(m.group(1))
        lemmas.append((idx, parse_entries(m.group(8), False),
                       contrib0(f2Exp_L, rows[idx])))
    check("LEAN-CONTRIB-F2-PRESENT: all 715 contrib0_f2Exp lemmas were found",
          len(lemmas) == 715, "%d found" % len(lemmas))
    compare("LEAN-CONTRIB-F2: every contrib0_f2Exp list equals my contrib0 (F^2) r", lemmas)

    for i in range(1, 6):
        lemmas = []
        for m in re.finditer(r"lemma contrib_hExp_%d_(\d+) : contrib hExp "
                             r"\(S6\.mk (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)\) %d = "
                             r"(\[.*?\]) := by rfl" % (i, i), text, re.S):
            idx = int(m.group(1))
            lemmas.append((idx, parse_entries(m.group(8), True),
                           contrib(hExp_L, rows[idx], i)))
        compare("LEAN-CONTRIB-HEXP-%d: every contrib_hExp_%d list equals my "
                "contrib (N^2 S) r %d" % (i, i, i), lemmas)

    for j in range(5):
        lemmas = []
        for m in re.finditer(r"lemma contrib_h2Exp%d_0_(\d+) : contrib \(h2Exp %d\) "
                             r"\(S6\.mk (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)\) 0 = "
                             r"(\[.*?\]) := by rfl" % (j, j), text, re.S):
            idx = int(m.group(1))
            lemmas.append((idx, parse_entries(m.group(8), True),
                           contrib(h2Exp_L[j], rows[idx], 0)))
        compare("LEAN-CONTRIB-H2EXP-%d: every contrib_h2Exp%d_0 list equals my "
                "contrib ((N S) (d_%d F)) r 0" % (j, j, j + 1), lemmas)

    for j in range(5):
        lemmas = []
        for m in re.finditer(r"lemma contrib0_cExp%d_(\d+) : contrib0 \(cExp %d\) "
                             r"\(S6\.mk (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)\) = "
                             r"(\[.*?\]) := by rfl" % (j, j), text, re.S):
            idx = int(m.group(1))
            lemmas.append((idx, parse_entries(m.group(8), False),
                           contrib0(cExp_L[j], rows[idx])))
        compare("LEAN-CONTRIB-CEXP-%d: every contrib0_cExp%d list equals my "
                "contrib0 C_%d r" % (j, j, j), lemmas)

    # ---- 5. the descent identity, read off the Lean's own lists --------------
    acc = {}
    for (e, cw) in lrows:
        for (t, c) in contrib0(f2Exp_L, e):
            acc[t] = acc.get(t, Fr(0)) + cw * c
    bad = [(t, s) for t, s in acc.items() if s != 0]
    wrongdeg = [t for t in acc if sum(t) != 16]
    check("LEAN-DESCENT-IDENTITY: the Lean's own lists cancel exactly for every "
          "degree-16 monomial", not bad and not wrongdeg,
          ("%d bad: %s" % (len(bad), bad[:2])) if bad else
          ("%d coupling monomials, exact zeros%s"
           % (len(acc), "" if not wrongdeg else "; %d of wrong degree" % len(wrongdeg))))

    # ---- 6. the chart identity, read off the Lean's own lists ----------------
    bad = []
    for j in range(5):
        for idx, (e, cw) in enumerate(lrows):
            s = Fr(0)
            for (m, mult, c) in contrib(hExp_L, e, j + 1):
                s += cw * mult * c * w.get(m, Fr(0))
            for (m, mult, c) in contrib(h2Exp_L[j], e, 0):
                s -= cw * mult * c * w.get(m, Fr(0))
            for (m, c) in contrib0(cExp_L[j], e):
                s += cw * c * w.get(m, Fr(0))
            if s != 0:
                bad.append((j, idx, s))
    check("LEAN-CHART-IDENTITY: the Lean's own lists cancel exactly for every "
          "certificate row and every slot", not bad,
          ("%d bad: %s" % (len(bad), bad[:2])) if bad else "5 x 715 rows, exact zeros")

    npass = sum(1 for _, ok, _ in RESULTS if ok)
    log("=" * 70)
    log("SUMMARY: %d checks, %d passed, %d failed"
        % (len(RESULTS), npass, len(RESULTS) - npass))
    for name, ok, detail in RESULTS:
        if not ok:
            log("   FAILED: %s :: %s" % (name, detail))
    return 0 if npass == len(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
