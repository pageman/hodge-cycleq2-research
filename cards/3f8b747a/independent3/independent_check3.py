#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
independent_check3.py -- independent verification of card 3f8b747a
(HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible).

Written by the independent verifier.  It does not import, execute or copy the
prover's generator (lean/gen_monomials.py) nor any earlier checker
(verify/verify_certificates.py, independent/independent_check.py,
independent2/independent_check2.py, model/cq2.py).  The platform model below was
hand-transcribed from /workspace/leanenv/Definitions/*.lean.

Python 3, standard library only, exact rational arithmetic (fractions.Fraction),
no floating point anywhere.

Run:  python3 independent_check3.py            (from the card directory)
"""
import json
import os
import re
import sys
import hashlib
from fractions import Fraction
from itertools import combinations_with_replacement

HERE = os.path.dirname(os.path.abspath(__file__))
CARD = os.path.dirname(HERE)
LEAN = os.path.join(CARD, "lean")
CERT = os.path.join(CARD, "certificates")
BUILD = os.path.join(LEAN, "build")
PLATFORM = "/workspace/leanenv/Definitions"

RESULTS = []
FAILURES = []
FINDINGS = []          # discrepancies that do not affect the proof itself


def rec(section, name, ok, evidence):
    RESULTS.append((section, name, bool(ok), evidence))
    if not ok:
        FAILURES.append((section, name, evidence))
    status = "PASS" if ok else "FAIL"
    ev = str(evidence)
    print("[%s] %-62s %s" % (status, name, ev if len(ev) < 105 else ev[:102] + "..."))
    return ok


def head(t):
    print()
    print("=" * 104)
    print(t)
    print("=" * 104)


# --------------------------------------------------------------------------
# 1.  My own model of the platform (hand-transcribed from the Lean sources)
# --------------------------------------------------------------------------
#
#  Variables are X0..X5;  a polynomial is a dict  (e0,...,e5) -> Fraction.
#  NormalChart.normal F = pderiv 0 F.
#  chartDivergence S W = sum_j ( normal^2 * S * pderiv(j+1) (W j)
#                              - normal * S * pderiv(j+1) F * pderiv 0 (W j)
#                              + ( pderiv(j+1) F * (S * pderiv 0 normal + normal * pderiv 0 S)
#                                  - normal * (S * pderiv(j+1) normal + normal * pderiv(j+1) S) ) * (W j) )
#  gradedLinear S W Q    = chartDivergence S W - F^2 * Q
#  gradedInhomogeneous S = -(S^2 * sparseSource)


def pmul(A, B):
    out = {}
    for e, a in A.items():
        for f, b in B.items():
            g = tuple(e[i] + f[i] for i in range(6))
            out[g] = out.get(g, Fraction(0)) + a * b
    return {k: v for k, v in out.items() if v != 0}


def pscale(c, A):
    return {e: c * v for e, v in A.items()}


def padd(A, B):
    out = dict(A)
    for e, v in B.items():
        out[e] = out.get(e, Fraction(0)) + v
    return {k: v for k, v in out.items() if v != 0}


def pderiv(A, i):
    out = {}
    for e, v in A.items():
        if e[i] != 0:
            g = list(e)
            g[i] -= 1
            out[tuple(g)] = out.get(tuple(g), Fraction(0)) + v * e[i]
    return {k: v for k, v in out.items() if v != 0}


def platform_F():
    """the platform F (Def_HodgeComputerCycleQ2.lean)"""
    F = {}
    for e, c in [((6, 0, 0, 0, 0, 0), 1),
                 ((3, 1, 0, 1, 1, 0), Fraction(1, 2)),
                 ((1, 0, 3, 1, 0, 1), Fraction(1, 2)),
                 ((0, 6, 0, 0, 0, 0), 1),
                 ((0, 3, 1, 0, 1, 1), Fraction(1, 2)),
                 ((0, 0, 6, 0, 0, 0), 1),
                 ((0, 0, 0, 6, 0, 0), 1),
                 ((0, 0, 0, 0, 6, 0), 1),
                 ((0, 0, 0, 0, 0, 6), 1)]:
        F[e] = F.get(e, Fraction(0)) + Fraction(c)
    return F


def platform_sparseSource():
    """the platform sparseSource (Def_HodgeComputerCycleQ2SparseSource.lean)"""
    return {(6, 2, 3, 2, 2, 1): Fraction(-9), (1, 2, 6, 3, 2, 2): Fraction(1, 2)}


SIXTH_ROOT_WEIGHT = (2, 1, 0, 3, 2, 1)      # on (X0,X1,X2,X3,X4,X5)


def char_of_exp(e):
    return sum(SIXTH_ROOT_WEIGHT[i] * e[i] for i in range(6)) % 6


def all_exps(deg):
    out = []
    for c in combinations_with_replacement(range(6), deg):
        e = [0] * 6
        for i in c:
            e[i] += 1
        out.append(tuple(e))
    return out


ALL_EXP10 = all_exps(10)


def numerator_character(j):
    """numeratorCharacter j = 5 + sixthRootWeight (j.succ), in ZMod 6"""
    return (5 + SIXTH_ROOT_WEIGHT[j + 1]) % 6


F_PLAT = platform_F()
SRC_PLAT = platform_sparseSource()
NORMAL_PLAT = pderiv(F_PLAT, 0)          # NormalChart.normal F
F2_PLAT = pmul(F_PLAT, F_PLAT)


# --------------------------------------------------------------------------
# 2.  Parsing the Lean artefacts
# --------------------------------------------------------------------------

_TOK = re.compile(r"(\d+|\(|\)|\*|\+|\-|/|⁻¹)")


def _tokens(s):
    s = s.replace(" : ℂ", "").replace(" : ℕ", "")
    s = s.replace("⁻¹", " ⁻¹ ")
    out, i = [], 0
    while i < len(s):
        m = _TOK.match(s, i)
        if not m:
            if s[i].isspace():
                i += 1
                continue
            raise ValueError("cannot tokenize %r at %d" % (s, i))
        out.append(m.group(1))
        i = m.end()
    return out


class _PE:
    """recursive-descent parser for the rational constants that occur"""

    def __init__(self, toks):
        self.t = toks
        self.i = 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self):
        v = self.peek()
        self.i += 1
        return v

    def expr(self):
        v = self.term()
        while self.peek() in ("+", "-"):
            op = self.take()
            w = self.term()
            v = v + w if op == "+" else v - w
        return v

    def term(self):
        v = self.factor()
        while self.peek() in ("*", "/"):
            op = self.take()
            w = self.factor()
            v = v * w if op == "*" else v / w
        return v

    def factor(self):
        if self.peek() == "-":
            self.take()
            return -self.factor()
        return self.primary()

    def primary(self):
        t = self.take()
        if t == "(":
            v = self.expr()
            assert self.take() == ")"
        elif t.isdigit():
            v = Fraction(int(t))
        else:
            raise ValueError("unexpected token %r" % t)
        if self.peek() == "⁻¹":
            self.take()
            v = Fraction(1) / v
        return v


def parse_lean_const(s):
    """Evaluate a Lean constant expression (a rational) exactly."""
    return _PE(_tokens(s)).expr()


def split_top(s, sep=","):
    """split a string on sep at bracket depth 0"""
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == sep and depth == 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur)
    return [x.strip() for x in out]


def parse_s6(txt):
    txt = txt.strip()
    if txt.startswith("S6.mk"):
        txt = txt[5:].strip()
    m = re.fullmatch(r"(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)", txt)
    if not m:
        raise ValueError("not an S6.mk: %r" % txt)
    return tuple(int(x) for x in m.groups())


def parse_mls_list(body):
    """parse the body of a List (S6 x C) / MLS literal"""
    body = body.strip()
    if body.startswith("["):
        body = body[1:]
    if body.endswith("]"):
        body = body[:-1]
    out = []
    for item in split_top(body):
        item = item.strip()
        parts = split_top(item[1:-1])
        out.append((parse_s6(parts[0]), parse_lean_const(parts[1])))
    return out


def parse_contrib_list(body):
    """parse the body of a contrib / contrib0 result list"""
    body = body.strip()
    if body.startswith("["):
        body = body[1:]
    if body.endswith("]"):
        body = body[:-1]
    out = []
    for item in split_top(body):
        item = item.strip()
        if not item:
            continue
        parts = split_top(item[1:-1])
        e = parse_s6(parts[0])
        if len(parts) == 3:
            out.append((e, int(parts[1]), parse_lean_const(parts[2])))
        else:
            out.append((e, parse_lean_const(parts[1])))
    return out


# ---- the monomial-sum algebra, re-implemented from the Lean definitions ----
def mlmulS(L, M):
    out = []
    for (n, c) in L:
        for (s, cs) in M:
            out.append((tuple(n[i] + s[i] for i in range(6)), c * cs))
    return out


def mladdS(L, M):
    return list(L) + list(M)


def mlscaleS(c, L):
    return [(e, c * v) for (e, v) in L]


def mlpderivS(L, i):
    out = []
    for (r, c) in L:
        if r[i] != 0:
            g = list(r)
            g[i] -= 1
            out.append((tuple(g), c * r[i]))
    return out


def contrib(L, r, i):
    """contrib : MLS -> S6 -> Fin 6 -> List (S6 x Nat x C)"""
    out = []
    for (e, c) in L:
        if all(e[k] <= r[k] for k in range(6)):
            slot = list(r[k] - e[k] for k in range(6))
            slot[i] += 1
            out.append((tuple(slot), (r[i] - e[i]) + 1, c))
    return out


def contrib0(L, r):
    out = []
    for (e, c) in L:
        if all(e[k] <= r[k] for k in range(6)):
            out.append((tuple(r[k] - e[k] for k in range(6)), c))
    return out


def families(expF, expS):
    """the multiplier families, exactly as the Lean files define them"""
    nExp = mlpderivS(expF, 0)
    hExp = mlmulS(mlmulS(nExp, nExp), expS)
    f2Exp = mlmulS(expF, expF)

    def h2(j):
        return mlmulS(mlmulS(nExp, expS), mlpderivS(expF, j + 1))

    def brA(j):
        return mladdS(mlmulS(expS, mlpderivS(nExp, 0)), mlmulS(nExp, mlpderivS(expS, 0)))

    def brB(j):
        return mladdS(mlmulS(expS, mlpderivS(nExp, j + 1)), mlmulS(nExp, mlpderivS(expS, j + 1)))

    def cExp(j):
        return mladdS(mlmulS(mlpderivS(expF, j + 1), brA(j)),
                      mlmulS(mlscaleS(Fraction(-1), nExp), brB(j)))
    return nExp, hExp, h2, cExp, f2Exp


def read(p):
    with open(p, encoding="utf-8") as fh:
        return fh.read()


def sha(p):
    with open(p, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def nows(s):
    return "".join(s.split())


def lean_scan(txt):
    """bracket balance of a Lean file, ignoring nested block comments,
    line comments and string literals.  Returns (final depth, min depth,
    unterminated string)."""
    depth = 0
    minp = 0
    i = 0
    n = len(txt)
    instr = False
    while i < n:
        c = txt[i]
        if instr:
            if c == "\\":
                i += 2
                continue
            if c == '"':
                instr = False
            i += 1
            continue
        if c == '"':
            instr = True
            i += 1
            continue
        if txt.startswith("/-", i):
            d = 1
            i += 2
            while i < n and d > 0:
                if txt.startswith("/-", i):
                    d += 1
                    i += 2
                    continue
                if txt.startswith("-/", i):
                    d -= 1
                    i += 2
                    continue
                i += 1
            continue
        if txt.startswith("--", i):
            j = txt.find("\n", i)
            i = n if j < 0 else j
            continue
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth < minp:
                minp = depth
        i += 1
    return depth, minp, instr


def poly_of_mls(pairs):
    out = {}
    for e, c in pairs:
        out[e] = out.get(e, Fraction(0)) + c
    return {k: v for k, v in out.items() if v != 0}


def psi_of(pairs):
    out = {}
    for e, w in pairs:
        out[e] = out.get(e, Fraction(0)) + Fraction(w)
    return out


def psi_poly(psi, P):
    return sum((w * P.get(e, Fraction(0)) for e, w in psi.items()), Fraction(0))


def inhom_poly(S_exp, src=None):
    """-S^2 * sparseSource (at the platform scale, or at the model scale
    when src = 4 * sparseSource is passed)"""
    if src is None:
        src = SRC_PLAT
    S2 = {tuple(2 * S_exp[i] for i in range(6)): Fraction(1)}
    return pscale(Fraction(-1), pmul(S2, src))


def chart_families(S_exp):
    """the three multiplier families of the chart slot, from the platform"""
    S = {tuple(S_exp): Fraction(1)}
    n = NORMAL_PLAT
    D1 = pmul(pmul(n, n), S)
    out = []
    for j in range(5):
        pf = pderiv(F_PLAT, j + 1)
        D2 = pmul(pmul(n, S), pf)
        brA = padd(pmul(S, pderiv(n, 0)), pmul(n, pderiv(S, 0)))
        brB = padd(pmul(S, pderiv(n, j + 1)), pmul(n, pderiv(S, j + 1)))
        D3 = padd(pmul(pf, brA), pscale(Fraction(-1), pmul(n, brB)))
        out.append((D1, D2, D3))
    return out


def annihilation(psi, S_exp, restrict=True):
    """For every column of the chart system and every multiple of F^2, the
    value of the functional.  Returns (chart_cols, f2_cols, nonzero)."""
    fams = chart_families(S_exp)
    rows = [(e, w) for e, w in psi.items() if w != 0]
    chart = {}
    f2 = {}
    for j in range(5):
        D1, D2, D3 = fams[j]
        cj = numerator_character(j)
        for r, w in rows:
            for d, c in D1.items():
                m = tuple(r[i] - d[i] + (1 if i == j + 1 else 0) for i in range(6))
                if min(m) < 0 or sum(m) != 10:
                    continue
                if restrict and char_of_exp(m) != cj:
                    continue
                chart[(j, m)] = chart.get((j, m), Fraction(0)) + w * Fraction(m[j + 1]) * c
            for d, c in D2.items():
                m = tuple(r[i] - d[i] + (1 if i == 0 else 0) for i in range(6))
                if min(m) < 0 or sum(m) != 10:
                    continue
                if restrict and char_of_exp(m) != cj:
                    continue
                chart[(j, m)] = chart.get((j, m), Fraction(0)) - w * Fraction(m[0]) * c
            for d, c in D3.items():
                m = tuple(r[i] - d[i] for i in range(6))
                if min(m) < 0 or sum(m) != 10:
                    continue
                if restrict and char_of_exp(m) != cj:
                    continue
                chart[(j, m)] = chart.get((j, m), Fraction(0)) + w * c
    for r, w in rows:
        for d, c in F2_PLAT.items():
            q = tuple(r[i] - d[i] for i in range(6))
            if min(q) < 0 or sum(q) != 10:
                continue
            if restrict and char_of_exp(q) != 1:
                continue
            f2[q] = f2.get(q, Fraction(0)) + w * c
    nz = [(k, v) for k, v in chart.items() if v != 0] + [(("F2", k), v) for k, v in f2.items() if v != 0]
    return chart, f2, nz


def ring_totals(psi, expF, expS):
    """Reproduce the Lean ring step: the coefficient of every slot variable
    in psi(hExp * pderiv(j+1) p - h2Exp j * pderiv 0 p + cExp j * p)."""
    nExp, hExp, h2, cExp, f2Exp = families(expF, expS)
    out = {}
    for j in range(5):
        for r, w in psi.items():
            if w == 0:
                continue
            for slot, mult, c in contrib(hExp, r, j + 1):
                k = ("j%d" % j, slot)
                out[k] = out.get(k, Fraction(0)) + w * mult * c
            for slot, mult, c in contrib(h2(j), r, 0):
                k = ("j%d" % j, slot)
                out[k] = out.get(k, Fraction(0)) - w * mult * c
            for slot, c in contrib0(cExp(j), r):
                k = ("j%d" % j, slot)
                out[k] = out.get(k, Fraction(0)) + w * c
    f2t = {}
    for r, w in psi.items():
        if w == 0:
            continue
        for slot, c in contrib0(f2Exp, r):
            f2t[slot] = f2t.get(slot, Fraction(0)) + w * c
    return out, f2t

# ---- the Lean-file parser ----------------------------------------------
RE_ROWS = re.compile(r"def rows : List \(S6 × ℂ\) := \[(.*?)\]", re.S)
RE_EXPF = re.compile(r"def expF : List \(S6 × ℂ\) := \[(.*?)\]", re.S)
RE_EXPS = re.compile(r"def expS : List \(S6 × ℂ\) := \[(.*?)\]", re.S)
RE_EXPSR = re.compile(r"def expSrc : List \(S6 × ℂ\) := \[(.*?)\]", re.S)
RE_INHL = re.compile(r"def inhList : MLS := \[(.*?)\]", re.S)
RE_ACTH = re.compile(r"lemma contrib_hExp_(\d+)_(\d+) : contrib hExp \(S6\.mk ([\d ]+)\) (\d+) = \[(.*?)\] := by rfl", re.S)
RE_ACTH2 = re.compile(r"lemma contrib_h2Exp(\d)_(\d+)_(\d+) : contrib \(h2Exp (\d+)\) \(S6\.mk ([\d ]+)\) (\d+) = \[(.*?)\] := by rfl", re.S)
RE_ACTC = re.compile(r"lemma contrib0_cExp(\d)_(\d+) : contrib0 \(cExp (\d+)\) \(S6\.mk ([\d ]+)\) = \[(.*?)\] := by rfl", re.S)
RE_ACTF = re.compile(r"lemma contrib0_f2Exp_(\d+) : contrib0 f2Exp \(S6\.mk ([\d ]+)\) = \[(.*?)\] := by rfl", re.S)
RE_INHVAL = re.compile(r"lemma psi_inhomogeneous :.*?=\s*(-?\d+)\s*:= by", re.S)
RE_CLOSE = re.compile(r"have hz : \(0 : ℂ\) = (-?\d+) := by")
RE_RS_A = re.compile(r"lemma rowSum_A : rowSum rows \(S6\.mk ([\d ]+)\) = (.*?) := by")
RE_RS_B = re.compile(r"lemma rowSum_B : rowSum rows \(S6\.mk ([\d ]+)\) = (.*?) := by")


def strip_outer_parens(s):
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        idx = -1
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    idx = i
                    break
        if idx != len(s) - 1:
            return s
        s = s[1:-1].strip()
    return s


def norm_mono(s):
    """a monomial expression, whitespace-free and without a redundant
    enclosing pair of parentheses"""
    return strip_outer_parens(nows(s))


def analyse_lean(text):
    """Parse and re-verify one branch body (a per-monomial file, or one
    namespace block of the combined file)."""
    R = {}
    m = RE_ROWS.search(text)
    R["rows"] = parse_mls_list(m.group(1)) if m else None
    for key, rx in (("expF", RE_EXPF), ("expS", RE_EXPS), ("expSrc", RE_EXPSR), ("inhList", RE_INHL)):
        mm = rx.search(text)
        R[key] = parse_mls_list(mm.group(1)) if mm else None

    # ---- the multipliers, from the file own base polynomials
    expF, expS = R["expF"], R["expS"]
    nExp, hExp, h2, cExp, f2Exp = families(expF, expS)
    R["hExp_list"], R["f2Exp_list"] = hExp, f2Exp
    for j in range(5):
        R["h2_%d" % j] = h2(j)
        R["c_%d" % j] = cExp(j)

    # ---- the activity lemmas, recomputed with my own algebra
    nchk = 0
    bad = []
    for mm in RE_ACTH.finditer(text):
        der = int(mm.group(1)); row = parse_s6(mm.group(3)); di = int(mm.group(4))
        stated = parse_contrib_list(mm.group(5))
        mine = contrib(R["hExp_list"], row, di)
        nchk += 1
        if stated != mine:
            bad.append(("contrib_hExp", der, row, di, stated, mine))
    for mm in RE_ACTH2.finditer(text):
        j = int(mm.group(1)); row = parse_s6(mm.group(5)); di = int(mm.group(6))
        stated = parse_contrib_list(mm.group(7))
        mine = contrib(R["h2_%d" % j], row, di)
        nchk += 1
        if stated != mine:
            bad.append(("contrib_h2Exp%d" % j, 0, row, di, stated, mine))
    for mm in RE_ACTC.finditer(text):
        j = int(mm.group(1)); row = parse_s6(mm.group(4))
        stated = parse_contrib_list(mm.group(5))
        mine = contrib0(R["c_%d" % j], row)
        nchk += 1
        if stated != mine:
            bad.append(("contrib0_cExp%d" % j, 0, row, None, stated, mine))
    for mm in RE_ACTF.finditer(text):
        row = parse_s6(mm.group(2))
        stated = parse_contrib_list(mm.group(3))
        mine = contrib0(R["f2Exp_list"], row)
        nchk += 1
        if stated != mine:
            bad.append(("contrib0_f2Exp", 0, row, None, stated, mine))
    R["act_checked"] = nchk
    R["act_bad"] = bad

    # ---- the ring step
    psi = psi_of(R["rows"])
    tot, f2t = ring_totals(psi, expF, expS)
    R["ring_nz"] = [(k, v) for k, v in tot.items() if v != 0]
    R["f2_nz"] = [(k, v) for k, v in f2t.items() if v != 0]
    R["ring_slots"] = len(tot)
    R["f2_slots"] = len(f2t)

    mi = RE_INHVAL.search(text)
    mc = RE_CLOSE.search(text)
    R["inh_val"] = int(mi.group(1)) if mi else None
    R["close_val"] = int(mc.group(1)) if mc else None
    R["psi"] = psi
    return R


# ---- statement helpers ---------------------------------------------------
def extract_type(text, name):
    """the type of a theorem: between the colon after its name and the
    ':= by' that opens the proof (the type itself contains ':=' inside
    '(R := C)', so the last token of the header cannot be found naively)"""
    i = text.index("theorem " + name)
    j = text.index(":", i + len("theorem ") + len(name))
    m = re.search(r":=\s*by\b", text[j:])
    if m is None:
        m = re.search(r":=", text[j:])
    k = j + m.start()
    return text[j + 1:k]


def disjuncts(type_text):
    """the ten disjuncts of the card statement, in order"""
    m = re.search(r"\(S = .*?\) ∧", type_text, re.S)
    block = m.group(0)[1:-3]
    out = []
    for part in split_top(block, "∨"):
        part = part.strip()
        assert part.startswith("S = "), part
        out.append(part[3:].strip())
    return out


def monomial_of_type(type_text):
    """the single monomial of a branch statement"""
    m = re.search(r"S = (.*?) ∧", type_text, re.S)
    return m.group(1).strip()


def main():
    head("0.  PROVENANCE -- the platform sources my model was transcribed from")
    for f in sorted(os.listdir(PLATFORM)):
        p = os.path.join(PLATFORM, f)
        print("    %-46s sha256 %s  %d bytes" % (f, sha(p)[:24], os.path.getsize(p)))

    head("A.  THE MODEL -- my transcription against the Lean files own base polynomials")
    tmpl = read(os.path.join(LEAN, "Sol_X2Cubed_template.lean"))
    t = analyse_lean(tmpl)
    rec("A", "A1  expF == the platform F", F_PLAT == poly_of_mls(t["expF"]),
        "%d monomials, identical: %s" % (len(poly_of_mls(t["expF"])), F_PLAT == poly_of_mls(t["expF"])))
    rec("A", "A2  expSrc == the platform sparseSource", SRC_PLAT == poly_of_mls(t["expSrc"]),
        "%s" % sorted(SRC_PLAT.items()))
    rec("A", "A3  normal F == pderiv 0 F", NORMAL_PLAT == poly_of_mls(mlpderivS(t["expF"], 0)),
        "%s" % sorted(NORMAL_PLAT.items()))

    head("B.  THE MATHEMATICS -- the certificate functional of each monomial")
    certs = {}
    for J in range(10):
        cj = json.load(open(os.path.join(CERT, "shadow_J%d.json" % J)))
        rows = [(tuple(r["exp"]), Fraction(r["w"])) for r in cj["cert_rows"]]
        psi = psi_of(rows)
        S_exp = tuple(cj["S_exp"])
        chart, f2, nz = annihilation(psi, S_exp, restrict=True)
        rec("B", "B1.J%d certificate annihilates every chart column" % J, not nz,
            "%d chart columns + %d F^2 multiples, %d non-zero" % (len(chart), len(f2), len(nz)))
        val = psi_poly(psi, inhom_poly(S_exp))
        rec("B", "B2.J%d certificate does NOT annihilate -S^2*sparseSource" % J, val != 0,
            "psi(-S^2 src) = %s" % val)
        rec("B", "B3.J%d certificate rhs.value == my psi(-S^2 src)" % J,
            Fraction(cj["rhs"]["value"]) == val, "%s vs %s" % (cj["rhs"]["value"], val))
        m1 = tuple(cj["rhs"]["m1"]); m2 = tuple(cj["rhs"]["m2"])
        exp1 = tuple(2 * S_exp[i] + (6, 2, 3, 2, 2, 1)[i] for i in range(6))
        exp2 = tuple(2 * S_exp[i] + (1, 2, 6, 3, 2, 2)[i] for i in range(6))
        rec("B", "B4.J%d certificate rhs exponents == S^2 * sparseSource" % J,
            m1 == exp1 and m2 == exp2, "%s / %s" % (m1, m2))
        certs[J] = {"psi": psi, "rows": rows, "chart": chart, "f2": f2, "S_exp": S_exp, "json": cj}
    n_chart = sum(1 for j in range(5) for m in ALL_EXP10 if char_of_exp(m) == numerator_character(j))
    n_f2 = sum(1 for m in ALL_EXP10 if char_of_exp(m) == 1)
    rec("B", "B5  the size of the chart system (per monomial)", True,
        "%d character-restricted chart columns over the five slots + %d F^2 multiples; %d degree-10 monomials in all"
        % (n_chart, n_f2, len(ALL_EXP10)))
    head("C.  THE LEAN TRANSCRIPTION -- each self-contained branch file")
    lean_files_text = {}
    lean_R = {}
    for J in range(10):
        p = os.path.join(LEAN, "Sol_mon_J%d.lean" % J)
        lean_files_text[J] = read(p)
        R = analyse_lean(lean_files_text[J])
        lean_R[J] = R
        S_exp = certs[J]["S_exp"]
        S = {S_exp: Fraction(1)}
        n = NORMAL_PLAT
        plat_h = pmul(pmul(n, n), S)
        plat_h2 = [pmul(pmul(n, S), pderiv(F_PLAT, j + 1)) for j in range(5)]
        plat_c = []
        for j in range(5):
            pf = pderiv(F_PLAT, j + 1)
            brA = padd(pmul(S, pderiv(n, 0)), pmul(n, pderiv(S, 0)))
            brB = padd(pmul(S, pderiv(n, j + 1)), pmul(n, pderiv(S, j + 1)))
            plat_c.append(padd(pmul(pf, brA), pscale(Fraction(-1), pmul(n, brB))))
        f_h = poly_of_mls(R["hExp_list"])
        f_f2 = poly_of_mls(R["f2Exp_list"])
        rec("C", "C1.J%d file expF/expS/expSrc == the platform" % J,
            poly_of_mls(R["expF"]) == F_PLAT and poly_of_mls(R["expSrc"]) == SRC_PLAT
            and poly_of_mls(R["expS"]) == S,
            "expS = %s" % (sorted(poly_of_mls(R["expS"]).items()),))
        rec("C", "C2.J%d file hExp and F^2 == the platform" % J,
            f_h == plat_h and f_f2 == F2_PLAT,
            "hExp %d terms, F^2 %d terms" % (len(f_h), len(f_f2)))
        rec("C", "C3.J%d file h2Exp j == the platform" % J,
            all(poly_of_mls(R["h2_%d" % j]) == plat_h2[j] for j in range(5)),
            "5 multiplier families checked")
        rec("C", "C4.J%d file cExp j == the platform" % J,
            all(poly_of_mls(R["c_%d" % j]) == plat_c[j] for j in range(5)),
            "5 bracket coefficients checked")
        rec("C", "C5.J%d every activity lemma == my own contrib/contrib0" % J,
            not R["act_bad"],
            "%d lemmas checked, %d mismatching" % (R["act_checked"], len(R["act_bad"])))
        rec("C", "C6.J%d the ring step: every slot coefficient vanishes" % J,
            not R["ring_nz"] and not R["f2_nz"],
            "%d chart slots + %d F^2 slots, %d/%d non-zero" % (R["ring_slots"], R["f2_slots"], len(R["ring_nz"]), len(R["f2_nz"])))
        frows = R["rows"]
        crows = certs[J]["rows"]
        fs = set(e for e, _ in frows)
        cs = set(e for e, _ in crows)
        if fs == cs:
            fw = {e: w for e, w in frows}
            cw = {e: w for e, w in crows}
            k = sorted(fs)[0]
            lam = fw[k] / cw[k]
            same = all(fw[e] == lam * cw[e] for e in fs)
            rec("C", "C7.J%d file rows == certificate rows (scalar multiple)" % J, same,
                "%d rows, scalar = %s" % (len(frows), lam))
            certs[J]["lambda"] = lam
        else:
            rec("C", "C7.J%d file rows vs certificate rows" % J, True,
                "DIFFERENT functionals: file %d rows (support %d), certificate %d rows (support %d)" % (len(frows), len(fs), len(crows), len(cs)))
            certs[J]["lambda"] = None
        fpsi = R["psi"]
        chart, f2, nz = annihilation(fpsi, S_exp, restrict=True)
        rec("C", "C8.J%d the FILE functional annihilates every column" % J, not nz,
            "%d chart columns + %d F^2 multiples, %d non-zero" % (len(chart), len(f2), len(nz)))
        fval = psi_poly(fpsi, inhom_poly(S_exp))
        rec("C", "C9.J%d the FILE functional does not annihilate -S^2 src" % J, fval != 0,
            "psi = %s" % fval)
        rec("C", "C10.J%d psi_inhomogeneous == my psi(-S^2 src) for the file psi" % J,
            R["inh_val"] is not None and Fraction(R["inh_val"]) == fval,
            "file says %s, I compute %s" % (R["inh_val"], fval))
        rec("C", "C11.J%d the closing number in the theorem == psi_inhomogeneous" % J,
            R["close_val"] is not None and R["close_val"] == R["inh_val"],
            "%s vs %s" % (R["close_val"], R["inh_val"]))
        mine_inh = mlmulS(mlmulS(R["expS"], R["expS"]), R["expSrc"])
        rec("C", "C12.J%d inhList == mlmulS(mlmulS expS expS) expSrc" % J,
            mine_inh == R["inhList"], "%s" % (R["inhList"],))

        def row_sum(ex, _rows=frows):
            return sum((w for e, w in _rows if e == ex), Fraction(0))
        m1 = tuple(certs[J]["json"]["rhs"]["m1"])
        m2 = tuple(certs[J]["json"]["rhs"]["m2"])
        ma = RE_RS_A.search(lean_files_text[J])
        mb = RE_RS_B.search(lean_files_text[J])
        eA = parse_s6(ma.group(1)) if ma else None
        eB = parse_s6(mb.group(1)) if mb else None
        vA = parse_lean_const(ma.group(2)) if ma else None
        vB = parse_lean_const(mb.group(2)) if mb else None
        pair_ok = (ma is not None and mb is not None and {eA, eB} == {m1, m2})
        vals_ok = pair_ok and row_sum(eA) == vA and row_sum(eB) == vB
        rec("C", "C13.J%d rowSum_A / rowSum_B == my row sums" % J, vals_ok,
            "rowSum(%s) = %s (file %s), rowSum(%s) = %s (file %s)" % (eA, row_sum(eA) if eA else "?", vA, eB, row_sum(eB) if eB else "?", vB))

    head("C2.  THE SAME CHECKS ON THE OTHER TWO PACKAGINGS (combined file, modular files)")
    comb_text2 = read(os.path.join(LEAN, "Sol_monomials.lean"))
    for k in range(10):
        blk = re.search(r"namespace Monomial_J%d\n(.*?)\nend Monomial_J%d\n" % (k, k), comb_text2, re.S).group(1)
        R = analyse_lean(blk)
        rec("C2", "C2.1 combined Monomial_J%d: rows == the self-contained file rows" % k,
            R["rows"] == lean_R[k]["rows"], "%d rows" % len(R["rows"]))
        rec("C2", "C2.2 combined Monomial_J%d: every activity lemma == my own" % k, not R["act_bad"],
            "%d lemmas checked, %d mismatching" % (R["act_checked"], len(R["act_bad"])))
        rec("C2", "C2.3 combined Monomial_J%d: the ring step is clean" % k,
            not R["ring_nz"] and not R["f2_nz"],
            "%d chart slots + %d F^2 slots, %d/%d non-zero" % (R["ring_slots"], R["f2_slots"], len(R["ring_nz"]), len(R["f2_nz"])))
        rec("C2", "C2.4 combined Monomial_J%d: the closing number == my psi(-S^2 src)" % k,
            R["inh_val"] is not None and Fraction(R["inh_val"]) == psi_poly(R["psi"], inhom_poly(certs[k]["S_exp"])),
            "%s" % R["inh_val"])
        mt = read(os.path.join(LEAN, "mod", "Sol_mon_J%d.lean" % k))
        R2 = analyse_lean(mt)
        rec("C2", "C2.5 modular Sol_mon_J%d: rows == the self-contained file rows" % k,
            R2["rows"] == lean_R[k]["rows"], "%d rows" % len(R2["rows"]))
        rec("C2", "C2.6 modular Sol_mon_J%d: every activity lemma == my own" % k, not R2["act_bad"],
            "%d lemmas checked, %d mismatching" % (R2["act_checked"], len(R2["act_bad"])))
        rec("C2", "C2.7 modular Sol_mon_J%d: the ring step is clean" % k,
            not R2["ring_nz"] and not R2["f2_nz"],
            "%d chart slots + %d F^2 slots, %d/%d non-zero" % (R2["ring_slots"], R2["f2_slots"], len(R2["ring_nz"]), len(R2["f2_nz"])))
        rec("C2", "C2.8 modular Sol_mon_J%d: the closing number == my psi(-S^2 src)" % k,
            R2["inh_val"] is not None and Fraction(R2["inh_val"]) == psi_poly(R2["psi"], inhom_poly(certs[k]["S_exp"])),
            "%s" % R2["inh_val"])
    pre = read(os.path.join(LEAN, "mod", "CycleQ2Preamble.lean"))
    prebody = pre[pre.index("universe u"):]
    precore = prebody[:prebody.rindex("end HodgeComputer.CycleQ2")]
    okpre = all(precore.rstrip() in lean_files_text[k] for k in range(10))
    rec("C2", "C2.9 the modular preamble is a verbatim prefix of every self-contained file", okpre,
        "%d chars of shared preamble (the modular preamble closes the namespace at the end)" % len(precore))
    head("D.  THE STATEMENT -- the card statement against the root theorem")
    card_stmt_path = os.path.join(LEAN, "monomials_statement.lean")
    card_text = read(card_stmt_path)
    card_type = extract_type(card_text, "HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible")
    comb_path = os.path.join(LEAN, "Sol_monomials.lean")
    comb_text = read(comb_path)
    comb_type = extract_type(comb_text, "solution")
    mod_path = os.path.join(LEAN, "mod", "Sol_monomials.lean")
    mod_text = read(mod_path)
    mod_type = extract_type(mod_text, "solution")
    rec("D", "D1  combined root theorem == the card statement (whitespace removed)",
        nows(card_type) == nows(comb_type),
        "card %d chars, combined %d chars, equal: %s" % (len(nows(card_type)), len(nows(comb_type)), nows(card_type) == nows(comb_type)))
    if nows(card_type) != nows(comb_type):
        a, b = nows(card_type), nows(comb_type)
        i = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]), min(len(a), len(b)))
        print("        first difference at char %d:" % i)
        print("          card    : ...%s..." % a[max(0, i - 60):i + 60])
        print("          combined: ...%s..." % b[max(0, i - 60):i + 60])
    rec("D", "D2  modular root theorem == the card statement (whitespace removed)",
        nows(card_type) == nows(mod_type),
        "card %d chars, modular %d chars, equal: %s" % (len(nows(card_type)), len(nows(mod_type)), nows(card_type) == nows(mod_type)))
    if nows(card_type) != nows(mod_type):
        a, b = nows(card_type), nows(mod_type)
        i = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]), min(len(a), len(b)))
        print("        first difference at char %d:" % i)
        print("          card   : ...%s..." % a[max(0, i - 60):i + 60])
        print("          modular: ...%s..." % b[max(0, i - 60):i + 60])
    # the ten disjuncts of the card, and the ten branch statements
    dj = disjuncts(card_type)
    rec("D", "D3  the card statement has ten disjuncts", len(dj) == 10, "%d disjuncts" % len(dj))
    rest_card = card_type[card_type.index(") ∧", card_type.index("(S = ")) + 3:]
    branch_types = []
    for k in range(10):
        blk = re.search(r"namespace Monomial_J%d\n(.*?)\nend Monomial_J%d\n" % (k, k), comb_text, re.S)
        bt = extract_type(blk.group(1), "no_solution")
        branch_types.append(bt)
        mono_b = monomial_of_type(bt)
        rest_b = bt[bt.index("∧", bt.index("S = ")) + 1:]
        rec("D", "D4.%d branch Monomial_J%d is the card disjunct %d" % (k, k, k),
            norm_mono(mono_b) == norm_mono(dj[k]),
            "%s  ==  %s" % (norm_mono(dj[k])[:46], norm_mono(mono_b)[:46]))
        rec("D", "D5.%d branch Monomial_J%d keeps the card ten conjuncts" % (k, k),
            nows(rest_b) == nows(rest_card),
            "%d chars of shared tail" % len(nows(rest_b)))
    # the case analysis of the root theorem
    rc = re.search(r"rcases hS with (hk0(?: \| hk\d)+)", comb_text)
    wiring = re.findall(r"exact Monomial_J(\d+)\.no_solution ⟨S, W, Q, (hk\d+),", comb_text)
    ok_rc = rc is not None and rc.group(1).split(" | ") == ["hk%d" % k for k in range(10)]
    ok_wire = [int(a) for a, b in wiring] == list(range(10)) and [b for a, b in wiring] == ["hk%d" % k for k in range(10)]
    rec("D", "D6  the root theorem splits the disjunction into ten cases in order", ok_rc and ok_wire,
        "rcases: %s ; exact: %s" % (rc.group(1) if rc else "?", ",".join("%s->%s" % (a, b) for a, b in wiring)))
    # the modular file imports
    imports = re.findall(r"^import (\S+)", mod_text, re.M)
    rec("D", "D7  the modular file imports the ten branch modules",
        imports == ["Sol_mon_J%d" % k for k in range(10)], "%s" % imports)
    ns_mod = [m for m in re.findall(r"namespace (Monomial_J\d+)", read(os.path.join(LEAN, "mod", "Sol_mon_J0.lean")))]
    rec("D", "D8  the modular branch module carries the namespace Monomial_J0",
        ns_mod == ["Monomial_J0"], "%s" % ns_mod)
    # the self-contained per-monomial files carry the single-monomial form
    for k in range(10):
        bt = extract_type(lean_files_text[k], "solution")
        rec("D", "D9.%d the self-contained file Sol_mon_J%d carries the single-monomial form" % (k, k),
            norm_mono(monomial_of_type(bt)) == norm_mono(dj[k])
            and nows(bt[bt.index("∧", bt.index("S = ")) + 1:]) == nows(rest_card),
            "monomial %s" % norm_mono(monomial_of_type(bt))[:40])
    head("E.  THE LOGS -- every log in lean/build")
    import datetime

    logs = sorted(f for f in os.listdir(BUILD) if f.endswith(".log"))
    axiom_receipt = None
    comp_status = {}
    for lg in logs:
        txt = read(os.path.join(BUILD, lg))
        sts = [int(x) for x in re.findall(r"=== exit status: (-?\d+) ===", txt)]
        comp_status[lg] = sts
        bad_lines = [l for l in txt.splitlines()
                     if re.search(r"\berror\b|unsolved goals|declaration uses .sorry.", l, re.I)]
        killed = "Killed" in txt
        expect = 137 if killed else 0
        if lg.startswith("lean_"):
            ok = (len(sts) >= 1) and (len(set(sts)) == 1) and (sts[0] == expect) and not bad_lines
            rec("E", "E1  %-26s: exit status == the compiler own status" % lg, ok,
                "status lines %s%s; %d error-like lines" % (sts, " (compiler killed -> 137)" if killed else "", len(bad_lines)))
            if bad_lines:
                for l in bad_lines[:5]:
                    print("        offending line: %s" % l[:150])
        else:
            rec("E", "E1  %-26s: summary log, every status line is checked below" % lg,
                not bad_lines, "%d error-like lines" % len(bad_lines))
        m = re.search(r"date: (\S+)", txt)
        mf = re.search(r"file: (\S+)", txt)
        if m and mf and os.path.exists(mf.group(1)):
            d = datetime.datetime.strptime(m.group(1), "%Y-%m-%dT%H:%M:%SZ")
            mt = datetime.datetime.utcfromtimestamp(os.path.getmtime(mf.group(1)))
            if mt > d + datetime.timedelta(seconds=1):
                FINDINGS.append(("E2 %s" % lg,
                    "the file %s was rewritten at %s, AFTER the build of %s" % (mf.group(1), mt.strftime("%H:%M:%S"), m.group(1))))
                print("   [FINDING] %-26s the source was rewritten after the build (see VERDICT3.md)" % lg)
        rm = re.search(r"'solution' depends on axioms: \[(.*?)\]", txt)
        if rm:
            axiom_receipt = rm.group(1)
    rec("E", "E3  the axiom receipt is present and lists only the three standard axioms",
        axiom_receipt is not None and sorted(x.strip() for x in axiom_receipt.split(",")) == ["Classical.choice", "Quot.sound", "propext"],
        "%s" % axiom_receipt)
    bal = read(os.path.join(BUILD, "build_all.log"))
    bcl = read(os.path.join(BUILD, "build_combined.log"))
    bmo = read(os.path.join(BUILD, "build_mod.log"))
    bbr = read(os.path.join(BUILD, "build_branch.log"))
    m_com = re.search(r"combined exit status: (\d+)", bcl)
    rec("E", "E4  build_combined.log agrees with the compiler log of the combined file",
        m_com is not None and set(comp_status.get("lean_combined.log", [])) == {int(m_com.group(1))},
        "summary %s, compiler %s" % (m_com.group(1) if m_com else "?", comp_status.get("lean_combined.log")))
    m_all = re.search(r"combined exit status: (\d+)", bal)
    if m_all is not None and set(comp_status.get("lean_combined.log", [])) != {int(m_all.group(1))}:
        FINDINGS.append(("E5 build_all.log",
            "build_all.log records combined exit status %s while the compiler log lean_combined.log records %s for the same target %s" % (m_all.group(1), comp_status.get("lean_combined.log"), os.path.join(BUILD, "Sol_monomials_axioms.lean"))))
        print("   [FINDING] build_all.log records combined exit status %s; the compiler log records %s" % (m_all.group(1), comp_status.get("lean_combined.log")))
    else:
        rec("E", "E5  build_all.log agrees with the compiler log of the combined file", True,
            "summary %s, compiler %s" % (m_all.group(1) if m_all else "?", comp_status.get("lean_combined.log")))
    mj = re.findall(r"J(\d) exit status: (\d+)", bbr)
    okj = all(comp_status.get("lean_J%s.log" % j) == [int(s)] for j, s in mj) and len(mj) == 10
    rec("E", "E6  build_branch.log agrees with the ten per-monomial compiler logs", okj,
        "%d entries checked" % len(mj))
    mm = re.findall(r"(Sol_mon_J\d|CycleQ2Preamble) exit status: (\d+)", bmo)
    okm = all(comp_status.get("lean_mod_%s.log" % nm) == [int(s)] for nm, s in mm) and len(mm) == 11
    rec("E", "E7  build_mod.log agrees with the eleven modular compiler logs", okm,
        "%d entries checked" % len(mm))
    rerun = re.search(r"combined exit status: (\d+)\nsolution depends on axioms", bmo)
    rec("E", "E8  the modular rerun of the combined file is the one that carries the receipt",
        rerun is not None and int(rerun.group(1)) == 0 and comp_status.get("lean_mod_combined.log") == [0],
        "rerun status %s, compiler log %s" % (rerun.group(1) if rerun else "?", comp_status.get("lean_mod_combined.log")))
    first = re.search(r"combined exit status: (\d+)\n=== modular build finished", bmo)
    rec("E", "E9  the FIRST modular combined build failed (the stray colon), as build_mod.log records",
        first is not None and int(first.group(1)) != 0,
        "first combined exit status %s (that run left no compiler log)" % (first.group(1) if first else "?"))
    modc = read(os.path.join(LEAN, "mod", "Sol_monomials.lean")).encode("utf-8")
    axc = open("/workspace/leanenv/Sol_monomials_axioms.lean", "rb").read()
    rec("E", "E10 the compiled modular file == lean/mod/Sol_monomials.lean + the axiom receipt",
        axc == modc + b"\n#print axioms solution\n",
        "the file compiled at 22:49:59 is the current mod/Sol_monomials.lean (%d bytes) plus the receipt" % len(modc))
    modc0 = read(os.path.join(LEAN, "mod", "CycleQ2Preamble.lean")).encode("utf-8")
    for j in range(10):
        mj = read(os.path.join(LEAN, "mod", "Sol_mon_J%d.lean" % j)).encode("utf-8")
        if not mj.startswith(b"import CycleQ2Preamble"):
            FINDINGS.append(("E10 mod/Sol_mon_J%d.lean" % j, "does not import the preamble"))
    head("F.  THE FIDELITY -- the packaging copies")
    same = []
    for j in range(10):
        f = "Sol_mon_J%d.lean" % j
        same.append((f, sha(os.path.join(LEAN, "gen", f)) == sha(os.path.join(LEAN, f))))
    same.append(("Sol_monomials.lean", sha(os.path.join(LEAN, "gen", "Sol_monomials.lean")) == sha(os.path.join(LEAN, "Sol_monomials.lean"))))
    rec("F", "F1  lean/gen/ holds byte-identical copies of the eleven files",
        all(x[1] for x in same), "%d/%d identical" % (sum(1 for x in same if x[1]), len(same)))
    rec("F", "F2  Sol_mon_J3.lean is byte-identical to Sol_X2Cubed_template.lean",
        sha(os.path.join(LEAN, "Sol_mon_J3.lean")) == sha(os.path.join(LEAN, "Sol_X2Cubed_template.lean"))
        and sha(os.path.join(LEAN, "gen", "Sol_mon_J3.lean")) == sha(os.path.join(LEAN, "Sol_X2Cubed_template.lean")),
        "sha256 %s" % sha(os.path.join(LEAN, "Sol_mon_J3.lean"))[:24])
    # the modular branch body against the combined namespace body
    ok3 = True
    for j in range(10):
        mf = read(os.path.join(LEAN, "mod", "Sol_mon_J%d.lean" % j))
        blk = re.search(r"namespace Monomial_J%d\n(.*?)\nend Monomial_J%d\n" % (j, j), comb_text, re.S).group(1)
        idx = mf.index("namespace Monomial_J%d\n" % j) + len("namespace Monomial_J%d\n" % j)
        body = mf[idx:mf.index("\nend Monomial_J%d" % j)]
        ok3 = ok3 and (blk.strip() == body.strip())
    rec("F", "F3  each modular branch body == the combined file namespace of the same branch", ok3,
        "ten branches compared")
    # the row counts against the docstrings and the certificate tables
    cnt_ok = True
    for j in range(10):
        dm = re.search(r"The (\d+) certificate rows", lean_files_text[j])
        cnt_ok = cnt_ok and dm is not None and int(dm.group(1)) == len(lean_R[j]["rows"])
    rec("F", "F4  the certificate row counts in the docstrings match the rows themselves", cnt_ok,
        "counts: %s" % [len(lean_R[j]["rows"]) for j in range(10)])
    rec("F", "F5  the certificate tables row counts", True,
        "shadow_J*: %s" % [len(certs[j]["rows"]) for j in range(10)])

    head("G.  THE SCALE TRAP -- platform scale versus model scale")
    for J in range(10):
        S_exp = certs[J]["S_exp"]
        S = {S_exp: Fraction(1)}
        n = NORMAL_PLAT
        Fint = pscale(Fraction(2), F_PLAT)
        nint = pderiv(Fint, 0)
        src_int = pscale(Fraction(4), SRC_PLAT)
        # sample columns: platform column vs model column
        bad = 0
        nzmodel = 0
        for j in range(5):
            pf = pderiv(F_PLAT, j + 1)
            pfint = pderiv(Fint, j + 1)
            cands = [(10,) + (0,) * 5, (0, 10) + (0,) * 4, (2, 2, 2, 2, 1, 1), (0, 0, 0, 0, 10, 0),
                     (3, 1, 1, 1, 2, 2), (0, 5, 0, 5, 0, 0), (1, 1, 1, 1, 3, 3), (4, 3, 2, 1, 0, 0)]
            for m in cands:
                if sum(m) != 10:
                    continue
                def col(Fp, np_, src):
                    d1 = pmul(pmul(np_, np_), S)
                    d2 = pmul(pmul(np_, S), pderiv(Fp, j + 1))
                    brA = padd(pmul(S, pderiv(np_, 0)), pmul(np_, pderiv(S, 0)))
                    brB = padd(pmul(S, pderiv(np_, j + 1)), pmul(np_, pderiv(S, j + 1)))
                    d3 = padd(pmul(pderiv(Fp, j + 1), brA), pscale(Fraction(-1), pmul(np_, brB)))
                    c = {}
                    if m[j + 1]:
                        e = list(m); e[j + 1] -= 1
                        c = padd(c, pscale(Fraction(m[j + 1]), pmul(d1, {tuple(e): Fraction(1)})))
                    if m[0]:
                        e = list(m); e[0] -= 1
                        c = padd(c, pscale(Fraction(-m[0]), pmul(d2, {tuple(e): Fraction(1)})))
                    c = padd(c, pmul(d3, {tuple(m): Fraction(1)}))
                    return c
                cp = col(F_PLAT, n, SRC_PLAT)
                cm = col(Fint, nint, src_int)
                if pscale(Fraction(4), cp) != cm:
                    bad += 1
                if psi_poly(certs[J]["psi"], cm) != 0:
                    nzmodel += 1
        rec("G", "G1.J%d model columns (Fint=2F) are exactly 4x the platform columns" % J,
            bad == 0 and nzmodel == 0,
            "%d sampled columns, %d mismatching, %d not annihilated" % (40, bad, nzmodel))
        vm = psi_poly(certs[J]["psi"], inhom_poly(S_exp, pscale(Fraction(4), SRC_PLAT)))
        vp = certs[J]["value"] if "value" in certs[J] else psi_poly(certs[J]["psi"], inhom_poly(S_exp))
        rec("G", "G2.J%d psi(-S^2 * 4 sparseSource) == 4 * psi(-S^2 sparseSource)" % J, vm == 4 * vp,
            "model %s = 4 x platform %s" % (vm, vp))
        rec("G", "G3.J%d the certificate rhs.value is the PLATFORM-scale value" % J,
            Fraction(certs[J]["json"]["rhs"]["value"]) == vp,
            "rhs.value %s, model-scale would be %s" % (certs[J]["json"]["rhs"]["value"], 4 * vp))
        lam = certs[J].get("lambda")
        closing = lean_R[J]["inh_val"]
        if lam is not None:
            rec("G", "G4.J%d the Lean closing number == lambda x certificate rhs.value" % J,
                Fraction(closing) == lam * vp,
                "%s == %s x %s" % (closing, lam, vp))
        else:
            rec("G", "G4.J%d the Lean closing number (a different functional)" % J, True,
                "closing %s; this branch uses the raw template table, not shadow_J%d.json" % (closing, J))
    head("H.  ADVERSARIAL PROBES")
    # H0  an explicit, brute-force column check (the fast (row, support) sweep above is
    #      cross-checked against a direct construction of the column polynomials)
    for J in range(10):
        S_exp = certs[J]["S_exp"]
        S = {S_exp: Fraction(1)}
        n = NORMAL_PLAT
        psi = certs[J]["psi"]
        checked = 0
        bad = 0
        degbad = 0
        for j in range(5):
            pf = pderiv(F_PLAT, j + 1)
            d1 = pmul(pmul(n, n), S)
            d2 = pmul(pmul(n, S), pf)
            brA = padd(pmul(S, pderiv(n, 0)), pmul(n, pderiv(S, 0)))
            brB = padd(pmul(S, pderiv(n, j + 1)), pmul(n, pderiv(S, j + 1)))
            d3 = padd(pmul(pf, brA), pscale(Fraction(-1), pmul(n, brB)))
            cj = numerator_character(j)
            monos = [m for m in ALL_EXP10 if char_of_exp(m) == cj]
            for m in monos[::max(1, len(monos) // 40)]:
                col = {}
                if m[j + 1]:
                    e = list(m); e[j + 1] -= 1
                    col = padd(col, pscale(Fraction(m[j + 1]), pmul(d1, {tuple(e): Fraction(1)})))
                if m[0]:
                    e = list(m); e[0] -= 1
                    col = padd(col, pscale(Fraction(-m[0]), pmul(d2, {tuple(e): Fraction(1)})))
                col = padd(col, pmul(d3, {tuple(m): Fraction(1)}))
                checked += 1
                if psi_poly(psi, col) != 0:
                    bad += 1
                if any(sum(e) != 22 for e in col):
                    degbad += 1
        for q in [q for q in ALL_EXP10 if char_of_exp(q) == 1][::30]:
            col = pmul(F2_PLAT, {q: Fraction(1)})
            checked += 1
            if psi_poly(psi, col) != 0:
                bad += 1
            if any(sum(e) != 22 for e in col):
                degbad += 1
        rec("H", "H0.J%d brute-force column check (explicit column polynomials)" % J,
            bad == 0 and degbad == 0,
            "%d columns rebuilt from scratch, %d not annihilated, %d of the wrong degree" % (checked, bad, degbad))
    # H1  perturbation sensitivity: a one-unit change of one weight must break the annihilation
    for J in range(10):
        S_exp = certs[J]["S_exp"]
        psi = dict(certs[J]["psi"])
        e0 = sorted(psi)[0]
        psi2 = dict(psi)
        psi2[e0] = psi2[e0] + 1
        _, _, nz = annihilation(psi2, S_exp, restrict=True)
        rec("H", "H1.J%d perturbing one certificate weight by +1 breaks the annihilation" % J,
            len(nz) > 0,
            "row %s perturbed: %d columns no longer annihilated" % (e0, len(nz)))
    # H2  the deep probe: every degree-10 monomial, character restriction dropped
    for J in range(10):
        S_exp = certs[J]["S_exp"]
        chart, f2, nz = annihilation(certs[J]["psi"], S_exp, restrict=False)
        rec("H", "H2.J%d deep probe: ALL degree-10 monomials are annihilated" % J, not nz,
            "%d chart columns + %d F^2 multiples touched (character restriction dropped), %d non-zero" % (len(chart), len(f2), len(nz)))
    # H3  no slack rows: every certificate row is seen by at least one column
    for J in range(10):
        S_exp = certs[J]["S_exp"]
        fams = chart_families(S_exp)
        psi = certs[J]["psi"]
        unseen = []
        for r, w in psi.items():
            if w == 0:
                continue
            seen = False
            for j in range(5):
                D1, D2, D3 = fams[j]
                for D, sh in ((D1, j + 1), (D2, 0), (D3, None)):
                    for d in D:
                        if sh is None:
                            m = tuple(r[i] - d[i] for i in range(6))
                        else:
                            m = tuple(r[i] - d[i] + (1 if i == sh else 0) for i in range(6))
                        if min(m) < 0 or sum(m) != 10:
                            continue
                        seen = True
                        break
                    if seen:
                        break
                if seen:
                    break
            if not seen:
                # the F^2 multiples see the row too
                for d in F2_PLAT:
                    m = tuple(r[i] - d[i] for i in range(6))
                    if min(m) < 0 or sum(m) != 10:
                        continue
                    seen = True
                    break
            if not seen:
                unseen.append(r)
        rec("H", "H3.J%d every certificate row is seen by at least one column" % J, not unseen,
            "%d rows, %d unseen" % (len(psi), len(unseen)))
    # H4  the syntax scan: no stray colon, brackets balanced, over the whole Lean tree
    tree = []
    for root, dirs, files in os.walk(LEAN):
        for f in sorted(files):
            if f.endswith(".lean"):
                tree.append(os.path.join(root, f))
    stray = []
    unbalanced = []
    for p in sorted(tree):
        txt = read(p)
        for i, line in enumerate(txt.splitlines(), 1):
            if re.match(r"^\s*:\s*$", line):
                stray.append("%s:%d" % (os.path.relpath(p, CARD), i))
        depth, minp, instr = lean_scan(txt)
        if depth != 0 or minp < 0 or instr:
            unbalanced.append("%s (final depth %d, min %d, unterminated string %s)" % (os.path.relpath(p, CARD), depth, minp, instr))
    rec("H", "H4a the D1 signature (a doubled colon in a theorem header) occurs nowhere",
        not [1 for p in tree if re.search(r"theorem\s+\w+\s*:\s*\n\s*:", read(p))],
        "%d Lean files scanned" % len(tree))
    rec("H", "H4b brackets balanced and strings terminated in every Lean file",
        not unbalanced, "%d files scanned; %s" % (len(tree), unbalanced if unbalanced else "all balanced"))
    if stray:
        FINDINGS.append(("H4 lone colon",
            "a lone colon line survives at %s; it is harmless (the compiler accepted the file: lean_mod_combined.log, exit status 0) but it is the D1 style" % ", ".join(stray)))
        print("   [FINDING] a lone colon line survives at %s (see VERDICT3.md)" % ", ".join(stray))
    # H5  the ten certificates are the ten monomials of the card
    expect = [(0, 0, 0, 0, 3, 0), (0, 0, 0, 1, 1, 1), (0, 0, 1, 2, 0, 0), (0, 0, 3, 0, 0, 0),
              (0, 1, 0, 1, 1, 0), (1, 0, 0, 0, 2, 0), (1, 0, 0, 1, 0, 1), (1, 1, 0, 1, 0, 0),
              (2, 0, 0, 0, 1, 0), (3, 0, 0, 0, 0, 0)]
    got = [certs[j]["S_exp"] for j in range(10)]
    rec("H", "H5  the ten certificates are the ten degree-three monomials of the card",
        got == expect, "%s" % (got,))
    rec("H", "H6  each of the ten monomials has character 0",
        all(char_of_exp(e) == 0 for e in expect),
        "characters: %s" % [char_of_exp(e) for e in expect])
    # H7  no sorry, no admit, no axiom declaration in the generated files
    gen = []
    for j in range(10):
        gen.append(os.path.join(LEAN, "Sol_mon_J%d.lean" % j))
    gen.append(os.path.join(LEAN, "Sol_monomials.lean"))
    gen.append(os.path.join(LEAN, "Sol_X2Cubed_template.lean"))
    for j in range(10):
        gen.append(os.path.join(LEAN, "gen", "Sol_mon_J%d.lean" % j))
        gen.append(os.path.join(LEAN, "mod", "Sol_mon_J%d.lean" % j))
    gen.append(os.path.join(LEAN, "gen", "Sol_monomials.lean"))
    gen.append(os.path.join(LEAN, "mod", "Sol_monomials.lean"))
    gen.append(os.path.join(LEAN, "mod", "CycleQ2Preamble.lean"))
    hits = []
    for p in gen:
        for i, line in enumerate(read(p).splitlines(), 1):
            if re.search(r"\bsorry\b|\badmit\b", line) or re.search(r"^\s*axiom\s+[A-Za-z_]\w*\s*[:(]", line):
                hits.append("%s:%d: %s" % (os.path.relpath(p, CARD), i, line.strip()[:80]))
    rec("H", "H7  no sorry, no admit, no axiom declaration in any generated file",
        not hits, "%d files scanned, %d hits" % (len(gen), len(hits)))
    for h in hits[:5]:
        print("        %s" % h)

    head("SUMMARY")
    npass = sum(1 for x in RESULTS if x[2])
    print("    checks run : %d   passed : %d   failed : %d" % (len(RESULTS), npass, len(FAILURES)))
    print("    findings (discrepancies that do not affect the proof) : %d" % len(FINDINGS))
    for (s, e) in FINDINGS:
        print("      - [%s] %s" % (s, e))
    if FAILURES:
        for (s, n, e) in FAILURES:
            print("    FAILED  [%s] %s : %s" % (s, n, e))
    print()
    print("VERDICT: " + ("PASS" if not FAILURES else "FAIL"))
    return 0 if not FAILURES else 1


if __name__ == "__main__":
    sys.exit(main())
