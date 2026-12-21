#!/usr/bin/env python3
"""
independent_check.py -- INDEPENDENT verification of the ten degree-three
character-zero monomial certificates of card 3f8b747a
(HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible).

This checker was written from scratch by the verifier.  The author's checker
(_hxn_work/worktrees/3f8b747a/verify_certificates.py) was NOT read, imported
or copied.  The platform model below is transcribed *from the Lean sources* in
/workspace/hodge_lean/Definitions/*.lean (including a small recursive-descent
parser that reads the Lean polynomial literals directly out of the .lean
files) and is then compared, term by term, with the Python transcription in
/workspace/hodge_repo/cq2.py.

All arithmetic is exact: fractions.Fraction only; no floating point anywhere.

WHAT IS CHECKED, for each monomial S = X^S_exp (degree 3, character 0):

 (1) the certificate table of shadow_J<J>.json defines a linear functional psi
     on degree-22 polynomials by  psi(X^e) = w(e)  for e in the table and
     psi(X^e) = 0 otherwise;
 (2) psi annihilates EVERY column of the chart system (all 2516 columns:
     W j ranges over all degree-10 monomials of character numeratorCharacter j,
     j = 0..4);
 (3) psi annihilates EVERY multiple of F^2 that can occur, i.e. F^2 * X^q for
     every degree-10 monomial q (3003 of them);
 (4) psi does NOT annihilate -S^2 * sparseSource;
 => no numerators W and no quotient Q can satisfy
        chartDivergence S W - F^2 * Q = -S^2 * sparseSource.

The shadow files' own bookkeeping (chart_slots, f2_slots, rhs) is re-derived
from the Lean model and compared term by term.

Usage:  python3 independent_check.py
"""
import json
import os
import random
import re
import sys
import time
from fractions import Fraction as Fr
from itertools import product

LEAN_DIR = "/workspace/hodge_lean"
DEF_DIR = os.path.join(LEAN_DIR, "Definitions")
REPO = "/workspace/hodge_repo"
SHADOW = os.path.join(LEAN_DIR, "shadow_J%d.json")

CMPLX = "\u2102"     # COMPLEX CHARACTER
NAT = "\u2115"      # DOUBLE-STRUCK CAPITAL N
SUPINV = "\u207b\u00b9"   # SUPERSCRIPT MINUS ONE

FAILURES = []
NOTES = []
DISCREPANCIES = []


def discrep(msg):
    """A defect in an auxiliary artefact that is NOT the certificate under test."""
    DISCREPANCIES.append(msg)
    print("  ** DISCREPANCY: %s" % msg)


def fail(msg):
    FAILURES.append(msg)
    print("  ** FAIL: %s" % msg)


def note(msg):
    NOTES.append(msg)
    print("  note: %s" % msg)


def hdr(t):
    print()
    print("=" * 78)
    print(t)
    print("=" * 78)


# ==========================================================================
# 1.  Exact multivariate polynomial arithmetic
# ==========================================================================
NVAR = 6
WEIGHTS = (2, 1, 0, 3, 2, 1)      # overwritten by the Lean parse below


def padd(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}


def psub(a, b):
    return padd(a, {k: -v for k, v in b.items()})


def pscale(c, p):
    return {k: c * v for k, v in p.items()}


def pmul(a, b):
    out = {}
    for m, c in a.items():
        for n, d in b.items():
            out[(m[0]+n[0], m[1]+n[1], m[2]+n[2],
                 m[3]+n[3], m[4]+n[4], m[5]+n[5])] = \
                out.get((m[0]+n[0], m[1]+n[1], m[2]+n[2],
                         m[3]+n[3], m[4]+n[4], m[5]+n[5]), 0) + c * d
    return {k: v for k, v in out.items() if v}


def pderiv(p, i):
    """Lean MvPolynomial.pderiv i p = sum_m m[i] * X^(m - e_i)."""
    out = {}
    for m, c in p.items():
        if m[i] == 0:
            continue
        mm = list(m)
        mm[i] -= 1
        mm = tuple(mm)
        out[mm] = out.get(mm, 0) + c * m[i]
    return {k: v for k, v in out.items() if v}


def mono(pw, c=1):
    return {tuple(pw): c}


def pdeg(p):
    return max((sum(k) for k in p), default=0)


def char_of(m):
    """Sixth-root character sum_i sixthRootWeight i * m_i  (mod 6)."""
    return sum(w * e for w, e in zip(WEIGHTS, m)) % 6


def numerator_character(j):
    """Lean: 5 + sixthRootWeight j.succ  (j : Fin 5, so j+1 in 1..5)."""
    return (5 + WEIGHTS[j + 1]) % 6


# ==========================================================================
# 2.  Reading the Lean sources
# ==========================================================================
def read(path):
    with open(path, "r", encoding="utf-8") as fh:
        return fh.read()


def extract_def(src, name):
    """Body (RHS) of 'def ... name ... := <body>.' in a Lean file."""
    m = re.search(r"\bdef\s+[A-Za-z0-9_.]*" + re.escape(name) + r"\b", src)
    if not m:
        raise KeyError(name)
    j = src.index(":=", m.start())
    k = j + 2
    depth = 0
    while k < len(src):
        c = src[k]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif c == "." and depth == 0:
            break
        k += 1
    return src[j + 2:k]


class LeanParser:
    """Recursive-descent parser for the Lean polynomial literals.

    Node types:  ("SUM", [term, ...]) | ("PROD", [factor, ...]) |
                 ("X", index, exp) | ("C", text, exp) | ("POW", node, exp)
    """

    def __init__(self, s):
        self.s = s
        self.i = 0

    def ws(self):
        while self.i < len(self.s) and self.s[self.i] in " \t\n\r":
            self.i += 1

    def peek(self):
        self.ws()
        return self.s[self.i] if self.i < len(self.s) else ""

    def expect(self, ch):
        self.ws()
        assert self.s[self.i] == ch, (ch, self.s[self.i-40:self.i+40])
        self.i += 1

    def parse_expr(self):
        terms = [self.parse_term()]
        while self.peek() == "+":
            self.i += 1
            terms.append(self.parse_term())
        return ("SUM", terms)

    def parse_term(self):
        factors = [self.parse_factor()]
        while self.peek() == "*":
            self.i += 1
            factors.append(self.parse_factor())
        return ("PROD", factors)

    def parse_factor(self):
        prim = self.parse_primary()
        if self.peek() == "^":
            self.i += 1
            e = self.parse_pow()
            prim = ("POW", prim, e)
        return prim

    def parse_pow(self):
        """Exponent: '(6 : N)' or a bare integer."""
        self.ws()
        m = re.compile(r"\(\s*(\d+)\s*:\s*" + NAT + r"\s*\)|(\d+)").match(self.s, self.i)
        assert m, self.s[self.i:self.i+40]
        self.i = m.end()
        return int(m.group(1) or m.group(2))

    def parse_primary(self):
        self.ws()
        s = self.s
        if s[self.i] == "(":
            self.i += 1
            e = self.parse_expr()
            self.expect(")")
            return e
        if s.startswith("MvPolynomial.X", self.i):
            self.i += len("MvPolynomial.X")
            self.expect("(")
            m = re.compile(r"\s*R\s*:=\s*." + CMPLX + r"\s*\)").match(s, self.i)
            assert m, s[self.i:self.i+30]
            self.i = m.end()
            m2 = re.compile(r"\s*\(\s*(\d+)\s*:\s*Fin\s*6\s*\)").match(s, self.i)
            assert m2, s[self.i:self.i+30]
            self.i = m2.end()
            return ("X", int(m2.group(1)), 1)
        if s.startswith("X ", self.i):
            self.i += 2
            m = re.compile(r"(\d+)").match(s, self.i)
            assert m
            self.i = m.end()
            return ("X", int(m.group(1)), 1)
        if s.startswith("MvPolynomial.C", self.i) or s.startswith("C", self.i):
            if s.startswith("MvPolynomial.C", self.i):
                self.i += len("MvPolynomial.C")
            else:
                self.i += 1
            txt = None
            while True:
                self.ws()
                if self.peek() != "(":
                    break
                j = self.i
                depth = 0
                while j < len(s):
                    if s[j] == "(":
                        depth += 1
                    elif s[j] == ")":
                        depth -= 1
                        if depth == 0:
                            break
                    j += 1
                inner = s[self.i+1:j]
                self.i = j + 1
                mm = re.match(r"^(.*?)\s*:\s*" + CMPLX + r"\s*$", inner)
                if mm:
                    txt = mm.group(1).strip()
                    break
                continue        # a named-argument group such as (sigma := Fin 6)
            return ("C", txt, 1)
        if s[self.i].isdigit():
            m = re.compile(r"(\d+)").match(s, self.i)
            self.i = m.end()
            return ("C", m.group(1), 1)
        raise AssertionError("cannot parse at %r" % s[self.i:self.i+40])


def clean_number(t):
    """Lean numeric literal -> Fraction ('1 / 2' -> 1/2, '2^-1' -> 1/2)."""
    t = t.replace(" ", "")
    if SUPINV in t:                       # the superscript "inverse" notation
        t = "1/" + t.replace(SUPINV, "")
    t = t.replace("\u00b9", "")
    if t.endswith("\u207b"):
        t = t[:-1] + "/2"
    return Fr(t)


def poly_node(node):
    """Turn a parsed Lean node into {exponent tuple: Fraction}."""
    tag = node[0]
    if tag == "X":
        e = [0] * NVAR
        e[node[1]] += node[2]
        return {tuple(e): Fr(1)}
    if tag == "C":
        c = Fr(1) if node[1] is None else clean_number(node[1]) ** node[2]
        return {tuple([0] * NVAR): c}
    if tag == "POW":
        sub = poly_node(node[1])
        if len(sub) != 1:
            raise AssertionError("power of a non-monomial expression")
        (k, v), = sub.items()
        return {tuple(x * node[2] for x in k): v}
    if tag == "SUM":
        out = {}
        for t in node[1]:
            out = padd(out, poly_node(t))
        return {k: v for k, v in out.items() if v}
    if tag == "PROD":
        out = {tuple([0] * NVAR): Fr(1)}
        for f in node[1]:
            out = pmul(out, poly_node(f))
        return out
    raise AssertionError("bad node %r" % (node,))


def poly_from_tree(tree):
    """Backward-compatible entry point."""
    return poly_node(tree)


def parse_lean_poly(src, name):
    return poly_from_tree(LeanParser(extract_def(src, name)).parse_expr())


def parse_weights():
    """sixthRootWeight is a pattern match, not a ':=' definition."""
    src = read(os.path.join(DEF_DIR, "Def_HodgeComputerCycleQ2Character.lean"))
    i = src.index("sixthRootWeight")
    j = src.find("\ndef ", i)
    blk = src[i:j if j > 0 else len(src)]
    arms = re.findall(r"\u27e8(\d), _\u27e9\s*=>\s*(\d+)", blk)
    return tuple(int(w) for _, w in sorted(arms, key=lambda t: int(t[0])))


def parse_lean_model():
    """Build the model from the Lean files."""
    global WEIGHTS
    WEIGHTS = parse_weights()

    cyc = read(os.path.join(DEF_DIR, "Def_HodgeComputerCycleQ2.lean"))
    F = parse_lean_poly(cyc, "F")
    A = parse_lean_poly(cyc, "A")

    src = read(os.path.join(DEF_DIR, "Def_HodgeComputerCycleQ2SparseSource.lean"))
    sparse = parse_lean_poly(src, "sparseSource")

    nch = read(os.path.join(DEF_DIR,
                            "Def_HodgeComputerCycleQ2NumeratorCharacter.lean"))
    numch_ok = bool(re.search(r"5\s*\+\s*sixthRootWeight\s+j\.succ", nch))

    chart = read(os.path.join(DEF_DIR,
                              "Def_HodgeComputerCycleQ2ChartDivergence.lean"))
    chart_ok = all(tok in chart for tok in (
        "normal F5 ^ 2 * S5 * pderiv j.succ (W5 j)",
        "normal F5 * S5 * pderiv j.succ F5 * pderiv (0 : Fin 6) (W5 j)",
        "pderiv j.succ F5 * (S5 * pderiv (0 : Fin 6) (normal F5) +"
        " normal F5 * pderiv (0 : Fin 6) S5)",
        "normal F5 * (S5 * pderiv j.succ (normal F5) +"
        " normal F5 * pderiv j.succ S5)) * W5 j"))

    gr = read(os.path.join(DEF_DIR,
                           "Def_HodgeComputerCycleQ2GradedLinear.lean"))
    gr_ok = ("div - F5 ^ 2 * Q5" in gr
             and "(-1 : AmbientPoly 5) * (S5 ^ 2 * src)" in gr)

    nrm = read(os.path.join(DEF_DIR, "Def_HodgeComputerNormalChart.lean"))
    nrm_ok = ("def normal (F : AmbientPoly 5) : AmbientPoly 5 := pderiv 0 F" in nrm)

    return F, A, sparse, numch_ok, chart_ok, gr_ok, nrm_ok


# ==========================================================================
# 3.  The Lean model of the chart equation
# ==========================================================================
class LeanModel:
    def __init__(self, S, F, A, src):
        self.F = F
        self.A = A
        self.src = src
        self.S = S
        self.N = pderiv(F, 0)                       # normal F = pderiv 0 F
        self.d0N = pderiv(self.N, 0)
        self.dS = [pderiv(S, i) for i in range(NVAR)]
        self.Fj = [pderiv(F, j + 1) for j in range(5)]
        self.Nj = [pderiv(self.N, j + 1) for j in range(5)]
        self.N2 = pmul(self.N, self.N)
        self.F2 = pmul(F, F)

    def Pj(self, j):
        """d_{j+1}F*(S*d0N + N*d0S) - N*(S*d_{j+1}N + N*d_{j+1}S)."""
        P = padd(pmul(pmul(self.Fj[j], self.S), self.d0N),
                 pmul(pmul(self.Fj[j], self.N), self.dS[0]))
        P = psub(P, pmul(pmul(self.N, self.S), self.Nj[j]))
        P = psub(P, pmul(self.N2, self.dS[j + 1]))
        return P

    def chart_divergence(self, W):
        """Lean HodgeComputer.CycleQ2.chartDivergence S W."""
        out = {}
        for j in range(5):
            out = padd(out, pmul(self.N2, pmul(self.S, pderiv(W[j], j + 1))))
            out = psub(out, pmul(pmul(pmul(self.N, self.S), self.Fj[j]),
                                 pderiv(W[j], 0)))
            out = padd(out, pmul(self.Pj(j), W[j]))
        return out

    def column(self, j, m):
        W = [dict() for _ in range(5)]
        W[j][tuple(m)] = Fr(1)
        return self.chart_divergence(W)

    def unknowns(self):
        """W j: homogeneous degree 10, character numeratorCharacter j."""
        d10 = [e for e in product(range(11), repeat=NVAR) if sum(e) == 10]
        by = {}
        for m in d10:
            by.setdefault(char_of(m), []).append(m)
        cols = [(j, m) for j in range(5)
                for m in by.get(numerator_character(j), [])]
        return cols, by

    def rhs(self):
        """-S^2 * sparseSource (the gradedInhomogeneous term)."""
        return pscale(-1, pmul(pmul(self.S, self.S), self.src))


def psi_of(table, p):
    """psi(p) = sum over the certificate rows of w * coeff_u(p)."""
    t = Fr(0)
    for e, c in p.items():
        w = table.get(e)
        if w:
            t += w * c
    return t


# ==========================================================================
# 4.  Reduction by F^2 (for the cross-checks)
# ==========================================================================
def monic(p):
    lt = max(p, key=lambda m: (m[0], m))
    lc = p[lt]
    return {k: Fr(v, lc) for k, v in p.items()}


def make_reducer(Fpow):
    """Groebner division by the MONIC Fpow, leading monomial X0^lt (lex)."""
    lt = max(m[0] for m in Fpow)
    terms = list(Fpow.items())

    def reduce(p):
        cur = dict(p)
        while True:
            high = [m for m in cur if m[0] >= lt and cur.get(m)]
            if not high:
                break
            m = max(high, key=lambda t: (t[0], t))
            c = cur[m]
            base = (m[0] - lt,) + m[1:]
            for m2, c2 in terms:
                nm = (base[0]+m2[0], base[1]+m2[1], base[2]+m2[2],
                      base[3]+m2[3], base[4]+m2[4], base[5]+m2[5])
                nv = -c * c2
                if not nv:
                    continue
                if nm in cur:
                    v = cur[nm] + nv
                    if v:
                        cur[nm] = v
                    else:
                        del cur[nm]
                else:
                    cur[nm] = nv
        return cur
    return reduce


# ==========================================================================
# 5.  Main
# ==========================================================================
def main():
    t0 = time.time()
    hdr("INDEPENDENT VERIFICATION -- card 3f8b747a")
    print("degree-three character-zero monomials: no numerators exist")
    print("started %s" % time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime()))
    print("checker: independent_check.py (written by the verifier; the author's "
          "verify_certificates.py was not read or imported)")

    # ---------------------------------------------------------------- 5.0
    hdr("5.0  Artefacts under test and the Lean statement of the card")
    stmt_path = os.path.join(REPO, "monomials_statement.lean")
    if os.path.exists(stmt_path):
        stmt = read(stmt_path)
        i0 = stmt.index("(S = ")
        i1 = stmt.index("S \u2260 0")
        disj = stmt[i0:i1].split("\u2227")[0].strip()
        if disj.startswith("("):
            disj = disj[1:]
        if disj.endswith(")"):
            disj = disj[:-1]
        # each disjunct is "S = <polynomial>"
        parts = re.split(r"\s\u2228\s*", disj)
        stmt_exps = []
        for part in parts:
            part = part.strip()
            if part.startswith("S = "):
                part = part[4:].strip()
            poly = poly_node(LeanParser(part).parse_expr())
            stmt_exps.append(tuple(sorted(poly.keys())[0]))
        print("Lean statement monomials_statement.lean : %d disjuncts in S"
              % len(stmt_exps))
        for k, e in enumerate(stmt_exps):
            print("   statement S#%d = %s" % (k, list(e)))
        ok_stmt = True
        for J in range(10):
            if J < len(stmt_exps) and stmt_exps[J] != tuple(
                    json.load(open(SHADOW % J))["S_exp"]):
                ok_stmt = False
                fail("J=%d S_exp %s does not match the Lean statement "
                     "disjunct %s" % (J, list(stmt_exps[J]),
                                      list(stmt_exps[J])))
        print("shadow_J<J>.S_exp == the J-th disjunct of the Lean statement "
              "for all ten J : %s" % ok_stmt)
        print("statement hypotheses: (W j).IsHomogeneous (3+7) = 10, "
              "Q.IsHomogeneous (2*3+4) = 10, IsCharacter 0 S, "
              "IsCharacter 1 Q, IsCharacter (numeratorCharacter j) (W j), "
              "S.IsHomogeneous 3, S.totalDegree = 3, IsRelPrime F S, "
              "gradedLinear S W Q = gradedInhomogeneous S")
        if ":= by" in stmt and "sorry" in stmt.split(":= by", 1)[1]:
            print("NOTE: the statement file ends in 'by ... sorry' -- the "
                  "Lean theorem itself is still a placeholder; the artefacts "
                  "under test are the certificate DATA that discharges it.")

    # ---------------------------------------------------------------- 5.0
    hdr("5.0  Artefacts under test")
    import hashlib
    for J in range(10):
        path = SHADOW % J
        h = hashlib.sha256(open(path, "rb").read()).hexdigest()
        sh = json.load(open(path))
        print("  %s  sha256=%s  S_exp=%s  cert_rows=%d  chart_slots=%d  "
              "f2_slots=%d"
              % (os.path.basename(path), h[:16], sh["S_exp"],
                 len(sh["cert_rows"]), len(sh["chart_slots"]),
                 len(sh["f2_slots"])))
    for extra in (os.path.join(REPO, "cq2.py"),
                  os.path.join(REPO, "cq2_x2cube_psi_raw.json"),
                  os.path.join(REPO, "cq2_x2cube_psi_table.json"),
                  os.path.join(LEAN_DIR, "_gen_leanpkg.py"),
                  os.path.join(LEAN_DIR, "_psi_check.py")):
        h = hashlib.sha256(open(extra, "rb").read()).hexdigest()
        print("  %-34s sha256=%s" % (os.path.basename(extra), h[:16]))

    # ---------------------------------------------------------------- 5.1
    hdr("5.1  Transcription directly from the Lean sources")
    F, A, sparse, numch_ok, chart_ok, gr_ok, nrm_ok = parse_lean_model()
    print("sixthRootWeight (parsed from Def_...CycleQ2Character.lean) : %s"
          % (WEIGHTS,))
    if WEIGHTS != (2, 1, 0, 3, 2, 1):
        fail("sixthRootWeight mismatch: %s" % (WEIGHTS,))
    print("F (parsed from Def_HodgeComputerCycleQ2.lean):")
    for m, c in sorted(F.items()):
        print("     X%s   coeff %s" % (list(m), c))
    print("A (parsed)      : %s" % sorted(A.items()))
    print("sparseSource (parsed from Def_...CycleQ2SparseSource.lean):")
    for m, c in sorted(sparse.items()):
        print("     X%s   coeff %s" % (list(m), c))
    expF = {(6,0,0,0,0,0): Fr(1), (0,6,0,0,0,0): Fr(1), (0,0,6,0,0,0): Fr(1),
             (0,0,0,6,0,0): Fr(1), (0,0,0,0,6,0): Fr(1), (0,0,0,0,0,6): Fr(1),
             (3,1,0,1,1,0): Fr(1,2), (1,0,3,1,0,1): Fr(1,2),
             (0,3,1,0,1,1): Fr(1,2)}
    if F != expF:
        fail("parsed F differs from the hand-checked transcription: %s" % F)
    if A != {(2,2,3,2,2,1): Fr(1)}:
        fail("parsed A differs: %s" % A)
    if sparse != {(6,2,3,2,2,1): Fr(-9), (1,2,6,3,2,2): Fr(1,2)}:
        fail("parsed sparseSource differs: %s" % sparse)
    for nm, ok in (("numeratorCharacter = 5 + sixthRootWeight j.succ", numch_ok),
                   ("chartDivergence body matches the transcribed formula", chart_ok),
                   ("gradedLinear = chartDivergence - F^2*Q, "
                    "gradedInhomogeneous = -S^2*sparseSource", gr_ok),
                   ("normal F = pderiv 0 F", nrm_ok)):
        print("Lean text check: %-62s : %s" % (nm, ok))
        if not ok:
            fail("Lean text check failed: %s" % nm)
    if pdeg(F) != 6 or pdeg(A) != 12 or pdeg(sparse) != 16:
        fail("unexpected degrees F=%d A=%d src=%d"
             % (pdeg(F), pdeg(A), pdeg(sparse)))
    if {char_of(m) for m in F} != {0}:
        fail("F is not of sixth-root character 0")
    if {char_of(m) for m in sparse} != {1}:
        fail("sparseSource is not of character 1")
    print("deg F = %d (character 0);  deg A = %d;  deg sparseSource = %d "
          "(character 1)" % (pdeg(F), pdeg(A), pdeg(sparse)))
    N = pderiv(F, 0)
    print("normal F = pderiv 0 F = %s" % sorted(N.items()))

    # ---------------------------------------------------------------- 5.2
    hdr("5.2  Cross-check: my Lean transcription  vs  hodge_repo/cq2.py")
    sys.path.insert(0, REPO)
    import cq2                                     # noqa: E402
    cq2_ok = True
    for J in range(10):
        sh = json.load(open(SHADOW % J))
        M = LeanModel(mono(sh["S_exp"]), F, A, sparse)
        C = cq2.Model(mono(sh["S_exp"]))
        if C.F != F:
            fail("cq2.F differs from the Lean F")
        if C.src != pscale(4, sparse):
            fail("cq2.src is not 4 * sparseSource")
        cols, _ = M.unknowns()
        ccols, _ = C.unknowns()
        if cols != ccols:
            fail("cq2 unknown set differs at J=%d" % J)
        step = max(1, len(cols) // 60)
        for k in range(0, len(cols), step):
            j, m = cols[k]
            if C.column(j, m) != pscale(4, M.column(j, m)):
                cq2_ok = False
                fail("cq2 column != 4 * Lean column (J=%d j=%d m=%s)"
                     % (J, j, list(m)))
    print("cq2.py agrees with the Lean transcription (up to its global 4x "
          "scaling) on F, sparseSource, the unknown set and sampled columns "
          "for all ten J : %s" % cq2_ok)

    # ---------------------------------------------------------------- 5.3
    hdr("5.3  Reducer cross-checks (division by F^2)")
    M0 = LeanModel(mono([0, 0, 3, 0, 0, 0]), F, A, sparse)
    red2 = make_reducer(monic(M0.F2))
    d10 = [e for e in product(range(11), repeat=6) if sum(e) == 10]
    ok_ann = all(red2(pmul(M0.F2, mono(q))) == {} for q in d10[::7])
    print("red2(F^2 * X^q) == 0 on %d sampled degree-10 q : %s"
          % (len(d10[::7]), ok_ann))
    if not ok_ann:
        fail("reducer does not annihilate F^2")
    random.seed(20261221)
    d22 = [e for e in product(range(23), repeat=6) if sum(e) == 22]
    ok_hom = True
    ok_hom_raw = True
    for _ in range(25):
        p = mono(random.choice(d22), Fr(random.randint(-5, 5)))
        q = mono(random.choice(d22), Fr(random.randint(-5, 5)))
        if red2(pmul(p, q)) != red2(pmul(red2(p), red2(q))):
            ok_hom = False
        if red2(pmul(p, q)) != pmul(red2(p), red2(q)):
            ok_hom_raw = False
    print("red2(p*q) == red2(red2(p)*red2(q)) on 25 random degree-22 pairs "
          "(canonical normal form) : %s" % ok_hom)
    print("red2(p*q) == red2(p)*red2(q) unreduced (the raw product of "
          "remainders is itself generally unreduced) : %s" % ok_hom_raw)
    if not ok_hom:
        fail("reducer is not a ring homomorphism on the samples")
    ok_lin = True
    for _ in range(25):
        p = mono(random.choice(d22), Fr(random.randint(-5, 5)))
        q = mono(random.choice(d22), Fr(random.randint(-5, 5)))
        if red2(padd(p, q)) != padd(red2(p), red2(q)):
            ok_lin = False
    print("red2 is additive on 25 random degree-22 pairs : %s" % ok_lin)
    if not ok_lin:
        fail("reducer is not additive on the samples")

    # ---------------------------------------------------------------- 5.4
    hdr("5.4  The ten monomials")
    d3 = [e for e in product(range(4), repeat=6) if sum(e) == 3]
    char0 = sorted(e for e in d3 if char_of(e) == 0)
    print("degree-3 monomials of character 0: %d" % len(char0))
    shadows = {}
    for J in range(10):
        sh = json.load(open(SHADOW % J))
        shadows[J] = sh
        se = tuple(sh["S_exp"])
        if sum(se) != 3:
            fail("J=%d S_exp is not of degree 3: %s" % (J, list(se)))
        if char_of(se) != 0:
            fail("J=%d S_exp is not of character 0: %s" % (J, list(se)))
    # IsRelPrime F S (a hypothesis of the Lean statement): S is a product
    # of powers of single variables, so gcd(F,S)=1 iff no variable occurring
    # in S divides F.
    for J in range(10):
        se = tuple(shadows[J]["S_exp"])
        bad = []
        for i in range(NVAR):
            if se[i] == 0:
                continue
            minexp = min(m[i] for m in F)
            if minexp != 0:
                bad.append((i, minexp))
        if bad:
            fail("J=%d IsRelPrime F S fails: X_%d divides F" % (J, bad[0][0]))
    print("IsRelPrime F S holds for all ten S (no variable of S divides F) "
          ": True")
    seen = [tuple(shadows[J]["S_exp"]) for J in range(10)]
    if len(set(seen)) != 10:
        fail("the ten S_exp are not distinct")
    if set(seen) != set(char0):
        fail("the ten S_exp do not exhaust the degree-3 character-0 monomials")
    else:
        print("the ten S_exp are distinct and exhaust the degree-3 "
              "character-0 monomials -> OK")

    # ---------------------------------------------------------------- 5.5
    hdr("5.5  Per-monomial certificate verification (EXHAUSTIVE)")
    print("chart system columns : W j = X^m for every degree-10 monomial m of "
          "character numeratorCharacter j, j = 0..4")
    print("F^2 multiples       : F^2 * X^q for every degree-10 monomial q "
          "(%d of them)" % len(d10))
    print("Q of any other degree gives F^2*Q of degree != 22, on which psi "
          "(supported in degree 22) vanishes identically.")
    print()
    print("  J   S_exp             cols  psi(col)=0   psi(F^2Q)=0   "
          "psi(rhs)                 !=0  slots  f2slots  VERDICT")
    table_rows = []
    for J in range(10):
        sh = shadows[J]
        S = mono(sh["S_exp"])
        M = LeanModel(S, F, A, sparse)
        T = {}
        for r in sh["cert_rows"]:
            e = tuple(r["exp"])
            if e in T:
                fail("J=%d duplicate certificate row %s" % (J, list(e)))
            T[e] = Fr(r["w"])
        bad_deg = [list(e) for e in T if sum(e) != 22]
        if bad_deg:
            fail("J=%d certificate rows of degree != 22: %s" % (J, bad_deg[:4]))
        if any(T[e] == 0 for e in T):
            fail("J=%d has zero-weight certificate rows" % J)
        chars = sorted({char_of(e) for e in T})
        if chars != [1]:
            note("J=%d certificate support characters = %s (expected {1})"
                 % (J, chars))

        cols, by_char = M.unknowns()
        # ---- (a) psi annihilates EVERY column, and every column is
        #          homogeneous of degree 22 and of character 1
        bad_cols, deg_bad, char_bad = [], [], []
        col_cache = {}
        for (j, m) in cols:
            col = M.column(j, m)
            col_cache[(j, m)] = col
            if pdeg(col) != 22:
                deg_bad.append((j, m, pdeg(col)))
            for e in col:
                if char_of(e) != 1:
                    char_bad.append((j, m, e))
            v = psi_of(T, col)
            if v != 0:
                bad_cols.append((j, list(m), v))
        if deg_bad:
            fail("J=%d columns of degree != 22: %s" % (J, deg_bad[:3]))
        if char_bad:
            fail("J=%d column monomials of character != 1: %s"
                 % (J, char_bad[:3]))
        # ---- (b) psi annihilates EVERY degree-10 multiple of F^2
        bad_f2 = []
        for q in d10:
            v = psi_of(T, pmul(M.F2, mono(q)))
            if v != 0:
                bad_f2.append((list(q), v))
        # ---- (c) psi does NOT annihilate -S^2 * sparseSource
        prhs = psi_of(T, M.rhs())
        if prhs == 0:
            fail("J=%d psi annihilates -S^2*sparseSource" % J)

        # ---- (d) the shadow's own slot bookkeeping, re-derived
        seen_slots, slot_bad, slot_term_bad = set(), 0, 0
        for sl in sh["chart_slots"]:
            j, mW = sl["j"], tuple(sl["slot"])
            if (j, mW) not in col_cache:
                fail("J=%d chart slot j=%d %s is not a valid column"
                     % (J, j, list(mW)))
                continue
            seen_slots.add((j, mW))
            col = col_cache[(j, mW)]
            exp_terms = {e: T[e] * c for e, c in col.items() if T.get(e)}
            got = {}
            for t in sl["terms"]:
                e = tuple(t["exp"])
                got[e] = got.get(e, Fr(0)) + Fr(t["w"])
            got = {e: v for e, v in got.items() if v}
            model_terms = {e: T[e] * col.get(e, Fr(0)) for e in set(got) | set(exp_terms)}
            model_terms = {e: v for e, v in model_terms.items() if v}
            if got != model_terms:
                slot_term_bad += 1
                if slot_term_bad <= 2:
                    fail("J=%d chart slot j=%d %s term list != model"
                         % (J, j, list(mW)))
            tot = sum(exp_terms.values(), Fr(0))
            if Fr(sl["total"]) != tot or tot != 0:
                slot_bad += 1
                if slot_bad <= 2:
                    fail("J=%d chart slot j=%d %s total %s != 0"
                         % (J, j, list(mW), sl["total"]))
        expect_slots = set((j, m) for (j, m) in cols
                           if any(T.get(e) for e in col_cache[(j, m)]))
        if expect_slots - seen_slots:
            fail("J=%d chart_slots omit %d columns that psi sees"
                 % (J, len(expect_slots - seen_slots)))
        extra_slots = seen_slots - expect_slots
        if extra_slots:
            note("J=%d: %d chart slots correspond to columns whose "
                 "table-monomial contributions cancel to zero (legal extra "
                 "slots, all with total 0)" % (J, len(extra_slots)))

        seen_f2, f2_bad, f2_term_bad = set(), 0, 0
        for sl in sh["f2_slots"]:
            q = tuple(sl["slot"])
            seen_f2.add(q)
            prod = pmul(M.F2, mono(q))
            exp_terms = {e: T[e] * c for e, c in prod.items() if T.get(e)}
            got = {}
            for t in sl["terms"]:
                e = tuple(t["exp"])
                got[e] = got.get(e, Fr(0)) + Fr(t["w"])
            got = {e: v for e, v in got.items() if v}
            model_terms = {e: T[e] * prod.get(e, Fr(0)) for e in set(got) | set(exp_terms)}
            model_terms = {e: v for e, v in model_terms.items() if v}
            if got != model_terms:
                f2_term_bad += 1
                if f2_term_bad <= 2:
                    fail("J=%d f2 slot %s term list != model" % (J, list(q)))
            tot = sum(exp_terms.values(), Fr(0))
            if Fr(sl["total"]) != tot or tot != 0:
                f2_bad += 1
                if f2_bad <= 2:
                    fail("J=%d f2 slot %s total %s != 0" % (J, list(q), sl["total"]))
        expect_f2 = set(q for q in d10
                        if any(T.get(e) for e in pmul(M.F2, mono(q))))
        if expect_f2 - seen_f2:
            fail("J=%d f2_slots omit %d degree-10 monomials that psi sees"
                 % (J, len(expect_f2 - seen_f2)))
        if seen_f2 - expect_f2:
            note("J=%d: %d f2 slots correspond to multiples whose "
                 "table-monomial contributions cancel to zero"
                 % (J, len(seen_f2 - expect_f2)))

        # ---- (e) the shadow's rhs field
        twoS = tuple(2 * x for x in sh["S_exp"])
        exp_m1 = tuple(a + b for a, b in zip((6,2,3,2,2,1), twoS))
        exp_m2 = tuple(a + b for a, b in zip((1,2,6,3,2,2), twoS))
        if tuple(sh["rhs"]["m1"]) != exp_m1 or tuple(sh["rhs"]["m2"]) != exp_m2:
            fail("J=%d rhs monomials do not match -S^2*sparseSource" % J)
        if Fr(sh["rhs"]["value"]) != prhs:
            fail("J=%d rhs value %s != recomputed %s"
                 % (J, sh["rhs"]["value"], prhs))

        ok = (not bad_cols and not bad_f2 and prhs != 0 and not slot_bad
              and not f2_bad and not slot_term_bad and not f2_term_bad
              and not deg_bad and not char_bad)
        print("  %d   %-16s %5d  %-12s %-13s %-21s %-5s %-6s %-8s %s"
              % (J, str(sh["S_exp"]), len(cols),
                 ("OK" if not bad_cols else "FAIL(%d)" % len(bad_cols)),
                 ("OK" if not bad_f2 else "FAIL(%d)" % len(bad_f2)),
                 str(prhs), "yes" if prhs != 0 else "NO",
                 "OK" if not slot_bad else "FAIL",
                 "OK" if not f2_bad else "FAIL",
                 "PASS" if ok else "FAIL"))
        print("       cert rows %d | chart_slots %d | f2_slots %d | columns "
              "checked %d/%d (exhaustive) | F^2 multiples checked %d/%d "
              "(exhaustive)"
              % (len(T), len(sh["chart_slots"]), len(sh["f2_slots"]),
                 len(cols), len(cols), len(d10), len(d10)))
        table_rows.append((J, list(sh["S_exp"]), len(cols), len(bad_cols),
                           len(bad_f2), str(prhs), slot_bad, f2_bad,
                           "PASS" if ok else "FAIL"))
        if bad_cols:
            fail("J=%d: psi does not annihilate %d columns, e.g. %s"
                 % (J, len(bad_cols), bad_cols[:2]))
        if bad_f2:
            fail("J=%d: psi does not annihilate %d F^2 multiples, e.g. %s"
                 % (J, len(bad_f2), bad_f2[:2]))

    # ---------------------------------------------------------------- 5.5b
    hdr("5.5b  Adversarial probes")
    # (A) necessity of deg Q = 10 and character(Q) = 1, forced by the equation
    M9 = LeanModel(mono(shadows[9]["S_exp"]), F, A, sparse)
    cols9, _ = M9.unknowns()
    sample = M9.column(cols9[0][0], cols9[0][1])
    S9 = mono(shadows[9]["S_exp"])
    S2src = pmul(pmul(S9, S9), sparse)
    print("A. degree/character forced on Q:")
    print("   chartDivergence (a column) : degree %d, character %s"
          % (pdeg(sample), sorted({char_of(e) for e in sample})))
    print("   F^2 : degree %d, character %s ; S^2*sparseSource : degree %d, "
          "character %s"
          % (pdeg(M9.F2), sorted({char_of(e) for e in M9.F2}),
             pdeg(S2src), sorted({char_of(e) for e in S2src})))
    print("   => F^2 * Q must have degree 22 and character 1, so deg Q = 10 "
          "and character(Q) = 1 (F^2 has degree 12, character 0)")

    # (B) the annihilation is NON-TRIVIAL: perturbing one certificate weight
    #     must break it
    print("B. teeth of the certificate (perturb one weight, expect breakage):")
    for J in (0, 3, 9):
        sh = shadows[J]
        T2 = {tuple(r["exp"]): Fr(r["w"]) for r in sh["cert_rows"]}
        Mj = LeanModel(mono(sh["S_exp"]), F, A, sparse)
        colsj, _ = Mj.unknowns()
        # pick a table monomial that really occurs in a column
        key = None
        for (j, m) in colsj:
            col = Mj.column(j, m)
            hit = [e for e in T2 if col.get(e)]
            if hit:
                key = sorted(hit)[0]
                break
        if key is None:
            fail("J=%d : no certificate monomial occurs in any column" % J)
            continue
        T3 = dict(T2)
        T3[key] = T2[key] + Fr(1, 1000)
        broke = sum(1 for (j, m) in colsj
                    if psi_of(T3, Mj.column(j, m)) != 0)
        bf2 = sum(1 for q in d10 if psi_of(T3, pmul(Mj.F2, mono(q))) != 0)
        print("   J=%d : perturbing the weight of %s by 1/1000 breaks the "
              "annihilation on %d of %d columns and %d of %d F^2 multiples"
              % (J, list(key), broke, len(colsj), bf2, len(d10)))
        if broke == 0:
            fail("J=%d certificate annihilation looks vacuous (perturbation "
                 "did not break it)" % J)

    # (C) STRENGTHENING: the certificate also annihilates the columns coming
    #     from degree-10 numerators of ANY character, so the impossibility
    #     does not even need the character restriction on W j.
    print("C. strengthening: psi annihilates columns from degree-10 "
          "numerators of ANY character")
    for J in range(10):
        sh = shadows[J]
        T4 = {tuple(r["exp"]): Fr(r["w"]) for r in sh["cert_rows"]}
        Mj = LeanModel(mono(sh["S_exp"]), F, A, sparse)
        d10all = [e for e in product(range(11), repeat=NVAR) if sum(e) == 10]
        nb = 0
        nc = 0
        for j in range(5):
            for m in d10all:
                if psi_of(T4, Mj.column(j, m)) != 0:
                    nb += 1
                nc += 1
        print("   J=%d : %d columns from ALL %d degree-10 numerators "
              "(5 x %d = %d columns) not annihilated : %d"
              % (J, nc, len(d10all), len(d10all), nc, nb))
        if nb:
            fail("J=%d : certificate fails on a non-character-restricted "
                 "numerator (%d columns)" % (J, nb))

    # ---------------------------------------------------------------- 5.6
    hdr("5.6  Lean-side data for J = 3  (S = X2^3)")
    raw = json.load(open(os.path.join(REPO, "cq2_x2cube_psi_raw.json")))["psi_rows"]
    tab = json.load(open(os.path.join(REPO, "cq2_x2cube_psi_table.json")))["psi_rows"]
    R = {tuple(r["exp"]): Fr(str(r["w"])) for r in raw}
    B = {tuple(r["exp"]): Fr(str(r["w"])) for r in tab}
    Sh3 = {tuple(r["exp"]): Fr(r["w"]) for r in shadows[3]["cert_rows"]}
    print("cq2_x2cube_psi_raw.json   : %d rows" % len(R))
    print("cq2_x2cube_psi_table.json : %d rows" % len(B))
    print("shadow_J3.json cert_rows  : %d rows" % len(Sh3))
    print("raw rows: all degree 22 : %s ; all integral : %s ; characters %s"
          % (all(sum(e) == 22 for e in R),
             all(w.denominator == 1 for w in R.values()),
             sorted({char_of(e) for e in R})))
    print("shadow_J3 rows: all degree 22 : %s ; characters %s"
          % (all(sum(e) == 22 for e in Sh3),
             sorted({char_of(e) for e in Sh3})))
    print("support(shadow_J3) == support(raw) : %s"
          % (set(Sh3) == set(R)))
    print("   in shadow only : %s" % sorted(list(set(Sh3) - set(R)))[:12])
    print("   in raw only    : %s" % sorted(list(set(R) - set(Sh3)))[:12])
    prop = None
    for e, w in R.items():
        if w != 0:
            prop = Sh3.get(e, Fr(0)) / w
            break
    ok_prop = prop is not None and prop != 0
    if ok_prop:
        for e, w in R.items():
            if prop * w != Sh3.get(e, Fr(0)):
                ok_prop = False
                break
        for e, w in Sh3.items():
            if e not in R and w != 0:
                ok_prop = False
                break
    print("shadow_J3 cert == (non-zero scalar) * raw cert : %s  "
          "[candidate scalar %s]" % (ok_prop, prop))
    if not ok_prop:
        note("the 145-row raw Lean table and the shadow_J3 certificate are NOT "
             "the same functional up to a non-zero scalar")

    M3 = LeanModel(mono(shadows[3]["S_exp"]), F, A, sparse)
    cols3, _ = M3.unknowns()
    red3 = make_reducer(monic(M3.F2))
    nbc_red = 0
    for (j, m) in cols3:
        if psi_of(B, red3(M3.column(j, m))) != 0:
            nbc_red += 1
    print("psi_table.json (126 rows) checked against the REDUCED (mod F^2) "
          "columns of J=3: not annihilated %d / %d"
          % (nbc_red, len(cols3)))
    print("   -> the 126-row table is a different artefact (a dual vector "
          "with 'support_rows'/'rank_Q' metadata), not a certificate for the "
          "raw chart system.")
    for name, TT, is_card in (("raw 145-row table", R, True),
                              ("shadow_J3 cert", Sh3, True),
                              ("psi_table.json 126 rows", B, False)):
        nbc = sum(1 for (j, m) in cols3
                  if psi_of(TT, M3.column(j, m)) != 0)
        nbf = sum(1 for q in d10 if psi_of(TT, pmul(M3.F2, mono(q))) != 0)
        v = psi_of(TT, M3.rhs())
        print("  %-28s : columns not annihilated %d/%d ; F^2 multiples not "
              "annihilated %d/%d ; psi(rhs) = %s"
              % (name, nbc, len(cols3), nbf, len(d10), v))
        if nbc or nbf or v == 0:
            msg = ("%s is not a valid certificate for J=3 (columns %d, "
                   "F^2 multiples %d, psi(rhs) %s)" % (name, nbc, nbf, v))
            if is_card:
                fail(msg)
            else:
                discrep(msg + " -- this file is NOT the certificate used by "
                             "_gen_leanpkg.py (which reads the 145-row raw "
                             "table); it is a different, auxiliary artefact "
                             "read only for diagnostics by _psi_check.py")

    # ---------------------------------------------------------------- 5.7
    hdr("5.7  Summary")
    print("  J   S_exp             cols   psi(col)=0   psi(F^2Q)=0   "
          "psi(rhs)                  !=0  slots  f2slots  VERDICT")
    for (J, se, nc, nbc, nbf2, prhs, sb, fb, v) in table_rows:
        print("  %d   %-16s %5d   %-11s %-13s %-22s %-4s %-6s %-7s %s"
              % (J, str(se), nc,
                 ("yes" if nbc == 0 else "NO(%d)" % nbc),
                 ("yes" if nbf2 == 0 else "NO(%d)" % nbf2),
                 prhs, ("yes" if Fr(prhs) != 0 else "NO"),
                 ("ok" if sb == 0 else "BAD"),
                 ("ok" if fb == 0 else "BAD"), v))
    print()
    if FAILURES:
        print("OVERALL: FAIL  (%d problem(s))" % len(FAILURES))
        for f in FAILURES:
            print("   - %s" % f)
    else:
        print("OVERALL: every check on the ten certificates passed")
    if DISCREPANCIES:
        print()
        print("DISCREPANCIES found in auxiliary artefacts (not the ten "
              "certificates):")
        for d in DISCREPANCIES:
            print("   ! %s" % d)
    print("elapsed %.1f s" % (time.time() - t0))
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main())
