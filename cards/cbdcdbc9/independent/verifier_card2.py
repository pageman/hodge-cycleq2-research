#!/usr/bin/env python3
"""Independent verification of card cbdcdbc9-3698-53f6-b431-49d4c4342407
(HodgeComputer.CycleQ2, S = X2^6).

Ground truth: /workspace/leanenv/Definitions/*.lean (the platform's own Lean).
The producer's package is read for COMPARISON only; every number used for a
verdict below is computed here from the Lean definitions, in exact rational
arithmetic (fractions.Fraction).  No floating point is used in any check.
"""
import importlib.util
import json
import re
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

CARD = Path("/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9")
LEAND = Path("/workspace/leanenv/Definitions")
NV = 6
WEIGHTS = (2, 1, 0, 3, 2, 1)          # Lean: HodgeComputer.CycleQ2.sixthRootWeight
T0 = time.time()
RESULTS = []


def log(*a):
    print("[%7.1fs]" % (time.time() - T0), *a, flush=True)


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok), detail))
    log(("PASS  " if ok else "FAIL  ") + name + ((" :: " + detail) if detail else ""))
    return bool(ok)


# ------------------------------------------------------------------ polynomials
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
            k = tuple(m[i] + n[i] for i in range(NV))
            out[k] = out.get(k, 0) + c * d
    return {k: v for k, v in out.items() if v}


def pderiv(p, i):
    """Lean MvPolynomial.pderiv i p:  X^a -> a_i * X^(a - e_i)  (factor REMOVED)."""
    out = {}
    for m, c in p.items():
        if m[i] == 0:
            continue
        mm = list(m)
        mm[i] -= 1
        mm = tuple(mm)
        out[mm] = out.get(mm, 0) + c * m[i]
    return {k: v for k, v in out.items() if v}


def pdeg(p):
    return max((sum(m) for m in p), default=0)


def char_of(m):
    """Lean IsCharacter: (Finsupp.weight sixthRootWeight m) : ZMod 6."""
    return sum(w * e for w, e in zip(WEIGHTS, m)) % 6


def compositions(total, k):
    if k == 1:
        yield (total,)
        return
    for i in range(total + 1):
        for rest in compositions(total - i, k - 1):
            yield (i,) + rest


# ------------------------------------------- transcription of the Lean definitions
def lean_F():
    """HodgeComputer.CycleQ2.F (Def_HodgeComputerCycleQ2.lean)."""
    F = {}

    def put(e, c):
        F[e] = F.get(e, Fr(0)) + c

    put((6, 0, 0, 0, 0, 0), Fr(1))        # X0^6
    put((3, 1, 0, 1, 1, 0), Fr(1, 2))     # (1/2) X0^3 X1 X3 X4
    put((1, 0, 3, 1, 0, 1), Fr(1, 2))     # (1/2) X0 X2^3 X3 X5
    put((0, 6, 0, 0, 0, 0), Fr(1))        # X1^6
    put((0, 3, 1, 0, 1, 1), Fr(1, 2))     # (1/2) X1^3 X2 X4 X5
    put((0, 0, 6, 0, 0, 0), Fr(1))        # X2^6
    put((0, 0, 0, 6, 0, 0), Fr(1))        # X3^6
    put((0, 0, 0, 0, 6, 0), Fr(1))        # X4^6
    put((0, 0, 0, 0, 0, 6), Fr(1))        # X5^6
    return {k: v for k, v in F.items() if v}


LEAN_A = {(2, 2, 3, 2, 2, 1): Fr(1)}                       # HodgeComputer.CycleQ2.A
LEAN_SRC = {(6, 2, 3, 2, 2, 1): Fr(-9),                    # sparseSource
            (1, 2, 6, 3, 2, 2): Fr(1, 2)}
S_X2_6 = {(0, 0, 6, 0, 0, 0): Fr(1)}                      # S = X2^6


class LeanChart:
    """HodgeComputer.CycleQ2.chartDivergence, transcribed literally."""

    def __init__(self, S):
        self.S = S
        self.F = lean_F()
        self.N = pderiv(self.F, 0)                 # NormalChart.normal F = pderiv 0 F
        self.d0N = pderiv(self.N, 0)
        self.dF = [pderiv(self.F, i) for i in range(NV)]
        self.dN = [pderiv(self.N, i) for i in range(NV)]
        self.dS = [pderiv(S, i) for i in range(NV)]
        self.N2 = pmul(self.N, self.N)

    def Pj(self, j):
        """(d_{j+1}F)(S d_0 N + N d_0 S) - N (S d_{j+1} N + N d_{j+1} S)."""
        P = pmul(pmul(self.dF[j + 1], self.S), self.d0N)
        P = padd(P, pmul(pmul(self.dF[j + 1], self.N), self.dS[0]))
        P = psub(P, pmul(pmul(self.N, self.S), self.dN[j + 1]))
        P = psub(P, pmul(self.N2, self.dS[j + 1]))
        return P

    def chart_divergence(self, W):
        """Direct evaluation of the Lean sum over j : Fin 5."""
        out = {}
        for j in range(5):
            out = padd(out, pmul(self.N2, pmul(self.S, pderiv(W[j], j + 1))))
            out = psub(out, pmul(pmul(pmul(self.N, self.S), self.dF[j + 1]),
                                 pderiv(W[j], 0)))
            out = padd(out, pmul(self.Pj(j), W[j]))
        return out

    def column(self, j, m):
        """The same polynomial, read column by column (single monomial in slot j)."""
        col = {}
        if m[j + 1]:
            mm = list(m)
            mm[j + 1] -= 1
            col = padd(col, pmul(self.N2, pmul(self.S, mono(tuple(mm), m[j + 1]))))
        if m[0]:
            mm = list(m)
            mm[0] -= 1
            col = psub(col, pmul(pmul(pmul(self.N, self.S), self.dF[j + 1]),
                                 mono(tuple(mm), m[0])))
        col = padd(col, pmul(self.Pj(j), mono(m)))
        return col


def mono(powers, coeff=1):
    return {tuple(powers): Fr(coeff)}


def unknowns13():
    """W j: monomials of degree 13 with character numeratorCharacter j."""
    by_char = {}
    for m in compositions(13, NV):
        by_char.setdefault(char_of(m), []).append(m)
    cols = []
    per = []
    for j in range(5):
        chi = (5 + WEIGHTS[j + 1]) % 6
        lst = by_char.get(chi, [])
        per.append(len(lst))
        for m in lst:
            cols.append((j, m))
    return cols, per, by_char


def psi_of(poly, w):
    tot = Fr(0)
    for u, c in poly.items():
        wu = w.get(u)
        if wu is not None:
            tot += wu * Fr(c)
    return tot


def make_reducer(Fpow):
    """Groebner division by the singleton {Fpow}; Fpow must be monic, LT = X0^lt.

    Each step subtracts a multiple of Fpow from the polynomial; the loop ends
    when no monomial is divisible by the leading monomial X0^lt, so the result
    is the unique normal form of the input modulo (Fpow).
    """
    lt_mono = max(Fpow, key=lambda m: (m[0], m))
    lc = Fpow[lt_mono]
    terms = [(m, v / lc) for m, v in Fpow.items()]
    lt = lt_mono[0]

    def reduce(p):
        cur = dict(p)
        while True:
            high = [m for m in cur if m[0] >= lt and cur[m]]
            if not high:
                return cur
            for m in high:
                c = cur.get(m)
                if not c:
                    continue
                base = (m[0] - lt,) + m[1:]
                for m2, c2 in terms:
                    nm = tuple(base[i] + m2[i] for i in range(NV))
                    v = cur.get(nm, 0) - c * c2
                    if v:
                        cur[nm] = v
                    else:
                        cur.pop(nm, None)

    return reduce


# ---------------------------------------------------------------------- main
def main():
    L = LeanChart(S_X2_6)
    cols, per, by_char = unknowns13()
    log("my transcription: F has %d monomials; columns = %d (per slot %s)"
        % (len(L.F), len(cols), per))

    # ---------------- 1. model file vs the Lean definitions --------------------
    spec = importlib.util.spec_from_file_location("cq2_model", CARD / "model" / "cq2.py")
    cq2 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cq2)

    check("LEAN-F: model Fint == 2 * Lean F",
          cq2.build_instance()[0] == pscale(Fr(2), L.F),
          "Fint has %d monomials" % len(cq2.build_instance()[0]))
    check("LEAN-SRC: model src_int == 4 * Lean sparseSource",
          cq2.build_instance()[1] == pscale(Fr(4), LEAN_SRC),
          "src_int = %s" % {k: str(v) for k, v in cq2.build_instance()[1].items()})
    check("LEAN-WEIGHTS: model WEIGHTS == sixthRootWeight",
          tuple(cq2.WEIGHTS) == WEIGHTS, str(cq2.WEIGHTS))
    check("LEAN-PDERIV: model pderiv removes a factor (Lean pderiv semantics)",
          all(cq2.pderiv(p, i) == pderiv(p, i)
              for p in ({m: Fr(3) for m in [(2, 1, 0, 0, 0, 0), (0, 0, 0, 4, 0, 0)]},
                        L.F, LEAN_SRC) for i in range(NV)))
    check("LEAN-NUMCHAR: model numeratorCharacter == 5 + sixthRootWeight (j+1)",
          all(cq2.numerator_character(j) == (5 + WEIGHTS[j + 1]) % 6 for j in range(5)),
          str([cq2.numerator_character(j) for j in range(5)]))
    bad = [m for m in compositions(13, NV) if cq2.char_of(m) != char_of(m)]
    check("LEAN-CHAR: model char_of == weighted degree mod 6 (all degree-13 monomials)",
          not bad, "%d monomials compared" % sum(1 for _ in compositions(13, NV)))
    mcols, _ = cq2.Model(S_X2_6).unknowns()
    mper = [sum(1 for (jj, _mm) in mcols if jj == j) for j in range(5)]
    mdeg = sorted({sum(mm) for (_jj, mm) in mcols})
    check("LEAN-UNKNOWN-DEGREE: model unknowns() uses degree 13 (the card's numerators)",
          mper == per,
          "model unknowns() = %d columns of DEGREE %s (cubed-card degrees); the card "
          "needs degree 13; the elimination scripts override it with Model13"
          % (len(mcols), mdeg))

    # ---------------- 2. my columns vs the direct Lean evaluation --------------
    mism = 0
    bad_deg = 0
    bad_char = 0
    mcol_mism = 0
    M = cq2.Model(S_X2_6)
    for (j, m) in cols:
        W = [dict() for _ in range(5)]
        W[j][m] = Fr(1)
        direct = L.chart_divergence(W)
        col = L.column(j, m)
        if direct != col:
            mism += 1
        for u in col:
            if sum(u) != 28:
                bad_deg += 1
            if char_of(u) != 1:
                bad_char += 1
        if M.column(j, m) != pscale(Fr(4), col):
            mcol_mism += 1
    check("COLUMN-EQ-DIRECT: every column == direct chartDivergence (all %d)" % len(cols),
          mism == 0, "%d mismatches" % mism)
    check("COLUMN-DEGREE-28: every column is homogeneous of degree 28",
          bad_deg == 0, "%d monomials of wrong degree" % bad_deg)
    check("COLUMN-CHAR-1: every column is of character 1",
          bad_char == 0, "%d monomials of wrong character" % bad_char)
    check("MODEL-COLUMN: model column == 4 * my column (all %d)" % len(cols),
          mcol_mism == 0, "%d mismatches" % mcol_mism)

    # ---------------- 3./4./5. the certificate --------------------------------
    cert = json.loads((CARD / "elimination" / "certificate.json").read_text())
    den = Fr(cert["denominator"])
    w = {}
    for r, (exp, val) in cert["rows"].items():
        u = tuple(int(k) for k in exp)
        if u in w:
            check("CERT-ROWS-DISTINCT", False, "duplicate row %s" % (u,))
        w[u] = Fr(int(val)) / den
    check("CERT-ROWS-DEGREE-28: every certificate row is a degree-28 monomial",
          all(sum(u) == 28 for u in w), "%d rows" % len(w))
    log("certificate: %d raw monomials, denominator has %d digits"
        % (len(w), len(str(cert["denominator"]))))

    bad_cols = []
    for (j, m) in cols:
        v = psi_of(L.column(j, m), w)
        if v != 0:
            bad_cols.append((j, m, v))
    check("CERT-COLUMNS: psi annihilates every one of the %d chart columns" % len(cols),
          not bad_cols,
          ("%d columns not annihilated, e.g. %s" % (len(bad_cols), bad_cols[:2]))
          if bad_cols else "exact rational zeros")

    F2 = pmul(L.F, L.F)
    check("CERT-F2-MONOMIALS: F^2 has 45 monomials", len(F2) == 45, str(len(F2)))
    bad_desc = []
    coupling = 0
    for v in compositions(16, NV):
        s = Fr(0)
        hit = False
        for f, c in F2.items():
            u = tuple(v[i] + f[i] for i in range(NV))
            wu = w.get(u)
            if wu is not None:
                s += Fr(c) * wu
                hit = True
        if s != 0:
            bad_desc.append((v, s))
        elif hit:
            coupling += 1
    check("CERT-DESCENT: psi annihilates every multiple of F^2 (all %d degree-16 monomials)"
          % sum(1 for _ in compositions(16, NV)),
          not bad_desc,
          ("%d bad: %s" % (len(bad_desc), bad_desc[:2])) if bad_desc
          else "exact rational zeros; %d coupling points" % coupling)

    rhs_true = pmul(pmul(S_X2_6, S_X2_6), LEAN_SRC)          # S^2 * sparseSource
    val_true = psi_of(rhs_true, w)                           # psi(S^2 src)
    val_neg = -val_true                                      # psi(-S^2 src)
    check("CERT-RHS: psi(-S^2 * sparseSource) != 0", val_neg != 0,
          "psi(-S^2*sparseSource) = %s" % val_neg)
    rec = Fr(cert["y_dot_b"])
    check("CERT-RHS-VS-FILE: recorded y_dot_b == -4 * psi(-S^2 * sparseSource)",
          rec == -4 * val_neg,
          "y_dot_b = %s ; -4*psi(-S^2 src) = %s" % (rec, -4 * val_neg))

    # ---------------- adversarial / negative controls --------------------------
    w2 = dict(w)
    k0 = sorted(w2)[0]
    w2[k0] = w2[k0] + Fr(1, den)
    nmis = sum(1 for (j, m) in cols if psi_of(L.column(j, m), w2) != 0)
    check("NEGCTL-1: perturbing one certificate weight makes the column check fail",
          nmis > 0, "%d columns now violate the annihilation condition" % nmis)
    w3 = dict(w)
    k3 = sorted(w3)[0]
    w3[k3] = w3[k3] + Fr(1, den)
    ndesc = 0
    for v in compositions(16, NV):
        s = Fr(0)
        for f, c in F2.items():
            u = tuple(v[i] + f[i] for i in range(NV))
            wu = w3.get(u)
            if wu is not None:
                s += Fr(c) * wu
        if s != 0:
            ndesc += 1
    check("NEGCTL-2: perturbing one certificate weight makes the descent check fail "
          "(the descent check is discriminating)",
          ndesc > 0, "%d degree-16 monomials now violate the F^2-descent condition" % ndesc)
    # a monomial whose pderiv actually contributes in BOTH directions
    j0, m0 = next((j, m) for (j, m) in cols if m[0] and m[j + 1])
    Wbad = [dict() for _ in range(5)]
    Wbad[j0][m0] = Fr(1)
    mm = list(m0)
    mm[j0 + 1] += 1                      # the WRONG pderiv convention (factor added)
    wrong = pmul(L.N2, pmul(L.S, mono(tuple(mm), m0[j0 + 1])))
    wrong = psub(wrong, pmul(pmul(pmul(L.N, L.S), L.dF[j0 + 1]), pderiv(Wbad[j0], 0)))
    wrong = padd(wrong, pmul(L.Pj(j0), Wbad[j0]))
    check("NEGCTL-3: a pderiv convention that ADDS a factor is detected as wrong",
          wrong != L.column(j0, m0),
          "wrong-sign column differs from the Lean column at (j=%d, m=%s)" % (j0, m0))
    # sensitivity: the functional must react to the right-hand side
    src_pert = dict(LEAN_SRC)
    k0 = sorted(src_pert)[0]
    src_pert[k0] = src_pert[k0] + 1
    val_pert = psi_of(pmul(pmul(S_X2_6, S_X2_6), src_pert), w)
    check("NEGCTL-4: the functional is sensitive to the right-hand side: perturbing "
          "one coefficient of sparseSource changes psi(-S^2 sparseSource)",
          val_pert != val_neg,
          "psi(-S^2 src) = %s ; psi(-S^2 src + perturbation) = %s"
          % (val_neg, val_pert))
    # strengthening: does it annihilate EVERY degree-13 column, not only the
    # 7143 of the card's system?
    allbad = 0
    nall = 0
    for m in compositions(13, NV):
        for j in range(5):
            nall += 1
            if psi_of(L.column(j, m), w) != 0:
                allbad += 1
    check("STRENGTHENING: psi annihilates the columns of ALL %d degree-13 monomials "
          "in all five slots (not only the %d of the card's system)"
          % (nall, len(cols)),
          allbad == 0,
          "%d of %d columns are not annihilated" % (allbad, nall))

    # ---------------- 6. the Lean packaging ------------------------------------
    lean_src = (CARD / "lean" / "Sol_X2Sixth.lean").read_text()
    lines = lean_src.splitlines()
    check("LEAN-FILE-EXISTS", True, "%d lines, %d bytes"
          % (len(lines), len(lean_src)))
    sorry = [(i + 1, l.strip()[:90]) for i, l in enumerate(lines)
             if re.search(r"\bsorry\b", l)]
    admit = [(i + 1, l.strip()[:90]) for i, l in enumerate(lines)
             if re.search(r"\badmit\b", l)]
    check("LEAN-NO-SORRY", not sorry, str(sorry[:3]))
    check("LEAN-NO-ADMIT", not admit, str(admit[:3]))
    m = re.search(r"theorem HodgeComputer\.CycleQ2\."
                  r"normalChart_character_zero_degree_six_X2_sixth_impossible\s*:(.*?):= by",
                  lean_src, re.S)
    stmt = m.group(1) if m else ""
    EXPECTED = (
        "¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n), "
        "S = (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (6 : ℕ) ∧ "
        "S ≠ 0 ∧ S.IsHomogeneous 6 ∧ S.totalDegree = 6 ∧ "
        "IsRelPrime F S ∧ (∀ j, (W j).IsHomogeneous (6 + 7)) ∧ "
        "Q.IsHomogeneous (2 * 6 + 4) ∧ "
        "IsCharacter 0 (S : AmbientPoly 5) ∧ "
        "IsCharacter 1 (Q : AmbientPoly 5) ∧ "
        "(∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) ∧ "
        "gradedLinear S W Q = gradedInhomogeneous S")
    norm = lambda s: re.sub(r"\s+", " ", s).strip()
    check("LEAN-THEOREM-STATEMENT: the root theorem states the card's claim",
          norm(stmt) == norm(EXPECTED),
          "extracted: " + norm(stmt)[:160])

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

    lrows = re.findall(r"\(S6\.mk (\d+) (\d+) (\d+) (\d+) (\d+) (\d+), "
                        r"\((-?\d+) : ℂ\)\)",
                       parse_block(lean_src, "def rows : List (S6 × ℂ) :="))
    check("LEAN-ROWS-COUNT: the Lean table has as many rows as the certificate",
          len(lrows) == len(cert["rows"]),
          "lean %d, certificate %d" % (len(lrows), len(cert["rows"])))
    cexps = [tuple(int(x) for x in cert["rows"][str(i)][0]) for i in range(len(cert["rows"]))]
    csc = [int(cert["rows"][str(i)][1]) for i in range(len(cert["rows"]))]
    lexps = [tuple(int(x) for x in r[:6]) for r in lrows]
    lw = [int(r[6]) for r in lrows]
    check("LEAN-ROWS-EXPONENTS: the Lean exponents are the certificate exponents, in order",
          lexps == cexps,
          "first mismatch: %s" % next((i for i, (a, b) in enumerate(zip(lexps, cexps))
                                       if a != b), None))
    ratios = set()
    for a, b in zip(lw, csc):
        if b:
            ratios.add(Fr(a, b))
    check("LEAN-ROWS-WEIGHTS: the Lean weights are a fixed multiple of the certificate weights",
          len(ratios) == 1, "ratio Lean/certificate = %s" % ratios)

    # ---------------- the producer's reduced system vs my own columns ----------
    sysdata = json.loads((CARD / "elimination" / "system_f101.json").read_text())
    rowmono = [tuple(int(x) for x in s.split()) for s in sysdata["rows"]]
    rowidx = {m: i for i, m in enumerate(rowmono)}
    entries = {}
    for r, c, v in sysdata["entries"]:
        entries.setdefault(c, {})[r] = v
    F2m = pmul(pscale(Fr(2), L.F), pscale(Fr(2), L.F))     # (2F)^2, same monomials
    red = make_reducer(F2m)
    bad_sys = 0
    firstbad = None
    for ci, (j, m) in enumerate(cols):
        my = red(L.column(j, m))
        # the producer's model runs with Fint = 2F and src_int = 4*sparseSource,
        # so its column is 4x the true one and its stored entry is 4x that:
        # the stored integers are 16x the true rational coefficients.
        mine = {rowidx[u]: 16 * v for u, v in my.items()}
        if mine != entries.get(ci, {}):
            bad_sys += 1
            if firstbad is None:
                firstbad = (ci, sorted(mine.items())[:3], sorted(entries.get(ci, {}).items())[:3])
    check("SYSTEM-MATCH: my F^2-reduction of my columns reproduces "
          "elimination/system_f101.json entry by entry",
          bad_sys == 0, "%d of %d columns differ; first: %s" % (bad_sys, len(cols), firstbad))

    # ---------------- the mod-101 relation as a Farkas certificate --------------
    g = Fr(cert["denominator"]) % 101
    denom_ok = (cert["denominator"] % 101 != 0)
    check("MOD101-DENOMINATOR: the certificate denominator is invertible mod 101",
          denom_ok, "denominator mod 101 = %d" % (cert["denominator"] % 101))
    wmod = {u: (int(round(float(v * cert["denominator"]))) % 101) for u, v in w.items()}
    wmod = {u: (int(v * cert["denominator"]) % 101) for u, v in w.items()}
    colbad = 0
    for ci in range(len(cols)):
        s = 0
        for r, v in entries[ci].items():
            wu = wmod.get(rowmono[r])
            if wu:
                s += wu * (v % 101)
        if s % 101:
            colbad += 1
    check("MOD101-FARKAS: the certificate reduces to a left null vector of A over F101 "
          "(all %d columns)" % len(cols),
          colbad == 0, "%d columns with a non-zero left null pairing" % colbad)
    rhsmod = 0
    for r, v in sysdata["rhs"]:
        wu = wmod.get(rowmono[r])
        if wu:
            rhsmod += wu * (v % 101)
    check("MOD101-RHS: the right-hand side pairs non-trivially with it over F101",
          rhsmod % 101 != 0, "omega . b = %d (mod 101)" % (rhsmod % 101))

    # ---------------- summary --------------------------------------------------
    npass = sum(1 for _, ok, _ in RESULTS if ok)
    log("=" * 70)
    log("SUMMARY: %d checks, %d passed, %d failed" %
        (len(RESULTS), npass, len(RESULTS) - npass))
    for name, ok, detail in RESULTS:
        if not ok:
            log("   FAILED: %s :: %s" % (name, detail))
    log("psi(-S^2 * sparseSource) = %s" % val_neg)
    log("recorded y_dot_b        = %s" % rec)
    return 0 if npass == len(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
