#!/usr/bin/env python3
"""Generator for the Lean packaging of card 88303bcf
(HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_sum_impossible).

It is card cbdcdbc9's generator (gen_card2.py), with the single-monomial
denominator replaced by the SUM of the ten degree-3 character-zero monomials:

    X0^3, X0^2 X4, X0 X1 X3, X0 X3 X5, X0 X4^2,
    X1 X3 X4, X2^3, X2 X3^2, X3 X4 X5, X4^3.

Two things change with a non-monomial denominator.

* The denominator is a LIST of monomials, so 'expS' carries ten entries and
  'S_eq' becomes the identity of a ten-term sum; the multiplier families
  (hExp, h2Exp, cExp) are correspondingly ten times longer.

* The inhomogeneous term 'S0^2 * sparseSource' is no longer a two-monomial
  sum: it is the product of the ten-term square with the two-term source, so
  the monomial-sum algebra produces 200 entries (88 distinct monomials).  The
  closing argument therefore evaluates 88 row sums instead of two, and the
  inhomogeneous list is kept UNMERGED - it is the literal output of the Lean
  algebra, so 'inhList_eq' stays an identity proved by 'rfl'.

    python3 gen_sum.py --validate   regenerate the file and check it
    python3 gen_sum.py --emit       write Sol_S0Sum.lean
"""
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
TEMPLATE = HERE / "Sol_X2Cubed_template.lean"
CERT = HERE.parent / "elimination" / "certificate.json"

X_LEAN = "(MvPolynomial.X (R := ℂ) ({i} : Fin 6))"

# the ten monomials of the degree-3 character-zero stratum, in the card's order
TEN = [
    (3, 0, 0, 0, 0, 0),   # X0^3
    (2, 0, 0, 0, 1, 0),   # X0^2 X4
    (1, 1, 0, 1, 0, 0),   # X0 X1 X3
    (1, 0, 0, 1, 0, 1),   # X0 X3 X5
    (1, 0, 0, 0, 2, 0),   # X0 X4^2
    (0, 1, 0, 1, 1, 0),   # X1 X3 X4
    (0, 0, 3, 0, 0, 0),   # X2^3
    (0, 0, 1, 2, 0, 0),   # X2 X3^2
    (0, 0, 0, 1, 1, 1),   # X3 X4 X5
    (0, 0, 0, 0, 3, 0),   # X4^3
]


class Num:
    def __init__(self, text):
        self.text = text

    def __str__(self):
        return f"({self.text} : ℂ)"


class Nat:
    def __init__(self, k):
        self.k = k

    def __str__(self):
        return f"({self.k} : ℕ)"


class Raw:
    def __init__(self, text):
        self.text = text

    def __str__(self):
        return self.text


class Mul:
    def __init__(self, a, b):
        self.a, self.b = a, b

    def __str__(self):
        return f"({self.a} * {self.b})"


def mlmulS(L, M):
    out = []
    for (n, c) in L:
        for (m, d) in M:
            out.append((tuple(n[k] + m[k] for k in range(6)), Mul(c, d)))
    return out


def mladdS(L, M):
    return list(L) + list(M)


def mlscaleS(c, L):
    return [(e, Mul(c, x)) for (e, x) in L]


def mlpderivS(L, i):
    out = []
    for (e, c) in L:
        if e[i] != 0:
            ne = list(e)
            ne[i] -= 1
            out.append((tuple(ne), Mul(c, Nat(e[i]))))
    return out


def sle(e, r):
    return all(e[k] <= r[k] for k in range(6))


def contrib(L, r, i):
    out = []
    for (e, c) in L:
        if sle(e, r):
            slot = [r[k] - e[k] for k in range(6)]
            slot[i] += 1
            out.append((tuple(slot), (r[i] - e[i]) + 1, c))
    return out


def contrib0(L, r):
    return [(tuple(r[k] - e[k] for k in range(6)), c) for (e, c) in L if sle(e, r)]


EXP_F = [
    ((6, 0, 0, 0, 0, 0), Num("1")),
    ((3, 1, 0, 1, 1, 0), Num("1 / 2")),
    ((1, 0, 3, 1, 0, 1), Num("1 / 2")),
    ((0, 6, 0, 0, 0, 0), Num("1")),
    ((0, 3, 1, 0, 1, 1), Num("1 / 2")),
    ((0, 0, 6, 0, 0, 0), Num("1")),
    ((0, 0, 0, 6, 0, 0), Num("1")),
    ((0, 0, 0, 0, 6, 0), Num("1")),
    ((0, 0, 0, 0, 0, 6), Num("1")),
]
EXP_SRC = [
    ((6, 2, 3, 2, 2, 1), Num("-9")),
    ((1, 2, 6, 3, 2, 2), Num("2⁻¹")),
]


def frac_lean(f):
    f = Fraction(f)
    if f.denominator == 1:
        return Num(str(f.numerator))
    return Num(f"{f.numerator} / {f.denominator}")


def s6(exp):
    return "S6.mk " + " ".join(str(k) for k in exp)


def mono_factors(exp):
    return [(i, k) for (i, k) in enumerate(exp) if k]


def mono_expr(exp):
    parts = []
    for i, k in enumerate(exp):
        if k == 0:
            continue
        base = X_LEAN.format(i=i)
        parts.append(base if k == 1 else f"{base} ^ ({k} : ℕ)")
    return " * ".join(parts)


def sum_lean():
    """The denominator as the card states it: a sum of ten monomials."""
    return " + ".join(mono_expr(e) for e in TEN)


def load_template():
    return TEMPLATE.read_text()


def block(text, start_marker):
    i = text.index(start_marker)
    end = text.index("\n", i)
    if text[i:end].rstrip().endswith("]"):
        return text[i:end + 1]
    pos = end
    while True:
        nxt = text.index("\n", pos + 1)
        if text[pos + 1:nxt].rstrip().endswith("]"):
            return text[i:nxt + 1]
        pos = nxt


def span(text, start_marker, end_marker):
    i = text.index(start_marker)
    j = text.index(end_marker, i)
    return text[i:j]


def rows_block(rows):
    body = []
    for (e, w) in rows:
        body.append("  (%s, %s)" % (s6(e), frac_lean(w)))
    return "def rows : List (S6 × ℂ) := [\n" + ",\n".join(body) + "]\n"


def exps_block():
    body = []
    for e in TEN:
        body.append("  (%s, (1 : ℂ))" % s6(e))
    return ("/-- The denominator: the sum of the ten degree-3 character-zero "
            "monomials. -/\ndef expS : List (S6 × ℂ) := [\n"
            + ",\n".join(body) + "]\n")


def lean_num(f):
    f = Fraction(f)
    if f == 0:
        return "0"
    if f.denominator == 1:
        return "(%d : ℂ)" % f.numerator
    return "(%d / %d : ℂ)" % (f.numerator, f.denominator)


def s_eq_lemma():
    """The identity of the ten-term sum with the monomial-sum algebra."""
    out = []
    for k, e in enumerate(TEN):
        lhs = " + ".join("Finsupp.single %d %d" % (i, kk) for (i, kk) in mono_factors(e))
        out.append("  have h%d : %s = sF (%s) := by\n"
                   "    apply Finsupp.ext; intro j\n"
                   "    fin_cases j <;> simp [Finsupp.add_apply, sF_apply, s6get]\n"
                   % (k + 1, lhs, s6(e)))
    rw = ", ".join("h%d" % (k + 1) for k in range(len(TEN)))
    return ("lemma S_eq : %s = mlsumS expS := by\n" % sum_lean()
            + "".join(out)
            + "  simp only [MvPolynomial.X_pow_eq_monomial]\n"
            + "  simp only [MvPolynomial.X]\n"
            + "  simp only [MvPolynomial.monomial_mul, mul_one, one_mul]\n"
            + "  simp only [mlsumS, expS, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]\n"
            + "  rw [%s]\n" % rw
            + "  simp only [add_assoc] <;> rfl\n")


def mlmul_pairs(L, M):
    """The monomial-sum product, with the numeric value of each coefficient."""
    out = []
    for (n, cn, vn) in L:
        for (m, cm, vm) in M:
            out.append((tuple(n[k] + m[k] for k in range(6)), Mul(cn, cm), vn * vm))
    return out


def inh_list():
    """The inhomogeneous term 'S0^2 * sparseSource', as the Lean algebra builds it.

    The list is NOT merged: it is the literal output of
    'mlmulS (mlmulS expS expS) expSrc', so that 'inhList_eq' stays an identity
    proved by 'rfl'.
    """
    expS = [(e, Num("1"), Fraction(1)) for e in TEN]
    expSrc = [(EXP_SRC[0][0], EXP_SRC[0][1], Fraction(-9)),
              (EXP_SRC[1][0], EXP_SRC[1][1], Fraction(1, 2))]
    return mlmul_pairs(mlmul_pairs(expS, expS), expSrc)


def row_sum(rows, m):
    return sum((w for (e, w) in rows if tuple(e) == tuple(m)), Fraction(0))


def activity_lemmas(rows, expS):
    nExp = mlpderivS(EXP_F, 0)
    hExp = mlmulS(mlmulS(nExp, nExp), expS)
    h2Exp = [mlmulS(mlmulS(nExp, expS), mlpderivS(EXP_F, j + 1)) for j in range(5)]
    brA = mladdS(mlmulS(expS, mlpderivS(nExp, 0)), mlmulS(nExp, mlpderivS(expS, 0)))
    brB = [mladdS(mlmulS(expS, mlpderivS(nExp, j + 1)),
                  mlmulS(nExp, mlpderivS(expS, j + 1))) for j in range(5)]
    cExp = [mladdS(mlmulS(mlpderivS(EXP_F, j + 1), brA),
                    mlmulS(mlscaleS(Raw("(-1)"), nExp), brB[j])) for j in range(5)]
    f2Exp = mlmulS(EXP_F, EXP_F)

    groups = []
    for i in range(1, 6):
        g = []
        for (idx, (e, _w)) in enumerate(rows):
            lst = contrib(hExp, tuple(e), i)
            body = ", ".join("(%s, %d, %s)" % (s6(slot), mult, coef) for (slot, mult, coef) in lst)
            g.append("lemma contrib_hExp_%d_%d : contrib hExp (%s) %d = [%s] := by rfl"
                     % (i, idx, s6(e), i, body))
        groups.append(g)
    for j in range(5):
        g = []
        for (idx, (e, _w)) in enumerate(rows):
            lst = contrib(h2Exp[j], tuple(e), 0)
            body = ", ".join("(%s, %d, %s)" % (s6(slot), mult, coef) for (slot, mult, coef) in lst)
            g.append("lemma contrib_h2Exp%d_0_%d : contrib (h2Exp %d) (%s) 0 = [%s] := by rfl"
                     % (j, idx, j, s6(e), body))
        groups.append(g)
    for j in range(5):
        g = []
        for (idx, (e, _w)) in enumerate(rows):
            lst = contrib0(cExp[j], tuple(e))
            body = ", ".join("(%s, %s)" % (s6(slot), coef) for (slot, coef) in lst)
            g.append("lemma contrib0_cExp%d_%d : contrib0 (cExp %d) (%s) = [%s] := by rfl"
                     % (j, idx, j, s6(e), body))
        groups.append(g)
    g = []
    for (idx, (e, _w)) in enumerate(rows):
        lst = contrib0(f2Exp, tuple(e))
        body = ", ".join("(%s, %s)" % (s6(slot), coef) for (slot, coef) in lst)
        g.append("lemma contrib0_f2Exp_%d : contrib0 f2Exp (%s) = [%s] := by rfl" % (idx, s6(e), body))
    groups.append(g)
    return "\n\n".join("\n".join(g) for g in groups)


def simp_line(names):
    return "  simp only [" + ", ".join(names) + "]"


def write_if_changed(path, text):
    if path.exists() and path.read_text() == text:
        return False
    path.write_text(text)
    return True


def replace_once(text, old, new):
    n = text.count(old)
    if n != 1:
        raise SystemExit(f"expected 1 occurrence, found {n}: {old[:90]!r}")
    return text.replace(old, new)


def load_certificate():
    data = json.loads(CERT.read_text())
    den = int(data["denominator"])
    rows = []
    for r, (exp, w) in data["rows"].items():
        rows.append((tuple(int(k) for k in exp), Fraction(int(w), den)))
    rows.sort()
    return rows, data


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def scale_rows(rows):
    """Scale a rational certificate to an integral one, by an even factor."""
    den = 1
    for (_e, w) in rows:
        den = den * w.denominator // _gcd(den, w.denominator)
    D = 2 * den
    return [(e, w * D) for (e, w) in rows], D


CARD_STATEMENT = """theorem HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_sum_impossible :
    ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∧
      S ≠ 0 ∧ S.IsHomogeneous 3 ∧ S.totalDegree = 3 ∧
      IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (3 + 7)) ∧
      Q.IsHomogeneous (2 * 3 + 4) ∧
      IsCharacter 0 (S : AmbientPoly 5) ∧
      IsCharacter 1 (Q : AmbientPoly 5) ∧
      (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) ∧
      gradedLinear S W Q = gradedInhomogeneous S"""


def emit_sum(rows, T):
    """The Lean file for the denominator S0, built from the template."""
    s_expr = sum_lean()
    tpl_s = "(MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ)"

    entries = inh_list()
    merged = {}
    for (e, _c, v) in entries:
        merged[e] = merged.get(e, Fraction(0)) + v
    distinct = sorted(merged)

    rs_lines = []
    rs_values = {}
    for k, e in enumerate(distinct):
        val = row_sum(rows, e)
        rs_values[e] = val
        rs_lines.append("lemma rowSum_%d : rowSum rows (%s) = %s := by\n  simp [rows]\n"
                        % (k, s6(e), lean_num(val)))
    rs_names = ["rowSum_%d" % k for k in range(len(distinct))]

    value = Fraction(0)
    for (e, _c, v) in entries:
        value -= v * rs_values[e]
    assert value != 0, "the certificate annihilates the inhomogeneous term"

    out = T
    out = replace_once(out, block(T, "def rows : List (S6 × ℂ) := ["), rows_block(rows))
    out = replace_once(out, block(T, "def expS : List (S6 × ℂ) := ["), exps_block())
    out = replace_once(out, span(T, "lemma S_eq :", "\nset_option maxHeartbeats 4000000"),
                       s_eq_lemma())
    old_rs = span(T, "lemma rowSum_A :", "\n/-! ### The inhomogeneous term as a two-monomial sum. -/")
    out = replace_once(out, old_rs, "\n".join(rs_lines))
    old_inh = span(T, "def inhList : MLS := [", "\nlemma inhomogeneous_eq :")
    body = []
    for (e, c, _v) in entries:
        body.append("  (%s, %s)" % (s6(e), c))
    head = ("/-- The inhomogeneous term 'S0^2 * sparseSource', as the monomial-sum "
            "algebra computes it: %d entries, %d distinct monomials. -/\ndef inhList : MLS := [\n"
            % (len(entries), len(distinct))
            + ",\n".join(body) + "]\n")
    sq = mlmul_pairs([(e, Num("1"), Fraction(1)) for e in TEN],
                     [(e, Num("1"), Fraction(1)) for e in TEN])
    prod = mlmul_pairs(sq, [(EXP_SRC[0][0], EXP_SRC[0][1], Fraction(-9)),
                            (EXP_SRC[1][0], EXP_SRC[1][1], Fraction(1, 2))])
    eq = ("lemma inhList_eq : mlsumS (mlmulS (mlmulS expS expS) expSrc) = mlsumS inhList := by\n"
          "  rw [show mlmulS expS expS = [%s] from rfl]\n"
          "  rw [show mlmulS [%s] expSrc = inhList from rfl]\n") % (
              ", ".join("(%s, %s)" % (s6(e), c) for (e, c, _v) in sq),
              ", ".join("(%s, %s)" % (s6(e), c) for (e, c, _v) in sq))
    out = replace_once(out, old_inh, head + "\n" + eq + "\n")
    old_psi = span(T, "lemma psi_inhomogeneous :", "\nset_option maxHeartbeats 20000000")
    new_psi = ("lemma psi_inhomogeneous :\n"
               "    psi (gradedInhomogeneous (%s))\n"
               "      = %s := by\n"
               "  rw [inhomogeneous_eq]\n"
               "  rw [psi_asN]\n"
               "  rw [psi_neg]\n"
               "  rw [inhList_eq]\n"
               "  simp only [mlsumS, inhList, List.map_cons, List.sum_cons, List.sum_nil, List.map_nil]\n"
               "  simp only [psi_add]\n"
               "  simp only [psi_zero]\n"
               "  simp only [psi_monomial]\n"
               "  simp only [%s]\n"
               "  ring\n") % (s_expr, lean_num(value), ", ".join(rs_names))
    out = replace_once(out, old_psi, new_psi)
    i_act = T.index("/-! Generated by _gen_pkg4.py")
    i_hdr = T.index("-/\n", i_act) + 4
    i_end = T.index("set_option maxHeartbeats 40000000", i_hdr)
    act = activity_lemmas(rows, [(e, Num("1")) for e in TEN])
    out = replace_once(out, T[i_hdr:i_end], act + "\n\n")
    n = len(rows)
    names = []
    for j in range(5):
        names.append([f"contrib_hExp_{j+1}_{k}" for k in range(n)]
                     + [f"contrib_h2Exp{j}_0_{k}" for k in range(n)]
                     + [f"contrib0_cExp{j}_{k}" for k in range(n)])
    names.append([f"contrib0_f2Exp_{k}" for k in range(n)])
    lines = out.split("\n")
    seen = 0
    for idx, line in enumerate(lines):
        if line.startswith("  simp only [contrib"):
            lines[idx] = simp_line(names[seen])
            seen += 1
    if seen != 6:
        raise SystemExit(f"expected 6 contrib simp lines, found {seen}")
    out = "\n".join(lines)
    out = replace_once(out, "have hz : (0 : ℂ) = 225921215321919936 :=",
                       f"have hz : (0 : ℂ) = {lean_num(value)} :=")
    out = out.replace(tpl_s, s_expr)
    out = out.replace("weighted sum of 145 monomial coefficients",
                      f"weighted sum of {n} monomial coefficients")
    out = out.replace("Each of the 145 certificate rows", f"Each of the {n} certificate rows")
    out = out.replace("/-- The 145 certificate rows", f"/-- The {n} certificate rows")
    out = out.replace("/-- The denominator S = X_2^3. -/",
                      "/-- The denominator S = the sum of the ten degree-3 character-zero monomials. -/")
    bt = chr(96)
    out = out.replace("for " + bt + "S = X_2^3" + bt, "for " + bt + "S = S_0" + bt)
    i = out.index("/-! ### The theorem. -/")
    j = out.index("end HodgeComputer.CycleQ2", i)
    tblock = out[i:j]
    out = out[:i] + out[j:]
    k = tblock.index(":= by")
    newblock = "/-! ### The theorem. -/\n\n" + CARD_STATEMENT + tblock[k:]
    out = out.rstrip("\n") + "\n\n" + newblock
    return out, value, len(entries), len(distinct), n


TACTIC_HEAD = re.compile(
    r"^\s+(simp|simp only|simp_all|ring|ring_nf|rfl|norm_num|decide|native_decide|omega|"
    r"exact|apply|intro|rintro|rw|refine|constructor|tauto|trivial|contradiction|aesop|"
    r"grind|rcases|rcasesr|obtain|cases|induction)\b")


def missing_by(text):
    bad = []
    lines = text.split("\n")
    for i, line in enumerate(lines[:-1]):
        if re.match(r"^(lemma|theorem|def|example)\b", line) and line.rstrip().endswith(":="):
            if TACTIC_HEAD.match(lines[i + 1]):
                bad.append((i + 1, line.strip()[:70]))
    return bad


def main():
    T = load_template()
    cmd = sys.argv[1] if len(sys.argv) > 1 else "--emit"
    raw, data = load_certificate()
    rows, D = scale_rows(raw)
    print(f"certificate: {len(rows)} rows, scaled by D = {D}")
    out, value, nentries, ndistinct, n = emit_sum(rows, T)
    print(f"inhomogeneous list: {nentries} entries, {ndistinct} distinct monomials")
    print(f"closing value: {value}")
    if cmd == "--emit":
        path = HERE / "Sol_S0Sum.lean"
        write_if_changed(path, out)
        print(f"wrote {path} ({len(out.splitlines())} lines, {n} certificate rows)")
        return 0
    if cmd == "--validate":
        checks = [
            ("no sorry", "sorry" not in out),
            ("no admit", "admit" not in out),
            ("the statement is the card's", CARD_STATEMENT.split("\n")[0] in out),
            ("the rows are the certificate", all(
                ("(S6.mk %s," % " ".join(str(k) for k in e)) in out for (e, _w) in rows)),
            ("the closing value", ("have hz : (0 : ℂ) = %s :=" % lean_num(value)) in out),
            ("every proof body is introduced by 'by'", not missing_by(out)),
            ("the denominator is the ten-term sum", sum_lean() in out),
            ("the inhList carries 200 entries", "%d entries" % nentries in out),
        ]
        ok = all(c[1] for c in checks)
        for name, good in checks:
            print(("  OK   " if good else "  FAIL ") + name)
        print("VALIDATION OK" if ok else "VALIDATION FAILED")
        return 0 if ok else 1
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
