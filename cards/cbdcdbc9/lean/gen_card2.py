#!/usr/bin/env python3
"""Generator for the Lean packaging of card cbdcdbc9
(HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible).

It is card 3f8b747a's generator, reduced to the single denominator X_2^6 and
fed by this card's own certificate (elimination/certificate.json, the rational
left null vector of the reduced chart system).

The generator mirrors the Lean monomial-sum algebra (mlmulS, mlpderivS,
mlscaleS, contrib, contrib0) in exact rational arithmetic, emits the
certificate data, the activity lemmas and the closing argument, and reuses
the template's own fixed text for everything else.

    python3 gen_card2.py --validate   regenerate the file and check it against
                                      the template's structure
    python3 gen_card2.py --emit       write Sol_X2Sixth.lean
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
S_EXP = (0, 0, 6, 0, 0, 0)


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
        self.a = a
        self.b = b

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


def mono_expr(exp):
    parts = []
    for i, k in enumerate(exp):
        if k == 0:
            continue
        base = X_LEAN.format(i=i)
        parts.append(base if k == 1 else f"{base} ^ ({k} : ℕ)")
    return " * ".join(parts)


def mono_factors(exp):
    return [(i, k) for (i, k) in enumerate(exp) if k]


def mono_text(exp):
    if len(mono_factors(exp)) <= 1:
        return mono_expr(exp)
    return "(" + mono_expr(exp) + ")"


def mono_name(exp):
    return " ".join(f"X_{i}" + (f"^{k}" if k > 1 else "") for i, k in enumerate(exp) if k)


def finsupp_of(exp):
    terms = [(i, k) for (i, k) in enumerate(exp) if k]
    if len(terms) == 1:
        i, k = terms[0]
        return f"Finsupp.single {i} {k}", "simp [sF_apply, s6get]"
    txt = " + ".join(f"Finsupp.single {i} {k}" for i, k in terms)
    return txt, "simp [Finsupp.add_apply, sF_apply, s6get]"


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


def s6(exp):
    return "S6.mk " + " ".join(str(k) for k in exp)


def rows_block(rows):
    body = []
    for (e, w) in rows:
        body.append("  (%s, %s)" % (s6(e), frac_lean(w)))
    return "def rows : List (S6 × ℂ) := [\n" + ",\n".join(body) + "]\n"


def exps_block(exp):
    return "def expS : List (S6 × ℂ) := [\n  (%s, (1 : ℂ))]\n" % s6(exp)


def lean_num(f):
    f = Fraction(f)
    if f == 0:
        return "0"
    if f.denominator == 1:
        return "(%d : ℂ)" % f.numerator
    return "(%d / %d : ℂ)" % (f.numerator, f.denominator)


def s_eq_lemma(exp):
    fs, simp = finsupp_of(exp)
    if len(mono_factors(exp)) <= 1:
        return ("lemma S_eq : %s = mlsumS expS := by\n"
                "  have h1 : %s = sF (%s) := by\n"
                "    apply Finsupp.ext; intro j\n"
                "    fin_cases j <;> %s\n"
                "  simp only [MvPolynomial.X_pow_eq_monomial]\n"
                "  simp only [mlsumS, expS, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]\n"
                "  rw [h1]" % (mono_text(exp), fs, s6(exp), simp))
    has_pow = any(k > 1 for (_i, k) in mono_factors(exp))
    pow_step = "  simp only [MvPolynomial.X_pow_eq_monomial]\n" if has_pow else ""
    return ("lemma S_eq : %s = mlsumS expS := by\n"
            "  have h1 : %s = sF (%s) := by\n"
            "    apply Finsupp.ext; intro j\n"
            "    fin_cases j <;> %s\n"
            "%s"
            "  simp only [MvPolynomial.X]\n"
            "  simp only [MvPolynomial.monomial_mul, mul_one, one_mul]\n"
            "  simp only [mlsumS, expS, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]\n"
            "  rw [h1]" % (mono_text(exp), fs, s6(exp), simp, pow_step))


def rowsum(rows, m):
    return sum((w for (e, w) in rows if tuple(e) == tuple(m)), Fraction(0))


def inh_list(exp):
    m1 = tuple(2 * exp[k] + EXP_SRC[0][0][k] for k in range(6))
    m2 = tuple(2 * exp[k] + EXP_SRC[1][0][k] for k in range(6))
    body = ("  (%s, (((1 : ℂ) * (1 : ℂ)) * (-9 : ℂ))),\n"
            "  (%s, (((1 : ℂ) * (1 : ℂ)) * (2⁻¹ : ℂ)))]") % (s6(m1), s6(m2))
    head = "def inhList : MLS := [\n%s\n" % body
    two = s6(tuple(2 * k for k in exp))
    eq = ("lemma inhList_eq : mlsumS (mlmulS (mlmulS expS expS) expSrc) = mlsumS inhList := by\n"
          "  rw [show mlmulS expS expS = [(%s, (1 : ℂ) * (1 : ℂ))] from rfl]\n"
          "  rw [show mlmulS [(%s, (1 : ℂ) * (1 : ℂ))] expSrc = inhList from rfl]") % (two, two)
    return head, eq


def activity_lemmas(rows, exp):
    expS = [(tuple(exp), Num("1"))]
    nExp = mlpderivS(EXP_F, 0)
    hExp = mlmulS(mlmulS(nExp, nExp), expS)
    h2Exp = [mlmulS(mlmulS(nExp, expS), mlpderivS(EXP_F, j + 1)) for j in range(5)]
    brA = mladdS(mlmulS(expS, mlpderivS(nExp, 0)), mlmulS(nExp, mlpderivS(expS, 0)))
    brB = [mladdS(mlmulS(expS, mlpderivS(nExp, j + 1)), mlmulS(nExp, mlpderivS(expS, j + 1))) for j in range(5)]
    cExp = [mladdS(mlmulS(mlpderivS(EXP_F, j + 1), brA),
                    mlmulS(mlscaleS(Raw("(-1)"), nExp), brB[j])) for j in range(5)]
    f2Exp = mlmulS(EXP_F, EXP_F)

    groups = []
    for i in range(1, 6):
        g = []
        for (idx, (e, _w)) in enumerate(rows):
            lst = contrib(hExp, tuple(e), i)
            body = ", ".join("(%s, %d, %s)" % (s6(slot), mult, coef) for (slot, mult, coef) in lst)
            g.append("lemma contrib_hExp_%d_%d : contrib hExp (%s) %d = [%s] := by rfl" % (i, idx, s6(e), i, body))
        groups.append(g)
    for j in range(5):
        g = []
        for (idx, (e, _w)) in enumerate(rows):
            lst = contrib(h2Exp[j], tuple(e), 0)
            body = ", ".join("(%s, %d, %s)" % (s6(slot), mult, coef) for (slot, mult, coef) in lst)
            g.append("lemma contrib_h2Exp%d_0_%d : contrib (h2Exp %d) (%s) 0 = [%s] := by rfl" % (j, idx, j, s6(e), body))
        groups.append(g)
    for j in range(5):
        g = []
        for (idx, (e, _w)) in enumerate(rows):
            lst = contrib0(cExp[j], tuple(e))
            body = ", ".join("(%s, %s)" % (s6(slot), coef) for (slot, coef) in lst)
            g.append("lemma contrib0_cExp%d_%d : contrib0 (cExp %d) (%s) = [%s] := by rfl" % (j, idx, j, s6(e), body))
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
    """The certificate: the raw monomials and the scaled integer weights."""
    data = json.loads(CERT.read_text())
    den = int(data["denominator"])
    rows = []
    for r, (exp, w) in data["rows"].items():
        rows.append((tuple(int(k) for k in exp), Fraction(int(w), den)))
    rows.sort()
    return rows, data


def scale_rows(rows):
    """Scale a rational certificate to an integral one, by an even factor.

    The functional may be multiplied by any non-zero scalar: the annihilation
    of the chart columns and of the F^2 multiples is a linear condition, and
    the inhomogeneous value scales with it.  An even factor keeps the closing
    value integral, because it enters the inhomogeneous term with the factor
    1/2.
    """
    den = 1
    for (_e, w) in rows:
        den = den * w.denominator // _gcd(den, w.denominator)
    D = 2 * den
    return [(e, w * D) for (e, w) in rows], D


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


CARD_STATEMENT = """theorem HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible :
    ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S = (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (6 : ℕ) ∧
      S ≠ 0 ∧ S.IsHomogeneous 6 ∧ S.totalDegree = 6 ∧
      IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (6 + 7)) ∧
      Q.IsHomogeneous (2 * 6 + 4) ∧
      IsCharacter 0 (S : AmbientPoly 5) ∧
      IsCharacter 1 (Q : AmbientPoly 5) ∧
      (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) ∧
      gradedLinear S W Q = gradedInhomogeneous S"""


def emit_card2(rows, T):
    """The Lean file for the denominator X_2^6, built from the template."""
    exp = S_EXP
    s_expr = mono_text(exp)
    tpl_s = "(MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ)"

    m1 = tuple(2 * exp[k] + EXP_SRC[0][0][k] for k in range(6))
    m2 = tuple(2 * exp[k] + EXP_SRC[1][0][k] for k in range(6))
    A = rowsum(rows, m1)
    B = rowsum(rows, m2)
    value = 9 * A - B / 2
    assert value.denominator == 1, value
    value = int(value)

    out = T
    out = replace_once(out, block(T, "def rows : List (S6 × ℂ) := ["), rows_block(rows))
    out = replace_once(out, block(T, "def expS : List (S6 × ℂ) := ["), exps_block(exp))
    out = replace_once(out, span(T, "lemma S_eq :", "\nset_option maxHeartbeats 4000000"), s_eq_lemma(exp))
    old_rs = span(T, "lemma rowSum_A :", "\n/-! ### The inhomogeneous term as a two-monomial sum. -/")
    new_rs = ("lemma rowSum_A : rowSum rows (%s) = %s := by\n  simp [rows]\n\n"
              "lemma rowSum_B : rowSum rows (%s) = %s := by\n  simp [rows]\n") % (
                  s6(m1), lean_num(A), s6(m2), lean_num(B))
    out = replace_once(out, old_rs, new_rs)
    old_inh = span(T, "def inhList : MLS := [", "\nlemma inhomogeneous_eq :")
    head, eq = inh_list(exp)
    out = replace_once(out, old_inh, head + "\n" + eq + "\n")
    old_psi = span(T, "lemma psi_inhomogeneous :", "\nset_option maxHeartbeats 20000000")
    new_psi = ("lemma psi_inhomogeneous :\n"
               "    psi (gradedInhomogeneous (%s))\n"
               "      = %d := by\n"
               "  rw [inhomogeneous_eq]\n"
               "  rw [psi_asN]\n"
               "  rw [psi_neg]\n"
               "  rw [inhList_eq]\n"
               "  simp only [mlsumS, inhList, List.map_cons, List.sum_cons, List.sum_nil, List.map_nil]\n"
               "  simp only [psi_add]\n"
               "  simp only [psi_zero]\n"
               "  simp only [psi_monomial]\n"
               "  simp only [rowSum_A, rowSum_B]\n"
               "  ring") % (s_expr, value)
    out = replace_once(out, old_psi, new_psi)
    i_act = T.index("Generated by _gen_pkg4.py")
    i_hdr = T.index("-/\n", i_act) + 4
    i_end = T.index("set_option maxHeartbeats 40000000", i_hdr)
    act = activity_lemmas(rows, exp)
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
                       f"have hz : (0 : ℂ) = {value} :=")
    out = out.replace(tpl_s, s_expr)
    out = out.replace("weighted sum of 145 monomial coefficients", f"weighted sum of {n} monomial coefficients")
    out = out.replace("Each of the 145 certificate rows", f"Each of the {n} certificate rows")
    out = out.replace("/-- The 145 certificate rows", f"/-- The {n} certificate rows")
    out = out.replace("/-- The denominator S = X_2^3. -/", f"/-- The denominator S = {mono_name(exp)}. -/")
    # the certificate rows are homogeneous of degree 2*deg(S) + 16 (28 here,
    # 22 for the cubic card): the template carries the cubic figure
    rowdeg = 2 * sum(exp) + 16
    out = out.replace("a degree-22 exponent", "a degree-%d exponent" % rowdeg)
    out = out.replace("monomial coefficients in degree 22",
                      "monomial coefficients in degree %d" % rowdeg)
    bt = chr(96)
    out = out.replace("for " + bt + "S = X_2^3" + bt, "for " + bt + f"S = {mono_name(exp)}" + bt)
    # The card's own statement, at the ROOT of the file (outside the
    # namespace): inside `namespace HodgeComputer.CycleQ2` a dotted name
    # `HodgeComputer.CycleQ2.foo` would be resolved relatively and the
    # declaration would carry the doubled name
    # `HodgeComputer.CycleQ2.HodgeComputer.CycleQ2.foo`.  The names the proof
    # uses are still in scope, because the file opens the namespace at the top.
    i = out.index("/-! ### The theorem. -/")
    j = out.index("end HodgeComputer.CycleQ2", i)
    tblock = out[i:j]
    out = out[:i] + out[j:]
    k = tblock.index(":= by")
    newblock = "/-! ### The theorem. -/\n\n" + CARD_STATEMENT + tblock[k:]
    out = out.rstrip("\n") + "\n\n" + newblock
    # the degrees in the statement of the template's proof
    out = out.replace("(∀ j, (W j).IsHomogeneous (3 + 7))", "(∀ j, (W j).IsHomogeneous (6 + 7))")
    out = out.replace("Q.IsHomogeneous (2 * 3 + 4)", "Q.IsHomogeneous (2 * 6 + 4)")
    out = out.replace("S.IsHomogeneous 3 ∧ S.totalDegree = 3", "S.IsHomogeneous 6 ∧ S.totalDegree = 6")
    return out


TACTIC_HEAD = re.compile(
    r"^\s+(simp|simp only|simp_all|ring|ring_nf|rfl|norm_num|decide|native_decide|omega|"
    r"exact|apply|intro|rintro|rw|refine|constructor|tauto|trivial|contradiction|aesop|"
    r"grind|rcases|rcasesr|obtain|cases|induction)\b")


def missing_by(text):
    """Top-level `lemma`/`def` headers whose body is a bare tactic.

    `:=` followed by a tactic without `by` is a parse error (the tactic is
    read as a term), and the Lean compiler is the only thing that catches
    it -- so the generator checks for it itself.
    """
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
    print(f"certificate: {len(rows)} rows, scaled by {D}")
    out = emit_card2(rows, T)
    if cmd == "--emit":
        path = HERE / "Sol_X2Sixth.lean"
        write_if_changed(path, out)
        print(f"wrote {path} ({len(out.splitlines())} lines, {len(rows)} rows)")
        return 0
    if cmd == "--validate":
        checks = [
            ("no sorry", "sorry" not in out),
            ("no admit", "admit" not in out),
            ("the statement is the card's", CARD_STATEMENT.split("\n")[0] in out),
            ("the rows are the certificate", all(
                ("(S6.mk %s," % " ".join(str(k) for k in e)) in out for (e, _w) in rows)),
            ("the closing value", ("have hz : (0 : ℂ) = %d :=" % int(
                9 * rowsum(rows, tuple(2 * S_EXP[k] + EXP_SRC[0][0][k] for k in range(6)))
                - rowsum(rows, tuple(2 * S_EXP[k] + EXP_SRC[1][0][k] for k in range(6))) / 2)) in out),
            ("every proof body is introduced by `by`", not missing_by(out)),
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
