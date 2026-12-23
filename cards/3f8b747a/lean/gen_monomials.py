#!/usr/bin/env python3
"""Generator for the Lean packaging of card 3f8b747a
(HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible).

The card's ten monomials each need one certificate functional, one set of
activity lemmas and one branch theorem.  The worked example for X_2^3
(cards/3f8b747a/lean/Sol_X2Cubed_template.lean) is the output of the original
pipeline (_gen_s6.py, _gen_pkg4.py, _gen_body4.py), which was lost with the
working directory.  This generator reconstructs it: it mirrors the Lean
monomial-sum algebra (mlmulS, mlpderivS, mlscaleS, contrib, contrib0) in exact
rational arithmetic, emits the certificate data, the activity lemmas and the
closing argument, and reuses the template's own fixed text for everything else.

Fidelity test: regenerating the X_2^3 monomial from the template's own raw
table must reproduce the template byte for byte (see --validate).
"""
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
TEMPLATE = HERE / "Sol_X2Cubed_template.lean"
CERTS = HERE.parent / "certificates"

X_LEAN = "(MvPolynomial.X (R := ℂ) ({i} : Fin 6))"

# --------------------------------------------------------------------- expressions
class Num:
    """A complex literal, printed exactly as the platform writes it."""
    def __init__(self, text):
        self.text = text
    def __str__(self):
        return f"({self.text} : ℂ)"

class Nat:
    """A natural number literal (the derivative multiplicity)."""
    def __init__(self, k):
        self.k = k
    def __str__(self):
        return f"({self.k} : ℕ)"

class Raw:
    """A term printed verbatim, with no type ascription."""
    def __init__(self, text):
        self.text = text
    def __str__(self):
        return self.text

class Mul:
    def __init__(self, a, b):
        self.a, self.b = a, b
    def __str__(self):
        return f"({self.a} * {self.b})"

# --------------------------------------------------------------------- list algebra
def mlmulS(L, M):
    """Lean: mlmulS (n,c)::l M = (M.map ...) ++ mlmulS l M."""
    out = []
    for (n, c) in L:
        for (m, d) in M:
            out.append((tuple(n[k] + m[k] for k in range(6)), Mul(c, d)))
    return out

def mladdS(L, M):
    return list(L) + list(M)

def mlscaleS(c, L):
    """Lean: L.map fun r => (r.1, c * r.2)."""
    return [(e, Mul(c, x)) for (e, x) in L]

def mlpderivS(L, i):
    """Lean: drops terms whose i-th coordinate is zero, multiplies by that coordinate."""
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
    """Lean: contrib (e,c)::l r i = (shift i (r - e), (r_i - e_i) + 1, c) :: ... when e <= r."""
    out = []
    for (e, c) in L:
        if sle(e, r):
            slot = [r[k] - e[k] for k in range(6)]
            slot[i] += 1
            out.append((tuple(slot), (r[i] - e[i]) + 1, c))
    return out

def contrib0(L, r):
    """Lean: contrib0 (e,c)::l r = (r - e, c) :: ... when e <= r."""
    return [(tuple(r[k] - e[k] for k in range(6)), c) for (e, c) in L if sle(e, r)]

# --------------------------------------------------------------------- fixed data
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
    """A rational weight, printed as a complex literal."""
    f = Fraction(f)
    if f.denominator == 1:
        return Num(str(f.numerator))
    return Num(f"{f.numerator} / {f.denominator}")

# --------------------------------------------------------------------- monomials
def mono_expr(exp):
    """The card's own Lean text for a monomial, factors in increasing index order."""
    parts = []
    for i, k in enumerate(exp):
        if k == 0:
            continue
        base = X_LEAN.format(i=i)
        parts.append(base if k == 1 else f"{base} ^ ({k} : ℕ)")
    return " * ".join(parts)

def mono_factors(exp):
    """The non-zero coordinates of a monomial, in increasing index order."""
    return [(i, k) for i, k in enumerate(exp) if k]

def mono_text(exp):
    """The monomial as it is written in the Lean file.

    A product of two or more factors is parenthesised as one block.  The
    rewrite by `S_eq` inserts the monomial as a single factor, so every
    statement that multiplies the monomial from the left (the multipliers, the
    chart divergence) has to group it the same way, or the two sides of the
    goal differ by association rather than by mathematics.  A single power is
    written exactly as the template writes it, so that the worked example
    stays byte for byte identical."""
    if len(mono_factors(exp)) <= 1:
        return mono_expr(exp)
    return "(" + mono_expr(exp) + ")"

def mono_name(exp):
    return " ".join(f"X_{i}" + (f"^{k}" if k > 1 else "") for i, k in enumerate(exp) if k)

def finsupp_of(exp):
    """The Finsupp expression for the monomial, and the simp lemma set it needs."""
    terms = [(i, k) for i, k in enumerate(exp) if k]
    if len(terms) == 1:
        i, k = terms[0]
        return f"Finsupp.single {i} {k}", "simp [sF_apply, s6get]"
    txt = " + ".join(f"Finsupp.single {i} {k}" for i, k in terms)
    return txt, "simp [Finsupp.add_apply, sF_apply, s6get]"

# --------------------------------------------------------------------- template I/O
def load_template():
    return TEMPLATE.read_text()

def block(text, start_marker):
    """The text of a 'def ... := [' ... ']' block, inclusive.

    The block may close on the start line itself (expS does), so the closing
    bracket is looked for line by line."""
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
    """The text from the start marker up to (not including) the end marker."""
    i = text.index(start_marker)
    j = text.index(end_marker, i)
    return text[i:j]
# --------------------------------------------------------------------- generation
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
    """A rational value as it appears in a lemma statement."""
    f = Fraction(f)
    if f == 0:
        return "0"
    if f.denominator == 1:
        return "(%d : ℂ)" % f.numerator
    return "(%d / %d : ℂ)" % (f.numerator, f.denominator)

def s_eq_lemma(exp):
    """The lemma that the denominator is the monomial sum of its exponents.

    A single power is the template's own proof.  A product of two or three
    factors is a different term: the power lemma does not apply, so the
    variables are unfolded into monomials and the product is collected."""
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
    """The rfl-closed activity-resolution lemmas, in the template's order."""
    expS = [(tuple(exp), Num("1"))]
    nExp = mlpderivS(EXP_F, 0)
    hExp = mlmulS(mlmulS(nExp, nExp), expS)
    h2Exp = [mlmulS(mlmulS(nExp, expS), mlpderivS(EXP_F, j + 1)) for j in range(5)]
    brA = mladdS(mlmulS(expS, mlpderivS(nExp, 0)), mlmulS(nExp, mlpderivS(expS, 0)))
    brB = [mladdS(mlmulS(expS, mlpderivS(nExp, j + 1)), mlmulS(nExp, mlpderivS(expS, j + 1))) for j in range(5)]
    cExp = [mladdS(mlmulS(mlpderivS(EXP_F, j + 1), brA), mlmulS(mlscaleS(Raw("(-1)"), nExp), brB[j])) for j in range(5)]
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
    return "  simp only [" + ", ".join(names) + "]"# --------------------------------------------------------------------- certificates
def parse_template_rows():
    """The raw certificate table of the template, recovered from the template itself."""
    T = load_template()
    blk = block(T, "def rows : List (S6 × ℂ) := [")
    rows = []
    for m in re.finditer(r"\(S6\.mk (\d+) (\d+) (\d+) (\d+) (\d+) (\d+), \((-?\d+) : ℂ\)", blk):
        rows.append((tuple(int(m.group(k)) for k in range(1, 7)), Fraction(int(m.group(7)))))
    return rows

def load_json_certificate(J):
    """The shadow_J certificate: the pullback functional and the inhomogeneous exponents."""
    data = json.loads((CERTS / f"shadow_J{J}.json").read_text())
    rows = [(tuple(int(k) for k in r["exp"]), Fraction(r["w"])) for r in data["cert_rows"]]
    return rows, data

def scale_rows(rows):
    """Scale a rational certificate to an integral one, by an even factor.

    The functional may be multiplied by any non-zero scalar: the annihilation of
    the chart columns and of the F^2 multiples is a linear condition, and the
    inhomogeneous value scales with it.  An even factor keeps the closing value
    integral, because it enters the inhomogeneous term with the factor 1/2.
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

# --------------------------------------------------------------------- assembly
def write_if_changed(path, text):
    """Write a generated file only when its content changes.

    A file that is not rewritten keeps its timestamp, so the build log that
    records its compile still stands next to the source it compiled."""
    if path.exists() and path.read_text() == text:
        return False
    path.write_text(text)
    return True

def replace_once(text, old, new):
    n = text.count(old)
    if n != 1:
        raise SystemExit(f"expected 1 occurrence, found {n}: {old[:90]!r}")
    return text.replace(old, new)

def emit_monomial(J, rows, T, scale=1):
    """The Lean file for one monomial, built from the template's own text."""
    cert = json.loads((CERTS / f"shadow_J{J}.json").read_text())
    exp = tuple(int(k) for k in cert["S_exp"])
    s_expr = mono_text(exp)
    tpl_s = "(MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ)"

    m1 = tuple(2 * exp[k] + EXP_SRC[0][0][k] for k in range(6))
    m2 = tuple(2 * exp[k] + EXP_SRC[1][0][k] for k in range(6))
    A = rowsum(rows, m1)
    B = rowsum(rows, m2)
    value = 9 * A - B / 2
    assert value.denominator == 1, (J, value)
    value = int(value)

    out = T
    # (1) the certificate rows
    out = replace_once(out, block(T, "def rows : List (S6 × ℂ) := ["), rows_block(rows))
    # (2) the denominator
    out = replace_once(out, block(T, "def expS : List (S6 × ℂ) := ["), exps_block(exp))
    # (3) the statement of S
    out = replace_once(out, span(T, "lemma S_eq :", "\nset_option maxHeartbeats 4000000"), s_eq_lemma(exp))
    # (4) the two rows that see the inhomogeneous term
    old_rs = span(T, "lemma rowSum_A :", "\n/-! ### The inhomogeneous term as a two-monomial sum. -/")
    new_rs = ("lemma rowSum_A : rowSum rows (%s) = %s := by\n"
              "  simp [rows]\n\n"
              "lemma rowSum_B : rowSum rows (%s) = %s := by\n"
              "  simp [rows]\n") % (s6(m1), lean_num(A), s6(m2), lean_num(B))
    out = replace_once(out, old_rs, new_rs)
    # (5) the inhomogeneous term
    old_inh = span(T, "def inhList : MLS := [", "\nlemma inhomogeneous_eq :")
    head, eq = inh_list(exp)
    out = replace_once(out, old_inh, head + "\n" + eq + "\n")
    # (6) the value of the functional on the inhomogeneous term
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
    # (7) the activity-resolution lemmas
    i_act = T.index("Generated by _gen_pkg4.py")
    i_hdr = T.index("-/\n", i_act) + 4
    i_end = T.index("set_option maxHeartbeats 40000000", i_hdr)
    act = activity_lemmas(rows, exp)
    out = replace_once(out, T[i_hdr:i_end], act + "\n\n")
    # (8) the simp lists of Section 7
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
    # (9) the closing contradiction
    out = replace_once(out, "have hz : (0 : ℂ) = 225921215321919936 :=",
                       f"have hz : (0 : ℂ) = {value} :=")
    # (10) the denominator, everywhere else
    out = out.replace(tpl_s, s_expr)
    # (11) the row count, in the two comments that state it
    out = out.replace("weighted sum of 145 monomial coefficients", f"weighted sum of {n} monomial coefficients")
    out = out.replace("Each of the 145 certificate rows", f"Each of the {n} certificate rows")
    out = out.replace("/-- The 145 certificate rows", f"/-- The {n} certificate rows")
    out = out.replace("/-- The denominator S = X_2^3. -/", f"/-- The denominator S = {mono_name(exp)}. -/")
    bt = chr(96)
    out = out.replace("for " + bt + "S = X_2^3" + bt, "for " + bt + f"S = {mono_name(exp)}" + bt)
    return out

def main():
    T = load_template()
    cmd = sys.argv[1] if len(sys.argv) > 1 else "--validate"
    if cmd == "--validate":
        rows = parse_template_rows()
        got = emit_monomial(3, rows, T)
        want = T
        if got == want:
            print("VALIDATION OK: the regenerated X_2^3 file is byte-identical to the template")
            return 0
        import difflib
        gl, wl = got.split("\n"), want.split("\n")
        diff = list(difflib.unified_diff(wl, gl, "template", "generated", lineterm="", n=1))
        print("VALIDATION FAILED: %d diff lines" % len(diff))
        print("\n".join(diff[:80]))
        return 1
    if cmd == "--emit":
        J = int(sys.argv[2])
        if J == 3:
            rows = parse_template_rows()
        else:
            raw, _cert = load_json_certificate(J)
            rows, D = scale_rows(raw)
            print(f"J={J}: scaled the certificate by {D}")
        out = emit_monomial(J, rows, T)
        path = HERE / f"Sol_mon_J{J}.lean"
        path.write_text(out)
        print(f"wrote {path} ({len(out.splitlines())} lines, {len(rows)} rows)")
        return 0
    if cmd == "--emit-all":
        outdir = Path(sys.argv[2]) if len(sys.argv) > 2 else HERE
        emit_all(outdir)
        return 0
    print(__doc__)
    return 2

# --------------------------------------------------------------------- combined file
CARD_STATEMENT = HERE / "monomials_statement.lean"

def card_statement():
    """The card's own statement, taken verbatim from the statement file."""
    txt = CARD_STATEMENT.read_text()
    i = txt.index("theorem HodgeComputer.CycleQ2.")
    j = txt.index(":= by", i)
    return txt[i:j]

def emit_combined(T, per):
    """One file: the shared preamble, the ten branches, and the card's theorem.

    Each branch is a namespace, so the ten copies of the machinery (the
    functional, the multipliers, the activity lemmas) do not collide, and the
    statement of the card is proved at the root of the file, as the platform
    requires."""
    pre = T[:T.index("-- Generated by _gen_s6.py")]
    out = [pre]
    for J, text in per:
        i = text.index("-- Generated by _gen_s6.py")
        body = text[i:]
        body = body[:body.rindex("end HodgeComputer.CycleQ2")].rstrip("\n")
        body = body.replace("theorem solution :", "theorem no_solution :", 1)
        out.append("namespace Monomial_J%d\n" % J)
        out.append(body + "\n")
        out.append("end Monomial_J%d\n\n" % J)
    out.append("end HodgeComputer.CycleQ2\n\n")
    # the ten branches, in the order of the card's disjunction
    stmt = card_statement()
    name = "theorem HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible"
    out.append("/-! ## Section 8.  The disjunction over the ten monomials. -/\n\n")
    out.append("theorem solution")
    out.append(stmt[len(name):])
    out.append(" := by\n")
    out.append("  rintro ⟨S, W, Q, hS, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq⟩\n")
    out.append("  rcases hS with hk0 | hk1 | hk2 | hk3 | hk4 | hk5 | hk6 | hk7 | hk8 | hk9\n")
    for J in range(10):
        out.append("  · exact Monomial_J%d.no_solution ⟨S, W, Q, hk%d, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq⟩\n" % (J, J))
    return "".join(out)

MOD_HEADER = """import CycleQ2Preamble

set_option autoImplicit false

noncomputable section

open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial
open scoped BigOperators

namespace HodgeComputer.CycleQ2
"""

def emit_modular(T, per, outdir):
    """The same proof, split into modules.

    The single combined file holds the proof terms of all ten branches in one
    elaboration environment; on a machine with five gigabytes of RAM that
    environment does not fit, and the compiler is killed.  The modules carry
    exactly the same declarations in the same namespaces - the preamble once,
    then one module per branch, then the file with the card's statement - so
    the proof that the kernel checks is the same proof, and it is checked with
    the axioms receipt."""
    pre = T[:T.index("-- Generated by _gen_s6.py")]
    write_if_changed(outdir / "CycleQ2Preamble.lean", pre + "\nend HodgeComputer.CycleQ2\n")
    print("mod: preamble, %d lines" % len(pre.splitlines()))
    for J, text in per:
        i = text.index("-- Generated by _gen_s6.py")
        body = text[i:]
        body = body[:body.rindex("end HodgeComputer.CycleQ2")].rstrip("\n")
        body = body.replace("theorem solution :", "theorem no_solution :", 1)
        mod = (MOD_HEADER + "\nnamespace Monomial_J%d\n" % J) + body + \
              "\n\nend Monomial_J%d\n\nend HodgeComputer.CycleQ2\n" % J
        write_if_changed(outdir / ("Sol_mon_J%d.lean" % J), mod)
        print("mod: branch J%d, %d lines" % (J, len(mod.splitlines())))
    imports = "".join("import Sol_mon_J%d\n" % J for J in range(10))
    stmt = card_statement()
    name = "theorem HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible"
    out = [imports, "\nset_option autoImplicit false\n\nnoncomputable section\n\n",
           "open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial\n",
           "open scoped BigOperators\n\n",
           "/-! ## Section 8.  The disjunction over the ten monomials. -/\n\n",
           "theorem solution", stmt[len(name):], " := by\n",
           "  rintro \u27e8S, W, Q, hS, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq\u27e9\n",
           "  rcases hS with hk0 | hk1 | hk2 | hk3 | hk4 | hk5 | hk6 | hk7 | hk8 | hk9\n"]
    for J in range(10):
        out.append("  \u00b7 exact Monomial_J%d.no_solution \u27e8S, W, Q, hk%d, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq\u27e9\n" % (J, J))
    combined = "".join(out)
    write_if_changed(outdir / "Sol_monomials.lean", combined)
    print("mod: combined file, %d lines" % len(combined.splitlines()))

def emit_all(outdir):
    T = load_template()
    per = []
    for J in range(10):
        if J == 3:
            rows = parse_template_rows()
        else:
            raw, _cert = load_json_certificate(J)
            rows, D = scale_rows(raw)
            print("J=%d: certificate scaled by %d" % (J, D))
        text = emit_monomial(J, rows, T)
        write_if_changed(outdir / ("Sol_mon_J%d.lean" % J), text)
        per.append((J, text))
        print("J=%d: %d rows, %d lines" % (J, len(rows), len(text.splitlines())))
    combined = emit_combined(T, per)
    write_if_changed(outdir / "Sol_monomials.lean", combined)
    print("combined file: %d lines" % len(combined.splitlines()))
    moddir = HERE / "mod"
    moddir.mkdir(parents=True, exist_ok=True)
    emit_modular(T, per, moddir)


if __name__ == "__main__":
    sys.exit(main())
