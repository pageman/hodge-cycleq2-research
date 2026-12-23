#!/usr/bin/env python3
"""Cluster A (HodgeComputer.CycleQ2) — exact model of the platform's
normal-chart equation, transcribed from the Prove2.me definitions.

Definitions used (verbatim Lean from the platform):
  HodgeComputer.CycleQ2.F              (ae654700)
  HodgeComputer.CycleQ2.A              (ae654700)
  HodgeComputer.NormalChart.normal F   = pderiv 0 F                       (90dac899)
  HodgeComputer.CycleQ2.chartDivergence(5204b2c5)
  HodgeComputer.CycleQ2.sparseSource   (06fd89a4)
  HodgeComputer.CycleQ2.divergenceCarrier (5204b2c5)
  HodgeComputer.CycleQ2.gradedLinear / gradedInhomogeneous (845c2557)
  HodgeComputer.CycleQ2.sixthRootWeight (b273cb89)
  HodgeComputer.CycleQ2.numeratorCharacter (b14981ee)

Target (theorem 127a2775 / 26b82810):
    gradedLinear S W Q = gradedInhomogeneous S
      <=>  chartDivergence S W - F^2 Q  =  - S^2 * sparseSource
      <=>  chartDivergence S W + S^2 * sparseSource  in  (F^2)

chartDivergence S W (Lean, verbatim):

    sum j : Fin 5,
      (normal F ^ 2 * S * pderiv j.succ (W j)
       - normal F * S * pderiv j.succ F * pderiv 0 (W j)
       + (pderiv j.succ F * (S * pderiv 0 (normal F) + normal F * pderiv 0 S)
          - normal F * (S * pderiv j.succ (normal F) + normal F * pderiv j.succ S)) * W j)

NOTE (correction of 2026-12-01): `pderiv j.succ (W j)` is the DERIVATIVE OF THE
POLYNOMIAL W j.  For a monomial X^a in W j its contribution is
a[j+1] * X^(a - e_{j+1}) -- NOT X^(a + e_{j+1}).  An earlier transcription of
this file used the latter and produced summands of degree 24 instead of 22.
The self-check below now compares the column decomposition against a direct
polynomial evaluation of the Lean formula, and asserts the degrees.

All arithmetic is integer: we use Fint = 2F (so Fint^2 = 4 F^2, same ideal) and
src_int = 4 * sparseSource.  Every term of the chart equation then scales by 4
uniformly, so the identity is unchanged.

Reductions: mod F^2 (lex Groebner basis {F^2}, LT = X0^12) and mod F (LT = X0^6).
"""
from itertools import product
from fractions import Fraction as Fr

N = 6
WEIGHTS = (2, 1, 0, 3, 2, 1)          # sixthRootWeight
NVAR = 6

# The degree of the numerators W_j of THIS card (S = X_2^6): 6 + 7 = 13.
# The cubic card (S = X_2^3) uses 10; its scripts pass deg=10 explicitly.
NUM_DEG = 13


# ------------------------------------------------------------------ poly helpers
def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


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
            k = add(m, n)
            out[k] = out.get(k, 0) + c * d
    return {k: v for k, v in out.items() if v}


def pderiv(p, i):
    """Lean `pderiv i p`: sum over monomials of a[i] * X^(a - e_i)."""
    out = {}
    for m, c in p.items():
        if m[i] == 0:
            continue
        mm = list(m)
        mm[i] -= 1
        mm = tuple(mm)
        out[mm] = out.get(mm, 0) + c * m[i]
    return {k: v for k, v in out.items() if v}


def shift(poly, m):
    return {add(k, m): v for k, v in poly.items()}


def mono(powers, coeff=1):
    return {tuple(powers): coeff}


def pdeg(p):
    return max((sum(k) for k in p), default=0)


def char_of(m, mod=6):
    return sum(w * e for w, e in zip(WEIGHTS, m)) % mod


def numerator_character(j):
    """5 + sixthRootWeight (j.succ)   (j : Fin 5, so j+1 in 1..5)"""
    return (5 + WEIGHTS[j + 1]) % 6


# ------------------------------------------------------------------- instance
def build_instance():
    """Fint = 2F with F the cycle-q2 sextic; src_int = 4 * sparseSource.

    F = X0^6 + (1/2) X0^3 X1 X3 X4 + (1/2) X0 X2^3 X3 X5 + X1^6
        + (1/2) X1^3 X2 X4 X5 + X2^6 + X3^6 + X4^6 + X5^6
    so 2F has integer coefficients (1 on the three mixed monomials, 2 on the pure ones).
    """
    F = {}
    for j in range(NVAR):
        F = padd(F, mono([6 if i == j else 0 for i in range(NVAR)]))
    F = padd(F, mono([3, 1, 0, 1, 1, 0], Fr(1, 2)))
    F = padd(F, mono([1, 0, 3, 1, 0, 1], Fr(1, 2)))
    F = padd(F, mono([0, 3, 1, 0, 1, 1], Fr(1, 2)))
    Fint = pscale(2, F)                       # = 2F, integer coefficients
    # sparseSource = -9 X0^6 X1^2 X2^3 X3^2 X4^2 X5 + (1/2) X0 X1^2 X2^6 X3^3 X4^2 X5^2
    src = {(6, 2, 3, 2, 2, 1): -36, (1, 2, 6, 3, 2, 2): 2}   # = 4 * sparseSource
    return Fint, src


def monic(p):
    """Scale p so that the coefficient of its leading monomial is 1.

    The Groebner division below assumes a MONIC divisor: the multiple subtracted
    must cancel the leading term exactly.  With Fint = 2F the leading term of
    Fint^2 is 4*X0^12, so the divisor must be rescaled (the ideal is unchanged).
    Exact rational arithmetic is used (no binary floating point).
    """
    lt = max(p, key=lambda m: (m[0], m))
    lc = p[lt]
    if isinstance(lc, int):
        return {k: Fr(v, lc) for k, v in p.items()}
    return {k: v / lc for k, v in p.items()}


def make_reducer(Fpow):
    """Divide by Fpow (F or F^2) with LT = X0^lt (lex X0 > X1 > ... > X5).

    Fpow must be MONIC in its leading monomial (see `monic`).
    """
    lt = max(m[0] for m in Fpow)
    terms = list(Fpow.items())
    shift12 = (lt, 0, 0, 0, 0, 0)

    def reduce(p):
        cur = dict(p)
        while True:
            high = [m for m in cur if m[0] >= lt]
            if not high:
                break
            for m in high:
                c = cur.get(m)
                if not c:
                    continue
                base = (m[0] - lt,) + m[1:]
                for m2, c2 in terms:
                    nm = add(base, m2)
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


# ------------------------------------------------------------------ the model
class Model:
    def __init__(self, S, deg=NUM_DEG):
        self.deg = deg
        self.Fint, self.src = build_instance()
        F = pscale(Fr(1, 2), self.Fint)        # the rational F
        self.F = F
        self.S = S
        Nm = pderiv(self.Fint, 0)              # = 2 * normal F
        self.Nm = Nm
        self.d0Nm = pderiv(Nm, 0)
        self.Fj = [pderiv(self.Fint, j + 1) for j in range(5)]
        self.Nj = [pderiv(Nm, j + 1) for j in range(5)]
        self.dS = [pderiv(S, i) for i in range(NVAR)]
        self.N2 = pmul(Nm, Nm)
        self.F2 = pmul(self.Fint, self.Fint)
        self.red2 = make_reducer(monic(self.F2))     # = F^2, monic
        self.red1 = make_reducer(monic(self.Fint))    # = F, monic

    # ---- the coefficient of W_j in the j-th summand (Lean, verbatim) -------
    def _Pj(self, j):
        """(d_{j+1}F*(S*d_0 N + N*d_0 S) - N*(S*d_{j+1} N + N*d_{j+1} S))."""
        Nm, N2 = self.Nm, self.N2
        S = self.S
        Pj = padd(pmul(pmul(self.Fj[j], S), self.d0Nm),
                  pmul(pmul(self.Fj[j], Nm), self.dS[0]))
        Pj = psub(Pj, pmul(pmul(Nm, S), self.Nj[j]))
        Pj = psub(Pj, pmul(N2, self.dS[j + 1]))
        return Pj

    # ---- chartDivergence column for a single monomial m of W j ----------------
    def column(self, j, m):
        """4 * (contribution of the monomial m to chartDivergence(S, .)).

        Lean:
          normal F^2 * S * pderiv j.succ (W j)      ->  a[j+1] * X^(a-e_{j+1})
         -normal F * S * d_{j+1} F * pderiv 0 (W j) ->  a[0]   * X^(a-e_0)
          +( ... ) * W j                             ->  the coefficient times X^a
        """
        Nm, N2 = self.Nm, self.N2
        S = self.S
        contrib = {}
        # term 1: N^2 * S * pderiv (j+1) (W j)
        if m[j + 1]:
            mj = list(m)
            mj[j + 1] -= 1
            contrib = padd(contrib,
                           pmul(N2, pmul(S, mono(tuple(mj), m[j + 1]))))
        # term 2: - N * S * d_{j+1} F * pderiv 0 (W j)
        if m[0]:
            m0 = list(m)
            m0[0] -= 1
            contrib = psub(contrib,
                           pmul(pmul(pmul(Nm, S), self.Fj[j]),
                                mono(tuple(m0), m[0])))
        # term 3: ( ... ) * W j
        contrib = padd(contrib, pmul(self._Pj(j), mono(m)))
        return contrib

    # ---- full chartDivergence for a dict W ----------------------------------
    def chart_divergence(self, W):
        """W : list of 5 dicts (monomial -> coefficient).  Returns 4*chartDivergence.

        Evaluated directly from the Lean formula with `pderiv` on polynomials.
        """
        out = {}
        for j in range(5):
            # term 1: N^2 * S * pderiv (j+1) (W j)
            out = padd(out, pmul(self.N2, pmul(self.S, pderiv(W[j], j + 1))))
            # term 2: - N * S * d_{j+1} F * pderiv 0 (W j)
            out = psub(out, pmul(pmul(pmul(self.Nm, self.S), self.Fj[j]),
                                 pderiv(W[j], 0)))
            # term 3: ( ... ) * W j
            out = padd(out, pmul(self._Pj(j), W[j]))
        return out

    # ---- unknowns -----------------------------------------------------------
    def unknowns(self):
        d = [e for e in product(range(self.deg + 1), repeat=NVAR) if sum(e) == self.deg]
        by_char = {}
        for m in d:
            by_char.setdefault(char_of(m), []).append(m)
        cols = []
        for j in range(5):
            for m in by_char.get(numerator_character(j), []):
                cols.append((j, m))
        return cols, by_char

    # ---- reduced systems ----------------------------------------------------
    def build(self, mod=2):
        """Return (cols, rhs) reduced modulo F^mod (2 -> F^2, 1 -> F)."""
        red = self.red2 if mod == 2 else self.red1
        cols, by_char = self.unknowns()
        redcols = [red(self.column(j, m)) for (j, m) in cols]
        # rhs: + S^2 * src   (we test  chartDivergence + S^2 src in (F^2);
        #                    the sign of the rhs is irrelevant for membership)
        rhs = red(pmul(pmul(self.S, self.S), self.src))
        return cols, redcols, rhs, by_char


# --------------------------------------------------------------------- checks
def selfcheck():
    print("== self-check of the transcribed model ==")
    M = Model(mono([0, 0, 3, 0, 0, 0]), deg=10)   # S = X2^3 (the cubic card)
    # 1. sparseSource == (1/2)(N d0 A - A d0 N) with A = X0^2 X1^2 X2^3 X3^2 X4^2 X5
    F = M.F
    Nm = pderiv(F, 0)
    Ainst = {(2, 2, 3, 2, 2, 1): Fr(1)}
    true_src = psub(pmul(Nm, pderiv(Ainst, 0)), pmul(Ainst, pderiv(Nm, 0)))
    true_src = {k: v / 2 for k, v in true_src.items()}
    ok_src = (true_src[(6, 2, 3, 2, 2, 1)] == Fr(-9)
              and true_src[(1, 2, 6, 3, 2, 2)] == Fr(1, 2)
              and len(true_src) == 2)
    print("  sparseSource = (1/2)(N d0 A - A d0 N) :", ok_src)

    # 2. characters
    print("  char(F)      :", sorted({char_of(m) for m in F}))
    print("  char(N)      :", sorted({char_of(m) for m in Nm}))
    print("  char(src)    :", sorted({char_of(m) for m in true_src}))
    print("  numeratorCharacter j=0..4 :",
          [numerator_character(j) for j in range(5)])

    # 3. GENUINE cross-check: the column decomposition must reproduce the
    #    direct polynomial evaluation of the Lean formula.
    cols, by_char = M.unknowns()
    import random
    random.seed(7)
    ok_cols = True
    for _ in range(12):
        j = random.randrange(5)
        m = random.choice(by_char[numerator_character(j)])
        W = [dict() for _ in range(5)]
        W[j][m] = 1
        direct = M.chart_divergence(W)
        col = M.column(j, m)
        if direct != col:
            ok_cols = False
            print("   MISMATCH at j =", j, "m =", m)
    print("  column(j,m) == direct chartDivergence (12 random samples):", ok_cols)

    # 4. degrees: every summand of chartDivergence has degree 22
    degs = set()
    for j in range(5):
        for m in by_char[numerator_character(j)][:40]:
            col = M.column(j, m)
            degs |= {pdeg(col)}
    print("  degrees of the j-th summand :", sorted(degs), "(expect [22])")

    # 5. characters: every summand of chartDivergence has character 1.
    #    CORRECTION (2026-12-01, second round): the old check expected
    #    `numeratorCharacter j`, which came from the wrong sign convention for
    #    pderiv (pderiv REMOVES a factor, so it shifts the character by -w_i).
    #    The measured character of every monomial of every summand is 1.
    ok_char = True
    for j in range(5):
        chi = numerator_character(j)
        for m in by_char[chi][:40]:
            for mm in M.column(j, m):
                if char_of(mm) != 1:
                    ok_char = False
                    print("   CHARACTER MISMATCH j =", j, "monomial", mm,
                          "char =", char_of(mm))
    print("  j-th summand has character 1 (all j) :", ok_char)

    # 6. matrix-vector product == direct chartDivergence (reduced)
    cols, redcols, rhs, by_char = M.build(mod=2)
    ridx = {}
    for c in redcols:
        for m in c:
            ridx.setdefault(m, len(ridx))
    W = [dict() for _ in range(5)]
    picks = [(cols[k][0], cols[k][1]) for k in range(0, len(cols), 97)]
    u = {}
    for idx, (j, m) in enumerate(picks):
        W[j][m] = idx + 1
        u[idx] = idx + 1
    direct = M.red2(M.chart_divergence(W))
    mv = {}
    for idx, (j, m) in enumerate(picks):
        c = u[idx]
        for mm, vv in redcols[[k for k in range(len(cols)) if cols[k] == (j, m)][0]].items():
            mv[mm] = mv.get(mm, 0) + c * vv
    print("  M*u == reduce(chartDivergence) exactly :", mv == direct)
    print("  rhs term count (mod F^2) :", len(rhs))
    print("  reduced system (mod F^2) :", len(ridx), "rows x", len(redcols), "cols")

    # 7. THIS card (S = X2^6): the default degree-13 numerators, 7143
    #    columns, and summands of degree 28.
    M6 = Model(mono([0, 0, 6, 0, 0, 0]))
    cols6, by6 = M6.unknowns()
    degs6 = set()
    for j in range(5):
        for m in by6[numerator_character(j)][:40]:
            degs6 |= {pdeg(M6.column(j, m))}
    print("  S = X2^6: unknowns :", len(cols6), "(expect 7143)")
    print("  S = X2^6: degrees of the j-th summand :", sorted(degs6),
          "(expect [28])")
    ok6 = (len(cols6) == 7143 and sorted(degs6) == [28])
    return ok_src and ok_cols and (mv == direct) and ok6


if __name__ == "__main__":
    selfcheck()
