# Card cbdcdbc9 — the rational certificate for S = X_2^6

Card: HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible
Card id: cbdcdbc9-3698-53f6-b431-49d4c4342407
Issue: https://github.com/pageman/hodge-cycleq2-research/issues/2

## The statement

    theorem HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible :
      ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
        S = (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (6 : ℕ) ∧
        S ≠ 0 ∧ S.IsHomogeneous 6 ∧ S.totalDegree = 6 ∧
        IsRelPrime F S ∧
        (∀ j, (W j).IsHomogeneous (6 + 7)) ∧
        Q.IsHomogeneous (2 * 6 + 4) ∧
        IsCharacter 0 (S : AmbientPoly 5) ∧
        IsCharacter 1 (Q : AmbientPoly 5) ∧
        (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) ∧
        gradedLinear S W Q = gradedInhomogeneous S

i.e. for the denominator S = X_2^6 there are no numerators W 0 .. W 4 of
degree 13 in the characters `numeratorCharacter j`, and no quotient Q of
degree 16 in character 1, with

    chartDivergence(S, W) - F^2 Q = - S^2 * sparseSource.

## What the card's own prior work got wrong

Two claims in the issue text do not survive checking, and both had to be
replaced before the card could be proved:

1. **The rank figure is false.**  The issue claims that the reduced chart
   matrix A (15424 × 7143) has rank 7143 over F101 — the column count — and
   that the right-hand side is outside its image.  Measured exactly over
   F101, F7 and F13, the rank is **5005**, not 7143, and the right-hand side
   is indeed outside the image (`elimination/rank_f101.json`).  A rank of
   7143 would mean the columns are linearly independent; they are not.

2. **The inference from the finite field to the rationals is invalid.**  The
   issue treats a certificate over F101 as a certificate of infeasibility
   over ℚ.  That does not follow: the system M x = b with M = [p] and b = 1
   has no solution over F_p and has the solution x = 1/p over ℚ.  A modular
   certificate only proves infeasibility over ℚ_p for the primes where the
   denominators do not vanish, and says nothing about ℚ by itself.

So the card's prior "certificate" was not a proof, and the rank number in it
was wrong.  The theorem itself, however, is true, and this attempt proves
it with a certificate over ℚ.

## The system

The card's model (`model/cq2.py`, transcribed from the platform's Lean
definitions) reduces the chart equation modulo F^2.  The unknown W j are the
degree-13 monomials of character `numeratorCharacter j`; the chart column
for (j, m) is

    normal F^2 * S * pderiv (j+1) (X^m)  -  normal F * S * (d_{j+1} F) * pderiv 0 (X^m)  +  P_j * X^m

with P_j = (d_{j+1} F)(S d_0 N + N d_0 S) - N (S d_{j+1} N + N d_{j+1} S), N = normal F and
d_0 S = 0.  Every column is homogeneous of degree 28 and of character 1.

    rows (monomials of degree 28)        15424
    columns (the unknown W j)              7143
    non-zero entries                      224848
    common denominator of the entries          4
    right-hand side                     two monomials:
       X0^6 X1^2 X2^15 X3^2 X4^2 X5    value -144
       X0  X1^2 X2^18 X3^3 X4^2 X5^2   value    8

(`elimination/system_f101.json`, rebuilt from the model by
`elimination/eliminate.py` in 4 s; the two right-hand-side rows are 4885 and
4888.)

## The certificate, and how it was found

A functional ψ on the raw degree-28 polynomials that annihilates every
column of the chart system and every multiple of F^2, but not the
right-hand side, proves the claim: a solution of the chart equation would
give 0 = ψ(-S^2 sparseSource) ≠ 0.

The chain that produced it has four steps, each with its own script and log.

### 1. A modular relation (F101)

`elimination/sparse_null_f101.py` sweeps the residual of the right-hand-side
row 4885 against the other rows and expresses it in the span of 429 of them
over F101.  The relation is checked against **all 7143** equations, not
against a summary number: 0 failures, and the pairing with the right-hand
side is 75 ≠ 0 mod 101.

### 2. The same relation, exactly over ℚ

This is the step the issue's argument was missing.  `elimination/exact_relation.py`
takes the 429 equations of the pivot equations of an F101 elimination (so the
429 × 429 matrix they give is nonsingular modulo 101 and hence nonsingular
over ℚ) and solves that square system **exactly**, with a fraction-free
elimination with content removal.  The solution is then checked against all
7143 equations in exact rational arithmetic:

    equations checked: 7143, failures: 0
    VERDICT: PASS -- the target row is in the rational span of the support
    common denominator: 124 digits

So the modular relation *does* lift: the right-hand side row 4885 is a
rational combination of 429 other rows of the matrix, with rational
coefficients.  The rank of the system is 5005 over each of the primes
measured, F101, F7 and F13 (`elimination/rank_f101.json`, `rank_f7.json`,
`rank_f13.json`); the rank over ℚ is not measured here, and is not needed:
the certificate is a solution of a 429 x 429 subsystem over ℚ, checked against
all 7143 equations in exact rational arithmetic.  The left null space over
those primes has dimension 15424 - 5005.

### 3. The pullback: from the reduced system to the raw polynomial ring

λ is the functional on the reduced rows (425 non-zero rows, λ_4885 = 1).  The
certificate the Lean proof needs is a functional on the *raw* degree-28
polynomials, and it is the pullback

    omega = rho^T lambda        (rho = reduction modulo F^2)

because then

    <omega, column> = lambda . rho(column) = 0   (the chart condition),
    <omega, F^2 Q>  = lambda . rho(F^2 Q)  = 0   (the descent condition),
    <omega, rhs>    = lambda . rho(rhs)    != 0.

The descent condition — that ψ annihilates *every* multiple of F^2, not just
the ones that occur — comes for free this way.  `elimination/pullback.py`
computes ω exactly, over all 237336 degree-28 monomials, and writes
`elimination/certificate.json`.

    omega: 715 non-zero raw monomials, common denominator 124 digits
    omega(rhs) = 6369770552932251624205108164482705378013801383328369627400873294963790082494856907684938942381528
                / 706890543246273740725145703412104344206955175830178529448752802894211341730939459913383203635835

### 4. The exact re-verification

`elimination/verify_certificate.py` does not reuse any of the above: it
reads only the certificate table and the platform model, and checks in exact
rational arithmetic that

  * the model's column equals the direct evaluation of the Lean formula
    (40 random columns),
  * every column is homogeneous of degree 28 and of character 1 (120 columns),
  * the certificate annihilates **all 7143** columns,
  * the certificate annihilates **every** multiple of F^2 (every degree-16
    monomial v: sum_f c_f omega(v+f) = 0; 291 coupling points are hit),
  * the right-hand side value is non-zero and equals the recorded one.

Log: `elimination/verify_certificate.log`.

## The Lean packaging

`lean/gen_card2.py` is card 3f8b747a's generator, reduced to the single
denominator X_2^6 and fed by this card's certificate.  It mirrors the Lean
monomial-sum algebra in exact rational arithmetic, emits the certificate
table, the activity lemmas (`contrib hExp`, `contrib (h2Exp j)`, `contrib0 (cExp j)`,
`contrib0 f2Exp`) and the closing argument, and reuses the template's fixed
text for everything else.  Its fidelity test is `python3 gen_card2.py --validate`
(VALIDATION OK).

    lean/Sol_X2Sixth.lean     13210 lines, 715 certificate rows

The closing value (9 * rowSum at the first right-hand-side monomial -
rowSum at the second / 2) is

    -9060649230902778803412472624834853305829578527118920612028148953366645546036994465986724434174757462789849864519217315840000

which is non-zero, and that is what closes the theorem.

The traps of this packaging - the 5 GB ceiling, the module cut, the file-scoped
`set_option` budgets, the namespace-end trap, the root-theorem rule, the
`lake env` cost, the generator's `:=`+tactic parse error - are recorded in
the agent's own memory as the topic `cycleq2-lean-packaging`, and mirrored
in the topic `research-study-production-pipeline`.

## The Lean build

The file does not compile in one piece on this machine.  The single-file
build (`lean/build_card2.sh`, one compile of the file with the axiom receipt
appended) was killed by the 5 GB memory limit after 20m16s:

    real    20m16.629s
    user    13m46.884s
    === exit status: 137 ===

Exit status 137 is 128 + SIGKILL: the kernel's own log says
`oom-kill:constraint=CONSTRAINT_MEMCG ... task=lean`.  That is a memory
limit, not a proof error - the compiler was still elaborating, and it printed
no error message.  The log is kept (`lean/build/lean_Sol_X2Sixth.log`).

The same declarations are therefore compiled in twelve modules (`lean/mod/`,
cut by `lean/package_modular.py`):

    CycleQ2Preamble.lean   the definitions, the certificate table, the monomial algebra
    Sol_X2Sixth_act1..4.lean   the 11440 activity-resolution lemmas
    Sol_X2Sixth_close_j0..j4.lean  the five heavy Section 7 lemmas, one module each
    Sol_X2Sixth_close.lean the vanishing of the functional on the chart divergence
    Sol_X2Sixth.lean       the card's statement, with the axiom receipt

Each module carries the same namespaces and the same `set_option` budgets as
the section of the single file it was cut from (`set_option` is file-scoped,
so the split has to carry them over by hand), and the modules are compiled
with the same Lean binary and the same Mathlib.  The proof the kernel checks
is the proof of the single file.

The modular build is green.  Every module compiles with exit status 0 and no
error, and the module that carries the card's statement prints the axiom
receipt:

    'HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible'
    depends on axioms: [propext, Classical.choice, Quot.sound]

which is exactly the allowance the loop makes: no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`, no `sorry`, no `admit`.  The per-module
exit statuses and wall clocks are in `lean/build/build_summary.md`; the raw
console record, including the failed attempts, is in `lean/build/build_mod.log`.

Two things had to be fixed in the cut, and both were found by the compiler,
not by inspection:

  * the first cut of the close module carried the single file's own
    `end HodgeComputer.CycleQ2` *and* the module's, and the statement module
    carried that `end` without ever opening the namespace - Lean reported
    "contains too many components" in both cases;
  * the five heavy lemmas of Section 7 were still one elaboration
    environment, which is what does not fit in 5 GB.  They are now one module
    each (`Sol_X2Sixth_close_j0 .. j4`), which is what brought the build
    inside the limit.

The generator emits the whole file as one; the cut is made by
`lean/package_modular.py`, so the single file and the modules cannot drift.

## The independent verification

Two independent rounds were run, by a verifier that is a separate agent with
its own code path: it transcribes the platform's Lean definitions itself,
computes the chart columns from them, and never reuses the producer's
elimination or slot arithmetic.  All of its arithmetic is exact rational
arithmetic.  `independent/` holds round 1 (`VERDICT.md` and its checkers),
`independent2/` holds round 2 (`VERDICT2.md` and its checkers, including its
own Lean builds).

    round 1: VERDICT: PASS - 66 checks, 66 passed, 0 failed
    round 2: VERDICT: PASS - 108 checks, 108 passed, 0 failed
             (a) the mathematics and the faithfulness of the Lean artefact: PASS
             (b) the Lean compile evidence: exit 0 for every module and the
                 axiom receipt: PASS

Round 2 also reproduced the axiom receipt with its own Lean invocation on
its own copy of the package, checked that the generator regenerates the
delivered `lean/Sol_X2Sixth.lean` byte for byte, checked that the modular
packaging carries the same 11547 declarations with the same statements and
the same proof bodies as the monolith, and scanned all 14 `.lean` files of
the package for `sorry` and `admit`.

What the verification establishes, in the verifier's own words:

  * the transcription is faithful to the platform's Lean (F, sparseSource,
    pderiv, the weights, the characters, `char_of` on all 8568 degree-13
    monomials), and the model's column is exactly 4x its column on all 7143
    columns;
  * the chart system is the right one: for all 7143 columns its decomposed
    column equals the direct evaluation of Lean's `chartDivergence`;
  * the certificate annihilates all 7143 columns and all 20349 degree-16
    multipliers of F^2 (291 non-trivial coupling points), exactly, and does
    not annihilate `-S^2 * sparseSource`;
  * the 11440 generated data lemmas of the Lean file match its own
    re-derivation of the platform's definitions, in order and with the same
    values;
  * the rank of A over F101 is 5005 by its own sparse Gaussian elimination,
    so the card's claim of 7143 is false - and the mod-101 relation is a
    valid Farkas certificate over F101 (`omega^T A = 0`, `omega.b = 4`,
    non-zero), but the delivered certificate does not depend on it: it is
    over the rationals.

The discrepancies it reported, and what happened to them:

  D1  `model/cq2.py` had the cubic card's degree-10 unknowns hard-wired.
      Fixed: the degree is a parameter and the default is this card's 13;
      the model now self-checks at 7143 unknowns of degree 28.  The
      elimination chain was re-run afterwards and reproduced
      `system_f101.json` byte for byte.
  D2  the issue's rank figure (7143) is false.  Not fixable here - it is a
      statement change, left to the human.
  D3  the issue's mod-p to rational inference is invalid.  Same.
  D4  `rank_f101.json` held the F13 run.  Fixed: the script now writes
      `rank_f<p>.json`, and all three primes were measured (5005, and
      `rank[A|b] = 5006`, over F101, F7 and F13).
  D5  `eliminate.py`'s docstring repeated the false rank claim and a
      non-existent "witness row 7144".  Fixed.
  D6  two doc comments in the Lean file said "degree 22" (the cubic
      card's figure) where the rows are of degree 28.  Fixed in the
      generator; the code itself was always right.
  D7  three scalings of the same functional are in play (the certificate's
      rational weights, the Lean table's even multiple of them, and the
      model's factor 4).  They are recorded, not errors.
  D8  the failed intermediate attempts are left in `elimination/` with their
      logs, so the route is readable.
  D9  the monolithic build is killed by the memory limit - see above.
  D10 the package moved under the verifier (it was fixing D1-D6 while the
      verifier ran); the verifier recorded the sha256 of every file it
      certified, and the final verification pass was re-run on the final
      files.

Round 2 found three more packaging defects, all of them in the modular cut
and all of them closed: the close module closed its namespace twice, the
build driver's statement step pointed at a file that does not exist, and the
statement module carried a stray `end HodgeComputer.CycleQ2`.  It also
reported three minor open items, all of them closed here: the monolithic
copy kept next to the OOM log was stale (it is refreshed from the current
source now), the README claimed a rank over ℚ that is never measured (the
ranks are measured over F101, F7 and F13, and the rational certificate does
not need the rational rank), and the build-result placeholder was unfilled.
## Files

  model/cq2.py                 the platform model (transcribed from the Lean definitions)
  elimination/eliminate.py     rebuilds the reduced system from the model
  elimination/system_f101.json the 15424 × 7143 matrix and the right-hand side
  elimination/rank_f101.py     the rank over a prime, and whether b is outside the image
  elimination/rank_f101.json   rank 5005 over F101; b outside the image
  elimination/rank_f7.json     the same over F7
  elimination/rank_f13.json    the same over F13
  elimination/sparse_null_f101.py  the modular relation (429 rows), checked on all 7143 equations
  elimination/selected_rows.json   the 429 rows of that relation
  elimination/exact_relation.py    the exact rational solve of the same relation
  elimination/exact_relation_4885.json  its verdict: PASS, 0 failures
  elimination/exact_relation_4885.log  its log
  elimination/pullback.py      the pullback omega = rho^T lambda
  elimination/pullback.log     its log
  elimination/certificate.json the certificate table the Lean proof reads
  elimination/verify_certificate.py  the independent exact re-verification
  elimination/verify_certificate.log its log
  elimination/descent_check.py, elimination/descent_check.log
       the descent condition on its own (a second code path)
  elimination/float_consistency.py, elimination/pursuit.py, elimination/diag.py,
  elimination/exact_null.py, elimination/debug_solve.py, elimination/pivot_and_solve.py
       the diagnostics of the searches that failed, kept with their logs so
       that the route that worked is readable
  lean/gen_card2.py            the generator
  lean/Sol_X2Sixth.lean        the emitted Lean file
  lean/build_card2.sh          the build harness (one compile, axiom receipt included)
  lean/build_mod2.sh           the modular build harness (twelve modules, resumable)
  lean/package_modular.py      the cut of the single file into the modules
  lean/mod/                    the twelve modules that were compiled
  lean/build/                  the build logs, monolithic and modular
  lean/build/build_summary.md  the per-module exit statuses, in one table
  independent/                 the first independent round
  independent2/                the second independent round

## Environment

Lean 4.33.1 (the prove2.me default for this environment) with Mathlib at
0df444a360eaa60ab8c11dca51a86af692955474; all arithmetic in this package is
exact rational arithmetic (fractions.Fraction, integer fraction-free
elimination), no floating point in any check that decides anything.

Note on the card text: the issue states Lean 4.34.1 with Mathlib at
0df444a360eaa60ab8c11dca51a86af692955474.  The pinned environment here, and
the platform default recorded in the project lakefile, is Lean 4.33.1 with
that same Mathlib commit.  The 4.34.1 in the card text is a transcription
slip and is flagged for correction — the same flag as card 3f8b747a.
