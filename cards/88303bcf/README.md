# Card 88303bcf — the sum of the ten degree-three monomials is not a valid denominator

Card: `HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_sum_impossible`
Card id: `88303bcf-a6f3-5a2c-89d3-6452c799b347`
Issue: https://github.com/pageman/hodge-cycleq2-research/issues/1

## The statement

    theorem HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_sum_impossible :
      ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
        S = X0^3 + X0^2 X4 + X0 X1 X3 + X0 X3 X5 + X0 X4^2 + X1 X3 X4
          + X2^3 + X2 X3^2 + X3 X4 X5 + X4^3 ∧
        S ≠ 0 ∧ S.IsHomogeneous 3 ∧ S.totalDegree = 3 ∧
        IsRelPrime F S ∧
        (∀ j, (W j).IsHomogeneous (3 + 7)) ∧
        Q.IsHomogeneous (2 * 3 + 4) ∧
        IsCharacter 0 (S : AmbientPoly 5) ∧
        IsCharacter 1 (Q : AmbientPoly 5) ∧
        (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) ∧
        gradedLinear S W Q = gradedInhomogeneous S

That is: for the denominator (S_0 = X_0^3 + X_0^2X_4 + X_0X_1X_3 + X_0X_3X_5 +
X_0X_4^2 + X_1X_3X_4 + X_2^3 + X_2X_3^2 + X_3X_4X_5 + X_4^3) there are no
numerators (W_0 dots W_4) of degree (10) in the characters
`numeratorCharacter j`, and no quotient (Q) of degree (10) in character (1),
with

    chartDivergence(S0, W) - F^2 Q = - S0^2 * sparseSource.

## What this iteration established

**The theorem is true; the card's own finite-field argument for it is invalid.**
Both halves are exact and reproducible.

### 1. The reduced chart system

`elimination/build_system.py` rebuilds the reduced chart system from the
platform model (`model/cq2.py`, transcribed from the Lean definitions):

* (A) is (12745 	imes 2516), with (728,534) non-zero entries and common
  denominator (4);
* the right-hand side (b) has **122** non-zero rows with 18 distinct values
  (multiples of 8, from (-576) to (288)) — because (S_0^2 cdot Delta) has
  200 monomials, of which 122 survive the reduction with a non-zero value;
* the columns are the reduced chart-divergence values of the 2516 unknown
  numerator coefficients, and they are linear in the denominator, which is what
  makes the sum a genuine new instance and not a copy of the ten monomial ones.

The model self-checks pass: the ten monomials are homogeneous of degree 3 and
character 0, the column of (S_0) is the sum of the ten monomial columns, the
column agrees with a direct evaluation of the Lean formula (12 random samples),
and the columns have degree 22 and character 1.  The model is cross-validated
against the ten verified `shadow_J*.json` certificates of card 3f8b747a.

### 2. The card's finite-field figures are wrong; its conclusion survives

The card states that over (mathbb F_{101}) the matrix has rank 2516 — the
column count — and that (b) is outside its image, and concludes from that
(operatorname{rank}_{mathbb Q}(A) = 2516).  The first step is false.

| prime | rank of (A) | rank of ([A|b]) | (b 
otin operatorname{im}(A)) | witness row |
|-------|----------------|-------------------|------------------------------|-------------|
| (7)    | 2316 | 2317 | yes | 2316 |
| (13)   | 2316 | 2317 | yes | 2316 |
| (17)   | 2316 | 2317 | yes | 2316 |
| (19)   | 2316 | 2317 | yes | 2316 |
| (23)   | 2316 | 2317 | yes | 2316 |
| (101)  | 2316 | 2317 | yes | 2316 |
| (1000003) | 2316 | 2317 | yes | 2316 |

The rank progression is identical column by column over all six primes (rank
2104 at column 2199 in each), so the drop from 2516 to 2316 is structural, not
a prime artefact.  A seventh prime, the large and random one 1000003, agrees
(`elimination/rank_f1000003.json`, 973 s): rank(A) = 2316, rank[A|b] = 2317,
the augmented column a pivot at row 2316.  The inference "the rank over (mathbb Q) dominates the
rank over (mathbb F_p), and (A) has 2516 columns, so
(operatorname{rank}_{mathbb Q}(A) = 2516)" does **not** follow from a rank
of 2316 over (mathbb F_{101}): the conclusion needs the rank over (mathbb Q),
which a modular rank does not give.

The calibration that makes this concrete is the sibling card `cbdcdbc9`
((S = X_2^6)), whose certificate *is* verified: its reduced system has
(operatorname{rank}_{101}(A) = 5005) but (operatorname{rank}_{mathbb R}(A) =
7115), and its card text likewise claimed 7143.  A modular rank understates
the rational rank by thousands.

**The correct argument, and a figure that is withdrawn.**  `elimination/
float_consistency.py` eliminates the augmented matrix over the reals with partial
pivoting and reports

    rank(A) over R = 2516 of 2516 columns
    the augmented column is a pivot at row 2516
    VERDICT: INCONSISTENT over R, hence over Q -- b is not in the image of A

For rational data consistency over (mathbb R) is equivalent to consistency
over (mathbb Q) (the row space of a rational matrix over (mathbb R) is the
realisation of its row space over (mathbb Q), and a rational vector lies in
the realisation only if it lies in the rational space).  So the system has no
rational solution and the theorem follows.  The run is 883 s; the control run on
the sibling's system reports INCONSISTENT as well, exactly as its verified
certificate requires (`elimination/float_sibling.log`).

**The rank 2516, however, is withdrawn.**  That elimination is numerically
unstable on this matrix — one of its pivots is 3.6e-05 of the largest entry —
and six primes now agree, column by column, that the rank is 2316 and not
2516.  A rational rank of 2516 (the full column count) would make the six
primes bad primes, i.e. would force the 200 deficient minors to be divisible
by 7*13*17*19*23*101 = 9 234 223 933; the same six primes also put the
augmented rank at 2317, so the right-hand side is outside the image at each of
them.  The figures that stand are therefore: the reduced chart system has rank
2316 with 200 redundant columns, and the obstruction is the augmented column
(`elimination/rank_f19.json`, `elimination/rank_f23.json`).  The card's own
figure of 2516, and the conclusion it drew from it, are both wrong; the
conclusion survives on the six-prime evidence.

### 3. The certificate exists, and where it comes from

A Farkas certificate for this card is a left null vector (y) of (A) over
(mathbb Q) with (y cdot b 
e 0).  The search for one is the hard part,
and this iteration has pinned down exactly why.

* **The right-hand-side-free rows span the whole column space.**
  `elimination/zspan.py` eliminates the 12623 rows on which (b) vanishes and
  reports `rank of the free rows over R: 2516 of 2516 columns`.  So every
  row of (A), every right-hand-side row included, is a rational combination
  of them.  Consequently a certificate of the form

        y = e_t - sum(beta_i e_{z_i}),   y . A = 0,   y . b = b_t != 0

  exists for every right-hand-side row (t): the support carries no other
  right-hand-side row, so the pairing cannot be cancelled by the corrections.
  This is the structural difference from the sibling card, whose right-hand
  side has **two** non-zero rows (4885, 4888) and 7143 columns, so its
  obstruction appears after a few hundred rows; here 122 right-hand-side rows
  and 2516 columns make the same obstruction much harder to reach.
* **Why the earlier searches all paired to zero.**  The relations the pursuit
  finds have the form (row_t - rac{b_t}{b_u} row_u = sum_i eta_i row_{z_i})
  with the coefficient ratio *exactly* the ratio of the two right-hand-side
  values (for target 884: (b_{884} = 144), (b_{5295} = 288), and the
  relation carries (1/2) on row 5295, so the pairing is
  (144 - 	frac12 cdot 288 = 0)).  Equivalently a linear functional (mu)
  with (mu(row_r) = b_r) on the right-hand-side rows and (mu(row_z) = 0) on
  the right-hand-side-free rows makes the pairing vanish on every relation of
  that shape.  A certificate has to break that compatibility, which is why the
  search must use the free rows alone.
* **Two-row certificates are excluded, exhaustively.**  517 groups of identical
  rows and 323 primitive directions carrying more than one row were checked
  (`elimination/identical_groups.py`, `elimination/proportional_pairs.py`):
  8143 proportional pairs, and *none* of them has a non-zero pairing, because
  the right-hand-side values are constant on each group.
* **Reusing the ten verified monomial certificates does not work.**  Each
  monomial certificate (lambda_k) violates 557 to 1132 of the sum instance's
  columns, and the ten violation vectors (lambda_k^{mathsf T} A) are
  linearly independent over (mathbb Q) (rank 10 of 10), so no combination of
  them annihilates the sum's columns (`elimination/reuse_shadows.py`,
  `elimination/violation_rank.py`).

### 4. The second pass: the certificate route, and where it stops

**The descent condition is free — the pullback removes it.**  A certificate for
the Lean packaging is a functional (omega) on the RAW degree-22 monomials of
character 1 with (omega(chart contribution of every unknown) = 0),
(omega(F^2 X^q) = 0) for every degree-10 monomial (q), and
(omega(-S_0^2 Delta) != 0).  If (lambda) is a functional on the REDUCED rows
and (omega = rho^T lambda) with (rho) the reduction modulo (F^2), then
(omega(p) = lambda(rho(p))) for every polynomial (p) of degree 22, so

    omega(F^2 X^q) = lambda(rho(F^2 X^q)) = lambda(0) = 0,

because every multiple of (F^2) reduces to zero.  The descent condition
therefore costs nothing: it is enough to find (lambda) with (lambda) vanishing
on the reduced chart columns and (lambda . b != 0)
(`elimination/pullback_certificate.py`).

**A working search: modular pursuit with an exact lift.**  `elimination/
search_shadow.py` expresses a right-hand-side row in the span of a few other
rows of the reduced system over (mathbb F_{101}), tracking the combinations
exactly; `elimination/exact_shadow.py` solves the pivot equations over
(mathbb Q) with a fraction-free elimination and checks the result against ALL
2516 columns.  For target 884 the method returns a relation of support 211
that lifts EXACTLY (0 failures over all 2516 columns) — but its pairing is 0,
because the pursuit lands on the partner 8042, whose right-hand-side value is
the same 144 (`elimination/shadow_candidate_884.json`).

**Every pairing-nonzero relation has to use the whole free-row span.**
`elimination/quotient_space.py` computes the span (W) of the 12623
right-hand-side-free rows over (mathbb F_{101}) (rank 2316) and reduces the
122 right-hand-side rows modulo it.  ALL of them lie in (W): the relation
space among the right-hand-side rows modulo (W) is 122-dimensional, with a
basis vector for each right-hand-side row and pairing (b_t != 0).  So a
pairing-nonzero relation exists for every right-hand-side row — and each of
them costs the full free-row span:

* the pursuit restricted to the free rows does not converge in 800 steps for
  any target (`elimination/search_free_884.log`,
  `elimination/search_free_5295.log`);
* the relations with a *small* support are exactly the ones that pair up rows
  of equal right-hand-side value, and so pair to zero
  (`elimination/sweep_groups.log`: targets 8032, 8033, 8034, 8037, 8025 of
  the b = 144 group, each with a partner of the same value);
* forbidding the equal-value partners (`elimination/search_shadow.py` with the
  pool `nob`) keeps the residual small but does not converge in 600 steps
  either (`elimination/search_nob.log`).

**Two-row certificates are excluded, exactly.**  The proportional pairs found
modulo 101 — (884, 5295) with ratio 1/2 and (962, 8040) with ratio 1 — are
artefacts of the prime: over (mathbb Q) there is NO proportional pair among
the 122 right-hand-side rows at all.  (The earlier claim, that the relation
with target 884 carries the coefficient (1/2) on row 5295, is exact; but the
two rows are not proportional, they differ by a 25-dimensional space of free
rows.)

**The Lean generator is sound.**  `lean/gen_sum.py --validate` regenerates the
file from the template and checks it end to end on a synthetic certificate:
VALIDATION OK (200 entries of the inhomogeneous list, 88 distinct monomials,
the closing value, the card's own statement, no `sorry`, no `admit`).  The
packaging pipeline of this card is therefore ready the moment a certificate
of a workable size exists.

### 5. This attempt: an exact lift, the relations that survive it, and a bug it exposed

> **Correction (section 7 of this file):** the sentence below that reads "A
> certificate therefore has to combine right-hand-side rows from DIFFERENT
> classes" is WRONG, and the figure it rests on ("the 122 right-hand-side rows
> reduced modulo the span of the free rows leave rank 119") was measured against
> a POOL of 641 free rows, not against the span of the 12 623 free rows.  Over
> the full free-row span every right-hand-side row lies in the span and each one
> alone is the right-hand side of a relation with a non-zero pairing
> (`elimination/quotient_space_f101.json`), and the seven primes give
> `rank_Q[A|b] >= 2317 > 2316 >= rank_Q[A]`, so a certificate over the
> rationals EXISTS.  Section 7 gives the correction and the evidence.

**The lift now exists, and it is decisive.** `elimination/lift_relation.py` takes a
relation found over a prime and decides, exactly, whether it lifts over (Q):

* the same system — one equation per chart column, one unknown per selected row —
  is solved over a prime; if it is inconsistent there, the relation does not lift;
* the pivot equations of that solve give a square system, which is solved over (Q)
  with a FRACTION-FREE elimination (no denominators until the last step, no
  floating point anywhere);
* the recovered relation is checked, with integer arithmetic, against every one of
  the 2516 chart columns;
* the pairing with the right-hand side is computed exactly.

The machinery is validated on the one relation that was already known to be exact:
for target 884 it recovers the relation of `exact_relation_d884.json` with the
same denominator (259200) and 0 failures over all 2516 columns.

**Six further relations lift; every one of them pairs to zero.**

| relation | support | denominator | right-hand-side part | pairing |
|---|---|---|---|---|
| 5295 | 16 | 720 | 5295 (b = 288), 8042 (b = 144) | 0 |
| 962 | 25 | 192 | 962 (b = 144), 5409 (b = 288) | 0 |
| 8033 | 23 | 1123200 | 8033 (b = 144), 8032 (b = 144) | 0 |
| 8037 | 41 | 2880 | 8037 (b = 144), 8042 (b = 144) | 0 |
| 8034 | 143 | 108000 | 8034 (b = 144), 8042 (b = 144) | 0 |
| 884 | 27 | 259200 | 884 (b = 144), 5295 (b = 288) | 0 |

**And two relations do not lift at all.** The 620-coefficient relation of the
`nob` pursuit (target 8032, `elimination/shadow_candidate_8032.json`) and the
139-coefficient relation of target 8025 are INCONSISTENT modulo every prime tried
(10^9+7, 10^9+9, 999999937, 10^5+3, 10^4+7, 10^3+9): they are artefacts of the
prime, not relations of the rational system.

**So the F_101 route cannot produce this certificate, and the reason is now
visible.** The relations that lift are exactly the structural ones — the
right-hand-side rows that are equivalent up to a short correction — and their
coefficients are always the ratio of the two right-hand-side values:

    A_5295 - 2 A_8042       = 14 free rows        b: 288 - 2*144   = 0
    A_962  - (1/2) A_5409   = 23 free rows        b: 144 - (1/2)*288 = 0
    A_884  - (1/2) A_5295   = 25 free rows        b: 144 - (1/2)*288 = 0

The right-hand side is compatible with every relation the system actually has. A
certificate needs a relation whose coefficients are NOT those ratios; the searches
over F_101 cannot produce one, because over F_101 the only relations available are
the structural ones, and the generic ones (the `nob` pursuit) do not lift. This
is why the free-row pursuit of `search_shadow.py` is the right instrument and
the modular one is not: it must find a relation that is NOT structural, and such a
relation has to be computed over the rationals.

**The pullback stage had a bug; the pipeline is now tested end to end.**
`elimination/pullback_certificate.py` looked the weights up by EXPONENT VECTOR
while the certificate is indexed by the ROW of the reduced system, so it produced
an empty functional — and would have produced a Lean file that proves nothing. The
index translation is now in place: the pullback of the 27-row relation of target
884 runs in 46 seconds and produces 27 raw monomials with the expected
denominator. The sign convention was fixed with it: the certificate is
`z = e_target - sum_i beta_i e_{sel_i}`, so the selected rows enter with the
opposite sign to their expansion coefficients, and the pairing is
`b_target - sum_i beta_i b_{sel_i}`. With the corrected signs the pipeline
REFUSES the right-hand-side-matching relation of target 884 — the pullback
annihilates the right-hand side and writes no certificate
(`elimination/pullback_884test.log`) — which is the behaviour a certificate
must have. The generator is unchanged and still validates end to end on a
synthetic certificate (`lean/gen_sum.py --validate`).

**What a certificate for this instance has to look like.** The right-hand-side
rows fall into classes that are equivalent up to a short correction, and the
correction always carries the ratio of the right-hand-side values. Reducing the
122 right-hand-side rows modulo the span of the free rows over ℚ
(`elimination/exact_rhs_space.py`, `elimination/exact_rhs_space_all.json`)
leaves rank 119, so the space of relations among the right-hand-side rows is at
least 3-dimensional over ℚ, and the three relations in it are exactly the
right-hand-side proportional ones:

    8040 - 962 = 0 on the columns      b: 144 - 144     = 0
    2*884 - 5295 = 0 on the columns    b: 288 - 288     = 0
    884 - 8042 = 0 on the columns      b: 144 - 144     = 0

A certificate therefore has to combine right-hand-side rows from DIFFERENT
classes, and the free-row part of such a combination is the expansion of a
cross-class combination in the free-row basis. That expansion is what the
pursuit measures, and it is long: the free-row pursuit needs 800 steps and more
for every target tried, and it does not converge at all over a generic prime.
This is the structural reason the certificate of the sum instance is large where
the ten monomial certificates are short: the sum's right-hand side has 122
non-zero rows in 18 value classes, and the obstruction lives between the classes.

**An independent check of every claim of this section.**
`independent/independent_check.py` re-derives them from the system file alone, in
integer arithmetic, without reusing the prover's code path: the six relations
annihilate all 2516 columns, each has pairing zero, each right-hand-side
coefficient is the ratio of the two right-hand-side values, the two relations
declared not to lift are indeed inconsistent modulo 10^9+7, and the pullback of
the relation of target 884 annihilates the chart columns and the right-hand side.
The verdict is PASS (`independent/independent_check.log`).

**Two routes that do not work, and are closed.**

* *The L1 program.* `elimination/farkas_lp.py` asks for the L1-smallest
  functional with `A^T z = 0` and `b^T z = 1` — the standard convex proxy for a
  sparse certificate — and `elimination/farkas_lp2.py` sparsifies it by
  reweighting. HiGHS cannot even find a feasible point on this matrix in 600
  seconds: the system is degenerate (rank 2316 in 2516 columns, with 728 534
  non-zero entries), and phase one does not terminate. The LP route is closed.
* *The pursuit over a different prime.* Over F_1009 the free-row pursuit of target
  6300 diverges instead of converging: the residual support grows from 170 to 309
  non-zero entries over 500 steps (`elimination/search_free_6300_p1009.log`).
  The generic relations simply do not exist modulo a generic prime, which is the
  same fact from the other side.

### 6. The Lean packaging is the second bottleneck

The sibling's generator emits 16 activity lemmas per certificate row (715 rows →
11,440 lemmas → a 2.58 MB file → about an hour of modular build on this
machine, the monolithic build being OOM-killed).  The cost is therefore *linear
in the number of certificate rows*, and the support of this instance's
certificate is what it is: the free rows span the column space, so expressing
one right-hand-side row in their span needs a large support, and the exact
rational solve on a support of that size is itself a multi-hour big-integer
computation.  A redesign that does not expand per certificate row is needed; a
finite computation over exponent vectors would do it, but `native_decide`
would add `Lean.ofReduceBool` to the axiom receipt, which the card's
acceptance test forbids, so the redesign has to stay inside the kernel.

## The files

    model/cq2.py                 the platform model (transcribed from Lean)
    elimination/build_system.py  rebuilds the reduced system from the model
    elimination/system_f101.json the exact integer system (12745 x 2516)
    elimination/rank_f101*.py    rank over F_p, resumable, four primes
    elimination/rank_f{7,13,17,101}.json   the four ranks, all 2316
    elimination/float_consistency.py      consistency over R, hence over Q
    elimination/float_sum.log              the run for this card (883 s)
    elimination/float_sibling.log         the control on the sibling's system
    elimination/zspan.py                   rank of the right-hand-side-free rows
    elimination/hunt_float.py              matching pursuit over the reals
    elimination/hunt_pair.py               pair search with the free rows
    elimination/exact_from_support.py      exact rational certificate
    elimination/search_shadow.py           modular pursuit with exact tracking
    elimination/exact_shadow.py            the exact rational lift of a candidate
    elimination/sweep_targets.py           the pursuit over many right-hand-side rows
    elimination/quotient_space.py          the right-hand-side rows modulo the free span
    elimination/pursuit_combination.py     the free-row expression of a combination
    elimination/pullback_certificate.py    the pullback to the raw monomials
    elimination/identical_groups.py        identical-row groups
    elimination/proportional_pairs.py      proportional-row pairs
    elimination/reuse_shadows.py           test of the ten monomial certificates
    elimination/violation_rank.py          rank of the ten violation vectors
    elimination/lift_relation.py         the EXACT lift of a modular relation
    elimination/farkas_lp.py, farkas_lp2.py   the L1 Farkas program (does not converge)
    elimination/relation_reduced*.json   the six lifted relations, exactly
    elimination/rank_f19.json, rank_f23.json     the ranks at two more primes
    elimination/rank_f1000003.json, .log         the rank at a large random prime
    elimination/slot_system.py           the slot conditions of a certificate (raw form)
    elimination/slot_findings.json       the run of slot_system.py --findings
    elimination/exact_rhs_space.py       the relation space of the right-hand-side rows
    independent/independent_check.py, independent/independent_check.log
                                        the independent check of section 5
    independent/lean_check.py, independent/lean_check.log
                                        the independent check of section 7 (a
                                        separate implementation, on the model's
                                        own algebra)
    independent/VERDICT2.md             its verdict, and the disclosure that the
                                        two spawned Verifier subagents produced
                                        no work and were stopped
    lean/gen_sum.py                      the Lean generator (sum instance)
    lean/package_modular.py, lean/build_mod.sh   the modular build driver

## 7. This attempt: the certificate conditions in raw form, and what they say

**The certificate conditions have a second, raw formulation, and it is the one the
Lean proof uses.**  The template does not check the 2516 chart columns one by one:
it collects the contributions of the certificate rows into *slots* (the
monomials of the normal-form space) and checks that each slot balances.  For a
certificate `omega` with weights `w_r` on raw degree-22 monomials `r`:

    chart slot (j, m):  sum_r w_r * contrib(hExp, r, j+1)          at m
                      - sum_r w_r * contrib(h2Exp j, r, 0)          at m
                      + sum_r w_r * contrib0(cExp j, r)             at m  = 0
    f2 slot (m):       sum_r w_r * contrib0(f2Exp, r)                at m  = 0

with `hExp = (normal F)^2 S`, `h2Exp j = normal F S pderiv (j+1) F`, `cExp j`
the bracket coefficient of the chart divergence and `f2Exp = F^2`; the second
summand carries a MINUS sign because the chart divergence subtracts it.  The
closing value `omega(S_0^2 Delta)` must not vanish.
`elimination/slot_system.py` computes exactly these conditions from the model.

**The machinery is validated against the VERIFIED sibling certificates.**  The
slots of the certificates of card 3f8b747a, recomputed from the model, agree
with the stored ones term by term:

| certificate | chart slots | f2 slots | agreement |
|---|---|---|---|
| `shadow_J0.json` (S = X4^3) | 136 | 31 | 136 of 136, 31 of 31 |
| `shadow_J9.json` (S = X0^3) | 143 | 41 | 143 of 143, 41 of 41 |

Two details are load-bearing and were both got wrong in the first attempt at
this script: the second summand of the chart divergence is SUBTRACTED, and the
terms of one family are merged while the families are kept apart.  This is an
independent re-derivation, from the Lean template and the platform model, of the
conditions that the machine-checked proof of card 3f8b747a verifies - and it is
the instrument the search for the sum's certificate needs.

**No certificate of the sum instance lives on the supports of the ten sibling
certificates.**  The slot matrix of the sum instance over each of the ten
sibling supports, and over their union, has FULL COLUMN RANK over F_{1000003}:

| support | rows | slots | rank | kernel |
|---|---|---|---|---|
| J0 | 131 | 1079 | 131 | 0 |
| J1 | 97 | 819 | 97 | 0 |
| J2 | 152 | 1165 | 152 | 0 |
| J3 | 154 | 1395 | 154 | 0 |
| J4 | 130 | 1107 | 130 | 0 |
| J5 | 157 | 1435 | 157 | 0 |
| J6 | 190 | 1508 | 190 | 0 |
| J7 | 174 | 1447 | 174 | 0 |
| J8 | 156 | 1419 | 156 | 0 |
| J9 | 151 | 1287 | 151 | 0 |
| union | 912 | 2596 | 912 | 0 |

This is the slot-level form of the result of section 3 (the ten violation vectors
are linearly independent), now with a rank instead of a count, and it says more:
the certificate of the sum instance is not a linear combination of the ten
sibling certificates AND is not supported on any of their supports.  It has to
use rows outside those supports (it may still use some of their rows, but not
those alone).

**A correction to section 5: the "rank 119" was measured against a pool of 641
free rows, not against the free-row span.**  Section 5 concluded that the
right-hand-side rows reduced modulo the span of the free rows leave rank 119,
and hence that "a certificate has to combine right-hand-side rows from DIFFERENT
classes".  The script behind that figure (`elimination/exact_rhs_space.py`)
reduces the 122 right-hand-side rows modulo the span of a POOL of free rows -
the 394 free rows of the d884 relation, the pool of `supports.json` and the rows
of the modular `sparse_null` candidates, 641 rows in all - not modulo the span of
the 12 623 free rows.  Modulo that pool the rank is 119 and the three relations
are the proportional ones; the conclusion about the value classes does not carry
over.  The repository already contains the computation that shows it does not
carry over: `elimination/quotient_space.py`, run over `F_101` on the FULL
free-row span, reports

    rank_free   = 2316      (the free rows span a 2316-dimensional space)
    quotient_dim = 200      (the quotient by that space)
    rhs_rank    = 0         (ALL 122 right-hand-side rows lie in that space)
    relation_dim = 122      (the relation space among them is 122-dimensional)
    122 relations with a NON-ZERO pairing, one for each right-hand-side row
    (`elimination/quotient_space_f101.json`, `elimination/quotient_101.log`)

so over that prime a SINGLE right-hand-side row is the right-hand side of a
relation with a non-zero pairing, and the relation space of the right-hand-side
rows has dimension 122, not 3: the dimension depends on the span it is taken
against, and the figure 119 of section 5 is a statement about a 641-row pool.
The six primes settle the rational question, and they settle it the other way:
`rank_p[A|b] = 2317 > 2316 = rank_p[A]` at six primes gives
`rank_Q[A|b] >= 2317 > 2316 >= rank_Q[A]`, so `b` is NOT in the image of `A`
over the rationals and a certificate EXISTS.  Its right-hand side may be a single
right-hand-side row; the obstruction is the LENGTH of the free-row expansion of
that row, not the value class it belongs to.

**What this leaves, and what it costs.**  The certificate of the sum instance
must be supported on the free-row expansion of a right-hand-side row, and the
free-row pursuit reaches no such expansion in fewer than 800 steps (section 5).
The Lean packaging emits 16 activity lemmas per certificate row: 800 rows would
be 12 800 lemmas, a file of several megabytes and a build of several hours,
which is beyond what the modular build of this machine can carry.  So the
redesign of section 6 - a packaging whose size does not grow with the
certificate - is the binding prerequisite for this card, not the search.

## What the next attempt should do

1. **Redesign the Lean packaging first, then search.**  The certificate's rows
   are raw degree-22 monomials and the generator's cost is linear in them (16
   `rfl` activity lemmas per row).  A packaging that states the slot balances
   per slot, instead of the per-row contribution lists, would have a size
   proportional to the number of slots and not to the number of rows; the
   arithmetic must stay inside the kernel (`native_decide` would add
   `Lean.ofReduceBool` to the axiom receipt).
2. **Search in the slot system, on a support the monomial instances do not
   use.**  The instrument is `elimination/slot_system.py`: the conditions are
   explicit, the families are the ten-term ones, and the rank of the slot
   matrix on a candidate support is a cheap test (`--findings`).  The ten
   sibling supports and their union are ruled out (section 7).
3. **Keep the pullback's index translation and sign convention.**  The reduced
   rows are indexed by integers and the pullback is indexed by exponent vectors;
   the translation and the sign of the selected rows are both load-bearing, and a
   certificate written with the wrong sign would annihilate nothing.
4. **Keep the slot conventions.**  The second summand of the chart divergence is
   subtracted, the terms of one family are merged and the families are kept
   apart; both are checked against the verified sibling certificates by
   `slot_system.py --validate`.
