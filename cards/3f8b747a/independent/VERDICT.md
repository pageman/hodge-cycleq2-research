# VERDICT — card 3f8b747a
## `HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible`

Independent verification by the Verifier. The author's checker
(`/workspace/_hxn_work/worktrees/3f8b747a/verify_certificates.py`) was **not
read, imported or copied**; the model here was transcribed from the Lean
sources by a purpose-written parser.

Artefacts under test: `/workspace/hodge_lean/shadow_J0.json ... shadow_J9.json`.
Checker: `independent_check.py` (this directory). Full output: `independent_check.log`.
All arithmetic is `fractions.Fraction`; no floating point is used in any check.

---

## 1. Bottom line

**All ten certificates are valid.** For each of the ten degree-3, sixth-root
character-0 monomials `S`, the certificate table of `shadow_J<J>.json` defines
a linear functional ψ (supported on degree-22 monomials of character 1) such that

* ψ annihilates **every** column of the chart system (all 2516 columns,
  exhaustively),
* ψ annihilates **every** multiple `F^2 * X^q` of `F^2` of the degree that
  `Q` can have (all 3003 degree-10 monomials `q`, exhaustively),
* ψ does **not** annihilate `-S^2 * sparseSource`.

Applying ψ to `chartDivergence S W - F^2 * Q = -S^2 * sparseSource` gives
`0 - 0 = ψ(-S^2 * sparseSource) ≠ 0`, a contradiction. Hence **no numerators
`W` and no quotient `Q` exist** for each of the ten monomials. The card's claim
is verified.

| J | S (exponent vector) | cert rows | psi(all 2516 columns) | psi(all 3003 `F^2*X^q`) | psi(-S^2*sparseSource) | ≠ 0 | shadow slot totals | VERDICT |
|---|---|---|---|---|---|---|---|---|
| 0 | (0,0,0,0,3,0) | 131 | 0 | 0 | 3/110591 | yes | all exactly 0 | **PASS** |
| 1 | (0,0,0,1,1,1) | 97 | 0 | 0 | -3981288/276481 | yes | all exactly 0 | **PASS** |
| 2 | (0,0,1,2,0,0) | 152 | 0 | 0 | 166338722303081/1693440 | yes | all exactly 0 | **PASS** |
| 3 | (0,0,3,0,0,0) | 154 | 0 | 0 | 456193/124415 | yes | all exactly 0 | **PASS** |
| 4 | (0,1,0,1,1,0) | 130 | 0 | 0 | 497657/10 | yes | all exactly 0 | **PASS** |
| 5 | (1,0,0,0,2,0) | 157 | 0 | 0 | -13824/7 | yes | all exactly 0 | **PASS** |
| 6 | (1,0,0,1,0,1) | 190 | 0 | 0 | -41018203/2130048 | yes | all exactly 0 | **PASS** |
| 7 | (1,1,0,1,0,0) | 174 | 0 | 0 | -41471/5 | yes | all exactly 0 | **PASS** |
| 8 | (2,0,0,0,1,0) | 156 | 0 | 0 | 2 | yes | all exactly 0 | **PASS** |
| 9 | (3,0,0,0,0,0) | 151 | 0 | 0 | 3/4 | yes | all exactly 0 | **PASS** |

No sampling was used anywhere in the certificate checks: **every** column and
**every** relevant `F^2`-multiple was checked, for all ten monomials
(10 x (2516 + 3003) exact-rational functional evaluations).

---

## 2. What I confirmed **from the Lean sources** (not from Python)

I wrote a recursive-descent parser for the Lean polynomial literals and read
the definitions straight out of `/workspace/hodge_lean/Definitions/*.lean`:

* **`F`** (`Def_HodgeComputerCycleQ2.lean`) parsed to exactly nine monomials:
  `X_0^6 + X_1^6 + ... + X_5^6` (coeff 1 each) plus
  `1/2 X_0^3 X_1 X_3 X_4`, `1/2 X_0 X_2^3 X_3 X_5`, `1/2 X_1^3 X_2 X_4 X_5`.
  Degree 6, sixth-root character 0.
* **`A`** parsed to `X_0^2 X_1^2 X_2^3 X_3^2 X_4^2 X_5` (degree 12).
* **`sparseSource`** (`Def_...CycleQ2SparseSource.lean`) parsed to
  `-9 X_0^6 X_1^2 X_2^3 X_3^2 X_4^2 X_5 + 1/2 X_0 X_1^2 X_2^6 X_3^3 X_4^2 X_5^2`
  (degree 16, character 1).
* **`normal F = pderiv 0 F`** (`Def_HodgeComputerNormalChart.lean`, text and
  value checked): `normal F = 6 X_0^5 + 3/2 X_0^2 X_1 X_3 X_4 + 1/2 X_0 X_2^3 X_3 X_5`.
* **`chartDivergence`** (`Def_...CycleQ2ChartDivergence.lean`): the body in the
  file matches, term for term, the formula implemented in the checker
  (`normal F^2 * S * pderiv j.succ (W j) - normal F * S * pderiv j.succ F *
  pderiv 0 (W j) + (pderiv j.succ F * (S * pderiv 0 (normal F) + normal F *
  pderiv 0 S) - normal F * (S * pderiv j.succ (normal F) + normal F *
  pderiv j.succ S)) * W j`).
* **The equation of the card**: `gradedLinear S W Q = chartDivergence S W - F^2 * Q`
  and `gradedInhomogeneous S = -S^2 * sparseSource`
  (`Def_...CycleQ2GradedLinear.lean`, text checked) — i.e. exactly the
  equation under test.
* **`sixthRootWeight = (2,1,0,3,2,1)`** parsed from the match arms of
  `Def_...CycleQ2Character.lean`; **`numeratorCharacter j = 5 +
  sixthRootWeight j.succ`** (text checked) ⇒ `(0,5,2,1,0)` for `j = 0..4`.
* **The card's own Lean statement** (`/workspace/hodge_repo/monomials_statement.lean`):
  its ten `S` disjuncts, parsed with the same parser, are **exactly** the ten
  `S_exp` values of `shadow_J0..J9.json`, in the same order; its hypotheses are
  `(W j).IsHomogeneous (3+7) = 10`, `Q.IsHomogeneous (2*3+4) = 10`,
  `IsCharacter 0 S`, `IsCharacter 1 Q`,
  `IsCharacter (numeratorCharacter j) (W j)`, `S.IsHomogeneous 3`,
  `S.totalDegree = 3`, `IsRelPrime F S`, and
  `gradedLinear S W Q = gradedInhomogeneous S`. I checked the side conditions
  too: `IsCharacter 0 S` holds for all ten `S`, and `IsRelPrime F S` holds for
  all ten (no variable occurring in `S` divides the Lean `F`).
* **`/workspace/hodge_repo/cq2.py`** was then compared with my Lean
  transcription: it agrees on `F`, on `sparseSource` (= 4 x sparseSource, its
  global integer scaling), on the unknown set, and on sampled columns for all
  ten `J` (`cq2.column(j,m) == 4 * LeanColumn(j,m)`). **No discrepancy was
  found between the Lean definitions and the Python transcription.**
* **Reducer cross-checks** (division by `F^2`, monic, leading monomial
  `X_0^12`): `red2(F^2 * X^q) = 0` for all sampled `q`; `red2` is additive and
  satisfies `red2(pq) = red2(red2(p) red2(q))` on random degree-22 pairs, i.e.
  it computes the canonical normal form modulo `(F^2)`.

## 3. What I confirmed **only from the Python transcription**

Nothing load-bearing. The certificate *numbers* (the `cert_rows` weights, the
slot tables and the `rhs` values) exist only in the JSON artefacts; the Lean
sources contain no such data. Everything structural (F, A, sparseSource, normal F,
chartDivergence, gradedLinear, the weights, the character conventions, the
unknown set) was taken from Lean and independently confirmed against
`cq2.py`. The only Lean-side *data* pipeline that exists is for `J = 3`
(`_gen_leanpkg.py`); I re-ran it in a sandboxed copy (output redirected into
this directory, `leanpkg_gen_rerun.py` / `leanpkg_data_rerun.lean`) and it
reproduces **all-zero slot totals** for the chart columns and for the `F^2`
multiples, with `Psi(gradedInhomogeneous X2^3) = 225921215321919936 ≠ 0`.

## 4. Adversarial probes (all in `independent_check.log`, section 5.5b)

* **A — the restriction on `Q` is forced, not assumed.** A chart column has
  degree 22 and character 1; `F^2` has degree 12 and character 0;
  `S^2 * sparseSource` has degree 22 and character 1. Hence `deg Q = 10` and
  `character(Q) = 1` follow from the equation itself.
* **B — the annihilation is not vacuous.** Perturbing a single certificate
  weight by 1/1000 breaks the annihilation on 2-5 of the 2516 columns and on 3
  of the 3003 `F^2`-multiples (J = 0, 3, 9). The zero is a genuine constraint.
* **C — the result is stronger than claimed.** For **all ten** `J`, ψ also
  annihilates all 15015 columns obtained from degree-10 numerators of **any**
  character (not only `numeratorCharacter j`): 0 failures for every `J`.
  Since ψ is supported on character-1 monomials, columns coming from numerators
  of other characters are annihilated for free. Together with the degree
  argument (columns from numerators of degree ≠ 10 have degree ≠ 22, on which
  ψ vanishes identically), the impossibility holds for **arbitrary** numerators
  `W` and **arbitrary** quotients `Q`, not only for the homogeneous,
  character-restricted ones of the statement.

## 5. Discrepancies found (none of them affects the ten certificates)

**D1 — the verification brief's premise is false (the two J=3 tables are
different functionals).** The brief asked me to confirm that the 145-row table
in `cq2_x2cube_psi_raw.json` "matches the certificate that `shadow_J3.json`
encodes (same functional up to a non-zero scalar)". **It does not.**
Evidence: the supports differ (10 monomials occur only in the shadow table, 1
only in the raw table), and on the 69 common support points the ratios
`shadow_w / raw_w` take 69 *distinct* values, so no single scalar can relate
them. This is **not** a defect of either artefact: both are independently valid
certificates for `S = X_2^3` (raw: 0/2516 columns and 0/3003 `F^2`-multiples
not annihilated, `psi(rhs) = 225921215321919936 ≠ 0`; shadow: the same 0/0
with `psi(rhs) = 456193/124415 ≠ 0`). The Lean package for `J = 3` uses the
145-row table (`_gen_leanpkg.py` reads `cq2_x2cube_psi_raw.json`), while
`shadow_J3.json` encodes a different, equally valid certificate. **The card's
conclusion is unaffected; only the stated identity between the two tables is
false.**

**D2 — the auxiliary 126-row table `cq2_x2cube_psi_table.json` is not a valid
certificate.** It fails to annihilate **1 of 2516** columns and **13 of 3003**
`F^2`-multiples for `S = X_2^3`; its `psi(rhs)` is `112960607660959968`, which
is ≠ the `expected_Psi_gradedInhomogeneous = 1807369722575359488` recorded in
the same file — and `_psi_check.py`, which reads this file, itself prints
"(3) Psi(gradedInhomogeneous S) = 112960607660959968  expected
1807369722575359488". This file is **not** the certificate used by
`_gen_leanpkg.py`, so the Lean certificate data for `J = 3` is unaffected; it
is an auxiliary diagnostic artefact (it carries `support_rows`/`rank_Q`
metadata and only `X_0`-exponents ≤ 3) and should not be cited as a
certificate.

**D3 — the Lean theorem is still unproven.** `monomials_statement.lean` ends
in `by ... sorry`, the card's status in `_open_cards.json` is `Open`, and no
file under `/workspace/hodge_lean` mentions the theorem name. What I have
verified is the **certificate data** that discharges the statement, together
with the statement's own hypotheses; **no Lean-checked proof of the card
exists yet** and none was produced or attempted here.

## 6. Scope and limitations

* I verified the certificate data and the mathematical content of the claim in
  exact rational arithmetic. I did **not** build or run Lean/mathlib, and I did
  not produce a Lean proof; the artefacts are not yet wired into a proof file.
* All checks are exhaustive in the space they cover: 2516 columns and 3003
  `F^2`-multiples per monomial, 25160 column evaluations and 30030
  `F^2`-multiple evaluations in total, plus 150150 extra columns for probe C.
* The shadow files' own bookkeeping (`chart_slots`, `f2_slots`, `rhs`) was
  re-derived from the Lean model and matches term by term; every slot total is
  exactly `0/1`. A few slots per file correspond to columns whose
  table-monomial contributions cancel to zero; these are legal extras (their
  totals are still exactly 0) and are flagged in the log.

---

**VERDICT: PASS** — the ten certificates prove "no numerators exist" for all
ten degree-3 character-0 monomials. Three discrepancies are recorded above
(D1: the brief's false identity between two different but individually valid
J=3 tables; D2: a defective auxiliary 126-row table; D3: the Lean theorem is
still `sorry`), none of which invalidates the card's certificate data.
