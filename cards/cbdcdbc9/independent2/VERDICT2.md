# VERDICT — second independent round

## Card `cbdcdbc9-3698-53f6-b431-49d4c4342407`
## `HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible`  (S = X_2^6)

Independent verification by the VERIFIER, round 2.  Every number below was
re-derived from the platform's own Lean definitions in
`/workspace/leanenv/Definitions/`; the producer's package was read for
comparison only and no producer arithmetic was reused for any verdict.  All
arithmetic in every check is exact rational (`fractions.Fraction`) or exact
integer; no floating point decides anything.

My scratch directory: `/workspace/_hxn_work/verifier_scratch/card2b/`
(this file, all checkers, all logs, and my own Lean builds).

**Two verdicts, stated up front:**

* **(a) the mathematics of the certificate and the Lean artefact's faithfulness
  to it: PASS.**
* **(b) the Lean compile evidence (exit 0 for every module + the axiom
  receipt): PASS** — for the package as it stands at 07:00 UTC, after the
  producer closed the three packaging defects I found and localised (D1-D3).
  **All 12 module logs end in `=== exit status: 0 ===`**, and the statement
  module's log carries the `#check` of the card's statement and the receipt
  `depends on axioms: [propext, Classical.choice, Quot.sound]` — which I
  also **reproduced myself**, with my own Lean invocation on my own copy of the
  package's statement module (`lean_mod_statement_MINE_FINAL.log`, exit 0,
  same receipt).

---

# (a) MATHEMATICS AND FAITHFULNESS: **PASS**

The certificate is a valid separating functional, and the Lean artefact is a
faithful rendering of it.  Every check below was re-run against the CURRENT
files.

| checker | what it establishes | checks | passed | failed |
|---|---|---|---|---|
| `verifier_card2.py` | transcription vs the platform Lean; the 7143 chart columns; the certificate (i)(ii)(iii); 4 adversarial controls; the Lean file; the producer's stored matrix; the mod-101 relation | 33 | **33** | 0 |
| `lean_data_check.py` | the 715 certificate rows and the 11440 generated activity-resolution lemmas of the Lean file vs my own re-derivation of the platform's definitions | 25 | **25** | 0 |
| `farkas_exact_check.py` | `omega^T A = 0`, `omega.b != 0` over ℝ (sample) and over ℤ₁₀₁ (all columns) | 4 | **4** | 0 |
| `farkas_full_exact.py` | `omega^T A = 0` over ℝ on ALL 7143 columns; `omega.b != 0` | 3 | **3** | 0 |
| `rank_check.py` | rank of the 15424x7143 reduced matrix over ℤ₁₀₁, by my own sparse Gaussian elimination | 1 | **1** | 0 |
| `closing_constant_check.py` | the Lean's closing constant re-derived from the certificate table alone | 9 | **9** | 0 |
| `statement_check.py` | the theorem statement in README / monolith / modular module are the same | 13 | **13** | 0 |
| `mod_faithful.py` + `mod_body_probe3.py` | the modular packaging carries the SAME 11547 declarations, with the SAME statements and the SAME proof bodies, as the monolith | 5 | **5** | 0 |
| `gen_regen.py` | `lean/gen_card2.py` regenerates the delivered `lean/Sol_X2Sixth.lean` **byte for byte** | 1 | **1** | 0 |
| `sorry`/`admit` scan | every `.lean` file of the package (14 files) | 14 | **14** | 0 |
| **total** | | **108** | **108** | **0** |

Summary lines:

```
verifier_card2.log      SUMMARY: 33 checks, 33 passed, 0 failed
lean_data_check.log     SUMMARY: 25 checks, 25 passed, 0 failed
farkas_exact_check.log  RESULT: exact omega^T A = 0 on the sample: True ;
                        omega.b != 0 exactly: True ; omega^T A = 0 mod 101 on
                        all columns: True ; omega.b != 0 mod 101: True
farkas_full_exact.log   full rational omega^T A over all 7143 columns: 0 non-zero
                        omega . b == y_dot_b : True
rank_check.log          RANK(A) over F101 = 5005  (32s)
                        rank of [A|b] over F101 = 5006
statement_check.log     README statement == mod statement : True
                        README statement == monolith      : True
mod_faithful.log        MOD-FAITHFUL: PASS
mod_body_probe3.log     BODY-PROBE-v3: PASS - identical statement AND proof body
                        for all 11547 declarations
gen_regen.log           GEN-REGEN: PASS (sha256 393608eb...4342407)
```

## The three properties the card needs, established exhaustively

**(i) the columns.**  For **all 7143** columns (per slot `[1428, 1425, 1431,
1431, 1428]`), my column, decomposed monomial by monomial, equals the
**direct evaluation of Lean's `chartDivergence`** at a `W` with a single
monomial — 0 mismatches.  Every column is homogeneous of degree **28** and of
character **1** (0 exceptions).

**(ii) the certificate annihilates every column exactly.**
`psi` (the rational functional `rows[i][1]/denominator`) annihilates all
**7143** columns as an exact rational zero.

**(iii) the certificate annihilates EVERY multiple of `F^2` exactly.**
For **all 20349** degree-16 multipliers `v` (the whole space of quotients the
card allows) `sum_f c_f psi(v+f) = 0` exactly; **291** coupling points are
non-trivial and cancel exactly.  This is the strong condition: it is what makes
the functional descend through the `F^2`-reduction, and it is checked over the
*entire* multiplier space, not a sample.

**(iv) the certificate does not annihilate the right-hand side.**

```
psi(-S^2 * sparseSource) =
  -1592442638233062906051277041120676344503450345832092406850218323740947520623714226921234735595382
  / 706890543246273740725145703412104344206955175830178529448752802894211341730939459913383203635835   (!= 0)
```

Hence `chartDivergence(S,W) - F^2 Q = -S^2 sparseSource` has no solution in
the card's subspace, over ℝ and therefore over ℂ.

**Strengthening.**  The functional in fact annihilates the columns of **all
42840** degree-13 monomials in all five slots (all 8568 degree-13 monomials, not
only the 7143 of the card's system).  So it rules out *any* degree-13 numerators
with no character restriction at all, and any degree-16 quotient.

## The Lean artefact is faithful to that certificate

* `lean/Sol_X2Sixth.lean` is **13210 lines / 2454072 bytes**; **no** `.lean`
  file of the package contains `sorry` or `admit` (14 files checked: the
  template, the twelve modules, the monolith, the build copy, the verifier's
  diagnostic copy).
* Its root theorem states the card's claim **character for character**; the
  README's statement, the monolith's statement and the modular statement
  module's statement are identical, and so is the `#check` line in the
  build log.
* Its `rows` table is exactly the certificate's **715** rows, in order, with
  weights **2 x** the certificate's stored integers; `expF`, `expS`,
  `expSrc` are exactly the platform's `F`, `X2^6`, `sparseSource`.
* I rebuilt the monomial lists `hExp = N^2 S`, `h2Exp j = (N S)(d_{j+1}F)`,
  `C_j`, `F^2` and the monomial-list algebra from the Lean definitions and
  compared them with **all 11440** generated `rfl` lemmas: every list matches
  mine **exactly, in the same order and with the same values**.  Read off the
  Lean's *own* lists, the identities cancel exactly — the descent identity for
  all **291** coupling monomials of degree 16, and the chart identity for all
  **5 x 715** (slot, row) pairs.  The Lean proof is not a vacuous `0 = 0`.
* The **closing constant** — the number the theorem actually hinges on — I
  re-derived independently from the certificate table alone:
  `psi_lean(-S^2 sparseSource) = 9 w(r0) - w(r1)/2` with `r0 = (6,2,15,2,2,1)`,
  `r1 = (1,2,18,3,2,2)`, giving exactly
  `-9060649230902778803412472624834853305829578527118920612028148953366645546036994465986724434174757462789849864519217315840000`,
  which is what the Lean file states, and it is **non-zero**.
  The relations `y_dot_b = -4 psi_cert(-S^2 src)`, `den * y_dot_b =
  y_dot_b_scaled` and `K = -(den*y_dot_b)/2` all hold exactly.
* `lean/gen_card2.py` **regenerates the delivered file byte for byte**
  (sha256 `393608eb95443f36592178e0aa95d68e46fba95d6b332764fe5760cc12241cf9`,
  identical for the regenerated and the delivered text), and the producer's own
  `--validate` reports 6/6 OK.
* The **modular packaging is faithful**: the twelve modules carry the **same
  11547 declarations** as the monolith — same names, same statements, **same
  proof bodies** — with no declaration added, dropped or duplicated.  The only
  difference in the whole tree is the two receipt lines (`#check`,
  `#print axioms`) appended to the statement module.  I also checked that the
  sources the compiler actually read (`/workspace/leanenv/*.lean`) are
  **byte-identical** to the delivered `lean/mod/*.lean`, for all twelve.

## Adversarial probes (all behaved as they must)

* **NEGCTL-1** — perturb **one** certificate weight by `1/denominator`: the
  column annihilation now fails on **2** columns.  Not vacuous.
* **NEGCTL-2** — the same perturbation makes the `F^2`-descent condition fail
  on **4** degree-16 multipliers.  Discriminating.
* **NEGCTL-3** — a chart column built with the *wrong* `pderiv` convention
  (a factor **added** instead of removed) differs from the Lean column.  The
  transcription of `pderiv` is pinned down.
* **NEGCTL-4** — perturbing one coefficient of `sparseSource` changes
  `psi(-S^2 sparseSource)`.  The functional is genuinely sensitive to the
  right-hand side.
* **NEGCTL-5 (new this round)** — the modular packaging is compared *per
  declaration* (statement **and** proof body), not by file slicing.  The first
  version of this probe had a false positive because it split the statement at
  the first `:=`, which occurs inside `(R := C)`; after the fix: 0
  differences over 11547 declarations.  (The weaker, earlier probes are kept in
  the directory for the record.)
* **NEGCTL-6 (new this round)** — the closing constant is re-derived from the
  certificate table alone, with no reference to the Lean file, and matches it
  exactly.  The theorem does not hinge on a hand-copied integer.
* **NEGCTL-7 (new this round, decisive)** — I compiled the package's own
  module sources with the platform's Lean and read the errors off the compiler
  instead of trusting the build logs.  That is how D1-D3 were found, and it is
  also how the final receipt was independently confirmed.

---

# (b) THE LEAN COMPILE EVIDENCE: **PASS**

## (b.1) The module logs, as they stand at 07:00 UTC

| module log | exit status | verdict |
|---|---|---|
| `lean/build/lean_mod_CycleQ2Preamble.log` | **0** (1m45s) | OK |
| `lean/build/lean_mod_Sol_X2Sixth_act1.log` | **0** (17m39s) | OK |
| `lean/build/lean_mod_Sol_X2Sixth_act2.log` | **0** (15m31s) | OK |
| `lean/build/lean_mod_Sol_X2Sixth_act3.log` | **0** (8m26s) | OK |
| `lean/build/lean_mod_Sol_X2Sixth_act4.log` | **0** (8m26s) | OK |
| `lean/build/lean_mod_Sol_X2Sixth_close_j0.log` | **0** | OK |
| `lean/build/lean_mod_Sol_X2Sixth_close_j1.log` | **0** | OK |
| `lean/build/lean_mod_Sol_X2Sixth_close_j2.log` | **0** | OK |
| `lean/build/lean_mod_Sol_X2Sixth_close_j3.log` | **0** | OK |
| `lean/build/lean_mod_Sol_X2Sixth_close_j4.log` | **0** | OK |
| `lean/build/lean_mod_Sol_X2Sixth_close.log` | **0** | OK |
| `lean/build/lean_mod_statement.log` | **0** (29s) | OK — **with the receipt** |

`lean/build/build_mod.log` ends with `statement exit status: 0`.

The statement log in full (`lean/build/lean_mod_statement.log`):

```
=== environment ===
date: 2026-12-23T06:59:48Z
file: /workspace/leanenv/Sol_X2Sixth.lean
=== build ===
Sol_X2Sixth.lean:51:4: warning: Try 'simp at hpsi' instead of 'simpa using hpsi'

Note: This linter can be disabled with 'set_option linter.unnecessarySimpa false'
HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible :
  ¬∃ S W Q,
      S = X 2 ^ 6 ∧
        S ≠ 0 ∧
          IsHomogeneous S 6 ∧
            totalDegree S = 6 ∧
              IsRelPrime F S ∧
                (∀ (j : Fin 5), IsHomogeneous (W j) (6 + 7)) ∧
                  IsHomogeneous Q (2 * 6 + 4) ∧
                    IsCharacter 0 S ∧
                      IsCharacter 1 Q ∧
                        (∀ (j : Fin 5), IsCharacter (numeratorCharacter j) (W j)) ∧
                          gradedLinear S W Q = gradedInhomogeneous S
'HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

real	0m29.497s
=== exit status: 0 ===
```

The `#check` line is **the card's statement** (S = X 2 ^ 6; IsHomogeneous S 6;
totalDegree S = 6; IsRelPrime F S; (∀ j, IsHomogeneous (W j) (6 + 7));
IsHomogeneous Q (2 * 6 + 4); IsCharacter 0 S; IsCharacter 1 Q;
(∀ j, IsCharacter (numeratorCharacter j) (W j));
gradedLinear S W Q = gradedInhomogeneous S), and the receipt names **exactly**
`propext, Classical.choice, Quot.sound` — no `sorryAx`.

## (b.2) My own independent reproduction of the receipt

I did not take the producer's log on trust.  I compiled the package's
**current** statement module myself, from my own copy, into my own output
directory (`lean_mod_statement_MINE_FINAL.log`):

```
=== environment ===
date: 2026-12-23T07:00:52Z
lean: Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
source: MY COPY of the package's lean/mod/Sol_X2Sixth.lean
        (byte-identical to the package's: yes)
=== build ===
Sol_X2Sixth.lean:51:4: warning: Try 'simp at hpsi' instead of 'simpa using hpsi'
HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible :
  ¬∃ S W Q,
      S = X 2 ^ 6 ∧ ... ∧ gradedLinear S W Q = gradedInhomogeneous S
'HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

real	0m30.796s
=== exit status: 0 ===
```

Same receipt, same exit status, from my own invocation.

## (b.3) The monolithic single-file build, for the record

`lean/build/lean_Sol_X2Sixth.log`: `real 20m16.629s`, **exit status 137**
(128 + SIGKILL), with `dmesg` showing
`oom-kill:constraint=CONSTRAINT_MEMCG ... task=lean` — the compiler was
killed by the 5 GB cgroup limit while still elaborating, with **no Lean error
message and no axiom receipt**.  Exit 137 is neither a success nor a proof
failure; it is why the proof is compiled in modules.

---

# (c) EVERY DISCREPANCY, WITH EXACT NUMBERS

**D1 — the statement module of the modular packaging carried a stray
`end HodgeComputer.CycleQ2` (line 12).  ERROR IN THE PACKAGE — FOUND BY ME,
FIXED BY THE PRODUCER AT 06:59.**
Lean: `error: Invalid name after 'end': 'HodgeComputer.CycleQ2' contains too
many components`; exit status **1**.  Origin: `lean/package_modular.py`'s
`thm = text[i_thm:i_end] + text[i_end:]`, which carries the **monolith's own**
`end` into the statement module, where there is no matching `namespace`.
**Fix: drop that line.**  The producer's fixed module now has
`'namespace HodgeComputer.CycleQ2' x0, 'end HodgeComputer.CycleQ2' x0` and the
statement build ends in exit 0 with the receipt.

**D2 — the statement step of `lean/build_mod2.sh` compiled a file that does
not exist.  ERROR IN THE PACKAGE — FOUND BY ME, FIXED BY THE PRODUCER AT
06:55.**
It compiled `$PROJ/Sol_X2Sixth_axioms.lean`, which is absent (the copy loop
copies only `$MOD/*.lean`, and `$MOD` has `Sol_X2Sixth.lean`).  The
producer's run gave `no such file or directory (error code: 4294967294)`,
**exit status 1**, and **no receipt at all**; `lean_mod_statement.log` did not
exist for a while.  **Fix: compile `$MOD/Sol_X2Sixth.lean`.**  The script now
does, and the log says `file: /workspace/leanenv/Sol_X2Sixth.lean`.

**D3 — the close module of the first 7-module packaging closed its namespace
twice.  ERROR IN THE PACKAGE — FOUND BY ME, FIXED BY THE PRODUCER AT 06:37.**
`'namespace HodgeComputer.CycleQ2' x1, 'end HodgeComputer.CycleQ2' x2`; Lean:
`error: end HodgeComputer.CycleQ2 [anonymous]`; exit status **1**.  The
producer re-cut the close module into `Sol_X2Sixth_close` +
`Sol_X2Sixth_close_j0..j4`; all six now build with exit 0 and all twelve
modules are namespace-balanced.

**D4 — `lean/build/Sol_X2Sixth_axioms.lean` is still stale.  ERROR IN THE
PACKAGE (minor, still open).**  It is the monolithic file as of 04:57, i.e.
**before** the round-2 fixes; diff against the delivered
`lean/Sol_X2Sixth.lean`:

```
368c368
< /-- The 715 certificate rows: a degree-22 exponent and its weight. -/
---
> /-- The 715 certificate rows: a degree-28 exponent and its weight. -/
1182c1182
< The functional 'psi' is a weighted sum of 715 monomial coefficients in degree 22.
---
> The functional 'psi' is a weighted sum of 715 monomial coefficients in degree 28.
1378c1381  (rowSum_A, rowSum_B: ':=' -> ':= by')
```

So the monolithic build evidence (exit 137) was produced on a file that **could
not have elaborated**: with `lemma rowSum_A : ... :=` followed by
`  simp [rows]`, Lean parses `simp [rows]` as a *term*, not a tactic, and
reports `unknown identifier 'simp'`.  The OOM kill happened before the error
could be printed.  The exit-137 monolithic log therefore does not even
establish that the monolithic file type-checks; the producer's fix (adding the
two `by`s) is necessary and correct, and the delivered file now has it.  The
stale copy should be refreshed or removed so that it cannot be mistaken for the
file that was compiled.

**D5 — the card's original issue text: "rank(A) = 7143 over F101" is FALSE.
ERROR IN THE CARD'S ISSUE TEXT (not in the package).**  My own sparse Gaussian
elimination over ℤ₁₀₁ on `elimination/system_f101.json`
(15424 x 7143, 224848 non-zeros), exact integer arithmetic:

```
RANK(A) over F101 = 5005  (32s)
basis nnz avg = 85.2, max = 333
rank of [A|b] over F101 = 5006
```

The pivot count saturates at 5005 from row 10000 of 15424 onwards.  The
package's own regenerated files agree (`rank_f101.json`: 5005;
`rank_f7.json`: 5005; `rank_f13.json`: 5005).  **The card's 7143 is the
column count and is false; the correct figure is 5005.**  The package's README
and NEXT_STEP already flag this for the human.

**D6 — the card's original issue text: the mod-p inference to ℝ is
INVALID.  ERROR IN THE CARD'S ISSUE TEXT (not in the package).**  Inconsistency
modulo `p` does not imply inconsistency over ℝ (e.g. `M = [p]`,
`b = 1` is infeasible over ℤₚ and feasible over ℝ).  The
delivered certificate is an **exact rational** Farkas certificate, so the
theorem does not depend on that inference; the package's README already flags
it.  I verified the mod-101 relation separately: `omega^T A = 0` on all 7143
columns and `omega.b = 4 (mod 101) != 0` — a valid Farkas certificate over
ℤ₁₀₁, but not a proof over ℝ.

**D7 — the README's claim that "the rank of the system over ℝ is 5005 (the
same as over F101 here)".  OVERSTATEMENT IN THE PACKAGE (minor, still open, not
load-bearing).**  The rational rank is **not** measured anywhere; only the
modular ranks (5005 over ℤ₁₀₁, ℤ₇, ℤ₁₃) are.
What the rational certificate does establish is the *existence* of a non-trivial
left null vector over ℝ, i.e. `rank_ℝ(A) <= 7142`; it does not
determine the rational rank.  Nothing in the proof depends on the figure.

**D8 — three scalings of the same functional are in play.  NOT AN ERROR; a
reader must not mix them up.**

| object | value |
|---|---|
| `psi_cert` = the certificate weights `rows[i][1]/denominator` | `psi_cert(-S^2 sparseSource) = -1592442638233062906051277041120676344503450345832092406850218323740947520623714226921234735595382 / 706890543246273740725145703412104344206955175830178529448752802894211341730939459913383203635835` |
| `certificate.json` `y_dot_b` | `6369770552932251624205108164482705378013801383328369627400873294963790082494856907684938942381528 / 706890543246273740725145703412104344206955175830178529448752802894211341730939459913383203635835` |
| the Lean table `rows` | the certificate's stored integers **x 2** (the generator's even scale factor `D = 4022052099850523166766130494167427582808423710155073685429359220961660744905073966730941322957975945793792353332884275200000` = 2 x the denominator) |

The relations are exact and I re-checked them: `y_dot_b = -4 psi_cert(-S^2 src)`,
`den * y_dot_b = y_dot_b_scaled`, `K = -(den*y_dot_b)/2`, and
`psi_lean(-S^2 src) = 9 w(r0) - w(r1)/2 = K`.

**D9 — the package was a moving target during this round (reproducibility).**
Files I certified, with the sha256 I certified:

```
073e4ffdb6e0b52defb5e54fb3388a49b3dbede2d437a4be47e19fe8adfe4511  model/cq2.py
aa1ad1ad19e403934d525a2f63a2ffa73f2a4accd615e7a3bd81977e4f52f12f  elimination/certificate.json
95195157ab145d911d7df87fe418cbd6b11ebf584ac83465e5b01b83a0c9581d  elimination/system_f101.json
393608eb95443f36592178e0aa95d68e46fba95d6b332764fe5760cc12241cf9  lean/Sol_X2Sixth.lean
ef14de4e3f972bc3ef9bd248f8950865a337cca5ee4c7595b360c8d1141d9462  lean/gen_card2.py
279354b89e5df7cfa8e32a9b7da7e12c188ab1c1a2d0b81ece6f0ce7df0974dc  lean/package_modular.py
0c8a56269228de903bb8b7f4a59cae4a264f1d12c4cf75cabfd0cd65a9405d2c  lean/build_mod2.sh
```

`model/cq2.py`, `elimination/certificate.json`, `elimination/system_f101.json`,
`lean/Sol_X2Sixth.lean` and `lean/gen_card2.py` are **byte-identical to the
states I certified in round 1** (the same sha256s), so the mathematical side of
this round's re-verification is against exactly the same bytes.  `lean/mod/`
(7 modules -> 12), `lean/package_modular.py` and `lean/build_mod2.sh` were
**regenerated while I was verifying**; my packaging probes were re-run against
the final twelve-module set and my own Lean builds were run against the
package's current sources.

**D10 — the round-1 findings D1-D7 are closed.**  The producer's fixes are
present and my re-run confirms them: the model uses the degree-13 unknowns
(7143, degree 28) and the degree is a parameter with the cubic card's
`deg=10` passed explicitly; `rank_f101.json` now holds the F101 run;
`eliminate.py`'s docstring no longer claims rank 7143 or a "witness row 7144"
(the right-hand side lives in rows **4885** and **4888**); the two doc comments
in the Lean file say "degree 28"; and the two `by`s are in place.

**D11 — dead ends left in the elimination directory (context, no impact).**
`elimination/exact_null.log` ends in `ZeroDivisionError: singular system`,
`elimination/float_consistency.log` in a broadcasting `ValueError`.  These
are failed intermediate attempts; the delivered certificate comes from the
other path, which I verified end to end.

**D12 — the README's `<<MODULAR-BUILD-RESULT>>` placeholder is still
unfilled (minor, open).**  The section that should carry the modular build
outcome is still a literal placeholder, so the package's own summary of the
build is incomplete — even though the build itself now succeeds.

---

# (d) WHAT IS AND IS NOT ESTABLISHED

**Established.**

1. The certificate is a valid rational separating functional for the card's
   system: it annihilates all 7143 chart columns exactly, annihilates every
   one of the 20349 degree-16 multipliers of `F^2` exactly (291 non-trivial
   coupling points), and does not annihilate `-S^2 sparseSource`.  The
   theorem therefore holds over ℝ and hence over ℂ.
2. The Lean artefact is faithful to that certificate: no `sorry`, no `admit`,
   the card's statement verbatim, the 715-row table and all 11440 generated
   data lemmas equal to my own re-derivation of the platform's definitions, the
   closing constant re-derived from the certificate alone, and the generator
   reproducing the file byte for byte.
3. The modular packaging carries the same 11547 declarations with the same
   statements and the same proof bodies as the monolith, and the sources the
   compiler read are byte-identical to the delivered ones.
4. The measured rank of the reduced matrix over ℤ₁₀₁ is
   **5005** (and 5006 for the augmented matrix), so the card's claimed 7143 is
   false.
5. **The theorem is kernel-checked by Lean 4.33.1 and depends on exactly
   `propext, Classical.choice, Quot.sound`**, both in the package's own
   statement log (exit 0) and in **my own independent build** of the same
   source (exit 0, same receipt).

**NOT established.**

1. Anything about the *cubic* card (`S = X2^3`), whose figures appear in the
   same model file and whose Lean template is in the same package.
2. The producer's own checkers (`elimination/verify_certificate.py`,
   `gen_card2.py --validate`) as independent evidence — I ran the generator's
   validation for corroboration only, and re-derived everything myself.
3. The general correctness of the *generator*; I checked its **output**, which
   is the property that matters.
4. That the **monolithic** file compiles: it is still OOM-killed on this
   machine, and the copy in `lean/build/` is stale (D4).  Only the modular
   build is established.

---

# (e) KEY NUMBERS

```
columns of the chart system                 7143   (per slot 1428 1425 1431 1431 1428)
column degree / character                    28 / 1
all degree-13 columns annihilated           42840  (8568 monomials x 5 slots)
certificate rows                             715   (all of degree 28)
common denominator                          124 digits
F^2 monomials                                 45
degree-16 multipliers checked               20349
non-trivial F^2 coupling points              291
psi(-S^2 * sparseSource)                    -1592442638233062906051277041120676344503450345832092406850218323740947520623714226921234735595382
                                            / 706890543246273740725145703412104344206955175830178529448752802894211341730939459913383203635835  (!= 0)
certificate y_dot_b                          6369770552932251624205108164482705378013801383328369627400873294963790082494856907684938942381528
                                            / 706890543246273740725145703412104344206955175830178529448752802894211341730939459913383203635835
Lean closing constant K                      -9060649230902778803412472624834853305829578527118920612028148953366645546036994465986724434174757462789849864519217315840000
                                            (= psi_lean(-S^2 sparseSource), != 0)
Lean file                                   13210 lines, 2454072 bytes
sorry / admit in the package                 0 / 0   (all 14 .lean files)
declarations carried by the modular modules  11547   (identical statements AND proof bodies)
generated contribution lemmas verified      11440   (all match, in order, same values)
rank(A) over F101  (my own computation)      5005   (the card's claimed 7143 is FALSE)
rank([A|b]) over F101                         5006
omega.b mod 101                               4 (!= 0)
monolithic build                             exit status 137 (OOM-killed), no axiom receipt
modular build, 12 modules                    all exit status 0
statement module receipt                     #print axioms -> [propext, Classical.choice, Quot.sound]
statement module, my own build               exit status 0, same receipt
```

---

# (f) FILES IN THIS DIRECTORY

```
VERDICT2.md                  this file
verifier_card2.py/.log       33 checks: model vs Lean, the columns, the certificate, 4 adversarial controls
lean_data_check.py/.log      25 checks: the Lean data tables vs my own re-derivation
farkas_exact_check.py/.log   4 checks: the Farkas relation over ℝ and over ℤ₁₀₁
farkas_full_exact.py/.log    the Farkas relation over ℝ on ALL 7143 columns
rank_check.py/.log           the rank over ℤ₁₀₁, my own sparse elimination
closing_constant_check.py/.log  the closing constant re-derived from the certificate alone
statement_check.py/.log      the theorem statement across README / monolith / module
mod_faithful.py/.log         the modular packaging: the same declaration names and statements
mod_body_probe3.py/.log      the modular packaging: the same proof bodies too
mod_body_probe.py, mod_body_probe2.py, mod_body_diff.py, mod_slice_probe.py
                             the earlier, weaker versions of that probe (kept for the record)
gen_regen.py/.log            the generator reproduces the delivered Lean file byte for byte
gen_validate.log             the producer's own generator validation (corroboration only)
build_poll.log, build_poll2.log   my watchers of the producer's build logs
lean_mod_close_MINE.log          MY build of the close module   (exit 1, the Lean error)
lean_mod_statement_MINE.log      MY build of the statement module (exit 1, unknown module prefix)
lean_mod_close_FIXED.log         MY build of a copy with the duplicate 'end' removed (exit 0)
lean_mod_statement_FIXED.log     MY build of the statement module against it (exit 1, stray 'end')
lean_mod_statement_FIXED2.log    MY build with the stray 'end' also removed (exit 0 + the receipt)
lean_mod_statement_MINE_FINAL.log  MY build of the CURRENT package statement module (exit 0 + the receipt)
my_build.sh, my_fixed_build.sh, my_final_build.sh, my_final2.sh   my build drivers
fixed/, fixed2/, final/, oleans/, oleans2/, oleans3/   my build trees (the package was never written to)
run_round2.sh, round2_runner.log my runner
```

I did not modify anything in the package.  Every file I wrote is in this
directory.
