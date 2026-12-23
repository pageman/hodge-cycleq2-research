# VERDICT2 — independent verification of card 3f8b747a

**Card:** `HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible`
(card id `3f8b747a-4e5a-5ca9-a797-216be9834012`, issue
https://github.com/pageman/hodge-cycleq2-research/issues/3)

**Verifier:** independent agent, did not write the artefacts, did not import / copy / run
the prover's generator `lean/gen_monomials.py`, did not reuse the earlier checkers in
`cards/3f8b747a/verify/` or `cards/3f8b747a/independent/`.  Python 3.11.2, standard
library only, exact rational arithmetic (`fractions.Fraction`), no floating point, no
numpy/scipy, no Lean build (the Lean environment belongs to another process).

**Artefacts under test**

| file | bytes | activity lemmas | certificate rows |
|---|---|---|---|
| `lean/gen/Sol_mon_J0.lean` … `Sol_mon_J9.lean` | 242 226 – 525 358 | 1 552 – 3 040 each (23 728 total) | 97 – 190 each |
| `lean/gen/Sol_monomials.lean` (= `lean/Sol_monomials.lean`, md5 identical) | 3 822 310 | 23 728 | the ten branch tables |
| `lean/Sol_X2Cubed_template.lean` (raw table for J = 3) | 370 174 | 2 320 | 145 |
| `certificates/shadow_J0.json` … `shadow_J9.json` | 67 900 – 182 206 | – | 97 – 190 each |

**My checker:** `independent2/independent_check2.py`  ·  **log:** `independent2/independent_check2.log`
(deep variant: `independent2/independent_check2_deep.log`)

---

## VERDICT: FAIL

**One discrepancy (D1).** It is a single stray character, it sits in the root theorem of
the combined file only, and it is very likely fatal to that file.  Every other check in
the brief passed, including the mathematical heart of the card.

The mathematics behind the card is **correct**: for each of the ten degree-three
character-zero monomials the certificate functional really does annihilate every column
of the chart system and every multiple of \(F^2\), and really does not annihilate
\(-S^2\,\mathrm{sparseSource}\).  The Lean files transcribe that certificate
faithfully, every activity lemma is exactly what the file's own algebra computes, and
every closing number is arithmetically consistent.

The **artefact as delivered**, however, does not satisfy acceptance criterion 5 and
does not carry the card's statement character-for-character; the deviation is a second
colon in the type of the root theorem, which in Lean 4 is a syntax error.  So the file
that is supposed to *be* the proof of the card is, as it stands, not a proof.

---

## D1 — stray colon in the root theorem of the combined file (exact location)

**File:** `cards/3f8b747a/lean/gen/Sol_monomials.lean` (and the byte-identical copy
`cards/3f8b747a/lean/Sol_monomials.lean`), **lines 32480–32482**:

```
32480: theorem solution :
32481:  :
32482:     ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
```

The card's own statement (`cards/3f8b747a/lean/monomials_statement.lean`) reads

```
theorem HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible :
    ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
```

so the root theorem of the combined file carries a **doubled colon**.  After removing
the theorem name and normalising whitespace, the two statements first differ at
character 2:

```
card : ...: ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : Amb...
root : ...: : ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : A...
```

After deleting that one extra colon, the two statements are identical modulo
whitespace (a character-level diff shows exactly one further difference, a leading
space): the ten disjuncts, in the same order, and all ten remaining conjuncts.  So the
*proposition* is the same — but the text is not, and Lean 4 parses a declaration as
`theorem ident : term := proof`,
where the type is a *term*.  A term cannot begin with `:` in Lean 4 (the type
ascription `e : T` is postfix), so `theorem solution : : T := by …` is, to the best of
my knowledge, a parse error.  I could not confirm this by compiling: I was told not to
run any Lean build, and the Lean environment is owned by another process.  Flagging it
as a probable compile blocker and as a violation of the "character by character"
requirement.

*Scope of the damage:* the ten per-monomial files are **not** affected —
`gen/Sol_mon_J0.lean:3242` and the nine siblings read
`theorem solution : ¬ ∃ (S : AmbientPoly n) …` with a single colon, and the ten branch
theorems inside `Sol_monomials.lean` (`theorem no_solution : …`, lines 3243, 5582,
8856, 12011, 14911, 18270, 22190, 25838, 29180, 32437) are clean.  The pattern
`^ :$` occurs **exactly once** in the whole Lean tree of this card — in the new
combined file.

*Fix:* delete line 32481 (or join it into line 32480).  Nothing else has to change.

---

## What I checked, and what it showed

### 1. Transcription — `rows` in each file vs the certificate table  (0.0 s)

For every \(J\): the exponent support of the file's `rows` is *identical* to the
support of the certificate table, and the file's weights are a **single scalar multiple**
of the certificate weights (no per-row drift):

| J | monomial (S) | rows | scalar (file = scalar × certificate) |
|---|---|---|---|
| 0 | X4³ | 131 | 53 496 118 960 128 |
| 1 | X3 X4 X5 | 97 | 696 572 866 944 |
| 2 | X2 X3² | 152 | 5 120 962 560 |
| 3 | X2³ | 145 | 1 (vs the **raw** table of `Sol_X2Cubed_template.lean`) |
| 4 | X1 X3 X4 | 130 | 311 040 |
| 5 | X0 X4² | 157 | 4 334 176 304 640 |
| 6 | X0 X3 X5 | 190 | 9 769 315 946 397 696 |
| 7 | X0 X1 X3 | 174 | 85 995 561 600 |
| 8 | X0² X4 | 156 | 933 120 |
| 9 | X0³ | 151 | 206 389 347 840 |

* **J = 3** is the declared exception: the file uses the raw 145-row table of the older
  template, **not** `shadow_J3.json` (154 rows, a different functional).  The two are
  genuinely different functionals for the same monomial (different supports), exactly as
  the campaign recorded; this is not an error, but the file's closing number therefore
  belongs to the *raw* certificate (see §4).
* `expS` equals the certificate's `S_exp` for every \(J\); the `S_eq` lemma states
  the same monomial (checked by parsing the Lean monomial expression); `expF` equals the
  platform's `F` and `expSrc` equals the platform's `sparseSource` in all ten files.
* The combined file's ten namespaces carry byte-equal `rows`/`expF`/`expS`/`expSrc`
  to the ten per-monomial files.

### 2. Activity lemmas — every `contrib`/`contrib0` lemma against my own model  (1.3 s)

I re-implemented the monomial-sum algebra (`mlsumS`, `mlmulS`, `mladdS`, `mlscaleS`,
`mlpderivS`, `sleB`, `ssub`, `sadd`, `sunit`, `contrib`, `contrib0`) from the
Lean definitions in the files themselves, then recomputed **every** contribution list.

* **47 456 activity lemmas checked, 0 mismatching** (23 728 in the ten per-monomial
  files + 23 728 re-checked inside the ten namespaces of the combined file).
* Every one is closed by `:= by rfl` (no tactic, no `sorry`).
* Every lemma *name* agrees with its statement (family, family index, derivative index).
* The multipliers `hExp`, `h2Exp 0..4`, `cExp 0..4`, `f2Exp`, `nExp` of each file
  were also compared, as polynomials, with the platform's own expressions (§3b) — so the
  activity tables are attached to the *right* multipliers, not just to self-consistent
  ones.

### 3. The closing check — platform scale, exact rational arithmetic  (14.5 s)

I transcribed `F`, `sparseSource`, `chartDivergence`, `normal`, `pderiv`,
`sixthRootWeight`, `numeratorCharacter` myself from
`/workspace/leanenv/Definitions/*.lean` (not from the prover's generator) and built the
columns from scratch.

* For each of the ten monomials: **5 519 columns** (2 516 character-restricted degree-10
  `W j` columns + 3 003 `F^2 X^q` multiples) were formed by direct evaluation of the
  Lean `chartDivergence` formula and by exact multiplication — **all 55 190 columns are
  annihilated** by the certificate functional, exactly.
* Every column is homogeneous of degree 22 (as it must be).
* `psi(-S^2 · sparseSource)` is **non-zero** for all ten monomials, and equals the
  number the file closes with.
* The 2 516 character-restricted columns per monomial reproduce the campaign's count
  (2 516) and the 3 003 `F^2` multiples reproduce its count (3 003).

### 3b. The files' multipliers against the platform's polynomials  (0.7 s)

Independently of the above, the files' own claimed identities were checked numerically:
`nExp = pderiv 0 F`, `hExp = (normal F)^2 S`, `h2Exp j = normal F · S · pderiv_{j+1} F`,
`cExp j = pderiv_{j+1} F · (S·pderiv_0 normal + normal·pderiv_0 S) − normal·(S·pderiv_{j+1} normal + normal·pderiv_{j+1} S)`,
`f2Exp = F^2`, and the `chartDivergence_eq` expansion (the platform's
`chartDivergence S W` vs the expansion in the file's multipliers) on 200 sampled
(slot, monomial) pairs per monomial.  All ten monomials: exact agreement.

### 4. The value — the campaign's "model factor 4" note is **refuted** as stated  (0.0 s)

The brief asks whether the certificate files record the value in a scale that differs
from the platform scale by the factor 4.  Numerically, for all ten \(J\):

| J | certificate file's `rhs.value` | \(\psi_{\text{cert}}(-S^2\,\mathrm{sparseSource})\) [platform] | \(\psi_{\text{cert}}(-S^2\cdot 4\,\mathrm{sparseSource})\) [model] |
|---|---|---|---|
| 0 | 3/110591 | **3/110591** | 12/110591 |
| 1 | −3981288/276481 | **−3981288/276481** | −15925152/276481 |
| 2 | 166338722303081/1693440 | **166338722303081/1693440** | 166338722303081/423360 |
| 3 | 456193/124415 | **456193/124415** | 1824772/124415 |
| 4 | 497657/10 | **497657/10** | 995314/5 |
| 5 | −13824/7 | **−13824/7** | −55296/7 |
| 6 | −41018203/2130048 | **−41018203/2130048** | −41018203/532512 |
| 7 | −41471/5 | **−41471/5** | −165884/5 |
| 8 | 2 | **2** | 8 |
| 9 | 3/4 | **3/4** | 3 |

**The value recorded in `shadow_J*.json` is the PLATFORM-scale value**
(`psi(-S^2 · sparseSource)` with the platform's own `sparseSource`), *not* the
model-scale value.  The factor 4 is real, but it sits between the two *scales*, not
between the file and the platform:

* model columns (Fint = 2F) = **exactly 4 ×** the platform columns — checked
  numerically on 300 sampled columns per monomial, and `psi` annihilates the model
  columns too;
* model right-hand side (`src_int` = 4·`sparseSource`) = **exactly 4 ×** the platform
  right-hand side, so `psi(-S^2 · 4 sparseSource)` = 4 · `psi(-S^2 · sparseSource)`.

So the exact factor observed between the recorded value and the platform value is
**1** (they are equal); the factor **4** appears between the model scale and the
platform scale, and the campaign's README sentence ("the recomputed right-hand side
value equals the value recorded in the certificate file times the scale factor 4") is
correct only because the recomputation was done in the model scale.

**The Lean files' closing numbers** are the platform-scale value multiplied by the
integer scalar that clears the denominators of the certificate rows — the same scalar as
in the transcription table above (e.g. J0: 3/110591 × 53 496 118 960 128 = 1 451 188 224,
which is exactly the number the file closes with).  For **J = 3** the Lean closing number
225 921 215 321 919 936 is the platform-scale value of the **raw** table's functional
(the shadow certificate's value 456193/124415 belongs to the other, shadow functional —
also correct, and also non-zero).

### 5. File-level checks  (0.7 s)

* **No `sorry`, no `admit`, no `axiom` declaration** in any of the eleven files
  (checked by regular expression over the whole text, not just over lemmas).
* The ten branch theorems inside `Sol_monomials.lean` (`Monomial_J0.no_solution` …
  `Monomial_J9.no_solution`) each carry the **same ten remaining conjuncts** as the
  card statement and the monomial of the corresponding disjunct, **in the card's own
  order**: X4³, X3X4X5, X2X3², X2³, X1X3X4, X0X4², X0X3X5, X0X1X3, X0²X4, X0³.
* The root theorem applies the ten branches with the right hypotheses:
  `exact Monomial_J<k>.no_solution ⟨S, W, Q, hk<k>, h1, …, h9, heq⟩` for k = 0…9, in
  order, and the `rcases hS with hk0 | … | hk9` matches the disjunct order.
* The ten per-monomial files each prove their own monomial with the same hypotheses.
* The root theorem's statement is identical to the card statement **apart from D1**.
* The ten monomials in the statement as rendered in `NEXT_STEP.md` (the issue's order)
  are the same ten monomials as in `monomials_statement.lean` (reversed order), and the
  hypothesis lists are identical character-for-character modulo whitespace.  The GitHub
  issue itself could **not** be fetched (no network from this sandbox).

### P. Adversarial probes  (14.1 s)

* **Model scale** (Fint = 2F, src_int = 4·sparseSource): on 300 sampled columns per
  monomial the model column is exactly 4× the platform column and is annihilated by
  `psi`.
* **Tightness / single-weight perturbation**: for every monomial, **every** certificate
  row is seen by at least one column (131/131, 97/97, 152/152, 145/145, 130/130,
  157/157, 190/190, 174/174, 156/156, 151/151 — no slack rows), and perturbing the
  first three weights of each certificate by +1 breaks the annihilation of at least one
  column (3/3 for every monomial).  The annihilation is therefore not vacuous.
* **Deep mode** (`--deep`, log `independent2/independent_check2_deep.log`): the
  certificate was additionally tested against **every** degree-10 monomial in **every**
  slot — 18 018 columns per monomial (3 003 × 5 numerators + 3 003 multiples of \(F^2\)),
  180 180 columns in total — not only the character-restricted ones.  **All of them are
  annihilated** for all ten monomials.  So the certificate is *stronger* than the card's
  statement needs: the character hypothesis on \(W j\) is **not** load-bearing for this
  certificate (the chart column is a graded object, so the functional sees one character
  component only).  That is a strengthening, not a defect, but it is worth knowing: the
  proof would go through even with the character hypotheses dropped.  The deep run
  reports exactly the same single discrepancy, D1.

---

### Negative control - is my checker sensitive?

Two planted defects, on TEMPORARY COPIES inside independent2/ (deleted afterwards;
no project file was touched):

* changing one activity lemma's multiplicity (contrib_hExp_1_4, 1 -> 2) -> the checker
  reports the mismatch against the model (1 of 2096 lemmas flagged);
* changing one certificate weight by 1 (Sol_mon_J0.lean, the weight at the exponent
  (0,0,1,0,4,17)) -> the checker reports that one F^2 column is no longer annihilated.

So the two headline checks (activity lists, column annihilation) are not vacuous.

## What I did NOT check (explicitly)

1. **No Lean compilation, elaboration or `#print axioms` audit.**  I was instructed not
   to touch the Lean toolchain or run any Lean build.  Therefore I have **not** proved
   that the eleven files elaborate, that the `rfl` closures really close in the kernel,
   that the `simp`/`ring`/`Finset.sum_congr` steps used in the branch proofs
   succeed, that the `asN`/`cast5` bridges are accepted by instance resolution, or
   that the final theorem uses no classical axioms beyond the three standard ones.  The
   claim "this file compiles" is exactly what I could not test — and D1 is precisely a
   place where that claim is in doubt.
2. **The GitHub issue text** (issue #3) was not reachable from this sandbox; the
   comparison was made against the card's local statement file
   `lean/monomials_statement.lean` and the statement reproduced in `NEXT_STEP.md`.
3. I did not re-derive the certificates from scratch — they are the artefacts under test;
   I verified them.  I did not read the prover's generator `lean/gen_monomials.py`.
4. The auxiliary `certificates/cq2_exact_J*.json` files (a different, older family of
   tables) were not examined; they are not read by the Lean pipeline.
5. The earlier checkers in `verify/` and `independent/` were neither trusted nor
   re-run; every number above is recomputed by my own code.

---

## Timings (single machine, Python 3.11.2)

| check | seconds |
|---|---|
| 1 transcription | 0.0 |
| 2 activity lemmas (47 456 lemmas) | 1.3 |
| 3 closing (55 190 columns) | 14.5 |
| 3b multipliers + chart expansion | 0.7 |
| 4 value | 0.0 |
| P probes (model scale + perturbation) | 14.1 |
| 5 file level | 0.7 |
| **total (standard run)** | **38.6** |
| deep run (`--deep`, 180 180 columns) | 56.4 total, of which 35.8 in the closing check |

## Reproduction

```
cd /workspace/_hxn_work/worktrees/3f8b747a/cards/3f8b747a/independent2
python3 independent_check2.py            # standard run  -> independent_check2.log
python3 independent_check2.py --deep     # adversarial deep run
```

The checker exits 1 while D1 is present and prints `VERDICT: FAIL`.
