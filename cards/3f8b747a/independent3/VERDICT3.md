# VERDICT3 — independent verification of card 3f8b747a

**Card:** `HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible`
(card id `3f8b747a-4e5a-5ca9-a797-216be9834012`, issue 3 of `pageman/hodge-cycleq2-research`)

**Verifier:** independent agent. I did not write any artefact of this card, did not import,
execute or copy `lean/gen_monomials.py`, `verify/verify_certificates.py`,
`independent/independent_check.py`, `independent2/independent_check2.py` or `model/cq2.py`.
The platform model below was transcribed by hand from `/workspace/leanenv/Definitions/*.lean`
(the sha256 of the nine files is printed at the top of my log).

**My checker:** `independent3/independent_check3.py`  ·  **log:** `independent3/independent_check3.log`
(Python 3.11.2, standard library only, exact rational arithmetic with `fractions.Fraction`,
no floating point, no numpy/scipy; **no Lean or lake process was started** — the Lean side
is judged from the logs and from reading the files).

---

## VERDICT: PASS

**415 checks run, 415 passed, 0 failed.** 13 *findings* are recorded below; they are three
distinct discrepancies (D2, D3, D4), none of which affects the truth of the card's statement
or the validity of the proof.

The previous round's **D1 is genuinely fixed**: the doubled colon in the root theorem of the
combined file is gone, the file now parses as `theorem solution : <type> := by …`, and the
card's statement is carried **verbatim** (modulo whitespace) by *both* root theorems —
`lean/Sol_monomials.lean:32490` and `lean/mod/Sol_monomials.lean:21`.

What I verified independently, with my own model and my own arithmetic:

| quantity | count |
|---|---|
| certificate functionals re-checked against the chart system and the multiples of \(F^2\) | 10 |
| chart columns annihilated per monomial | 86–183 (see §B) |
| multiples of \(F^2\) annihilated per monomial | 24–42 |
| full chart system per monomial (character-restricted) | 2 516 chart columns + 499 \(F^2\) multiples |
| deep probe (character restriction dropped) | 15 015 chart columns + 3 003 \(F^2\) multiples per monomial |
| activity lemmas recomputed from the files' own algebra | **71 184** (23 728 self-contained + 23 728 combined + 23 728 modular) |
| Lean `ring` steps re-derived (slot coefficients) | 5 541 (1 510 chart slots + 337 \(F^2\) slots, per packaging, × 3) |
| closing numbers re-derived | 40 (30 `psi_inhomogeneous` + 10 closing steps) |
| Lean files scanned for `sorry` / `admit` / `axiom` | 35 generated files, 0 hits |
| Lean files scanned for syntax defects | 37 |
| build logs read | 27 (23 compiler logs + 4 summary logs) |

---

## The three findings (discrepancies)

### D2 — `lean/build/build_all.log` contradicts the compiler's own record for the combined build

**File:** `cards/3f8b747a/lean/build/build_all.log`, lines 1–6 (whole file).

```
=== build started 2026-12-22T21:32:28Z ===
--- Sol_mon_J1 ---
J1 exit status: 0
--- Sol_monomials (with #print axioms) ---
combined exit status: 0
=== build finished 2026-12-22T21:44:30Z ===
```

**versus** `cards/3f8b747a/lean/build/lean_combined.log` — the compiler's own output for the
same target (`build/Sol_monomials_axioms.lean`):

```
build_combined1.sh: line 19:  8975 Killed   lake env lean --threads=1 "$OUT/Sol_monomials_axioms.lean"
=== exit status: 137 ===
/workspace/_hxn_work/check2.sh: line 43:  8833 Killed   lake env lean "work/$(basename "$FILE")"
=== exit status: 137 ===
```

and `lean/build/build_combined.log`: `combined exit status: 137`.

**Reading.** Two logs in the same directory give contradictory exit statuses for the same
build target, and the `0` contradicts the prover's own claim 5 and the card README
("the compiler was killed by the 5 GB limit of the container").  The 21:32 run predates the
current combined file: `lean/build/Sol_monomials_axioms.lean` is dated 21:50:09 and is
byte-identical to `lean/Sol_monomials.lean` except for the appended receipt (I diffed them:
the only difference is the trailing `\n#print axioms solution\n`).  The file that the 21:32
run compiled is therefore unrecoverable, and it was certainly not the file that was killed at
21:50 (12 min vs 8 min 36 s, and the 21:32 run got past the point where the 21:50 run died).

**Impact.** None on the proof.  But the delivered `build/` directory contains a summary log
that asserts a successful combined build; a reader (or a later automated audit) would take it
at face value.  **Fix:** delete `build/build_all.log` (it describes a superseded file state),
or regenerate it from the surviving compiler logs.  The compiler logs themselves are
self-consistent: every `lean_*.log` records the compiler's own status, and `Killed` always
goes with 137.

### D3 — the eleven modular compiler logs predate the sources they claim to compile

**Files:** `lean/build/lean_mod_CycleQ2Preamble.log` (compile 22:07:35),
`lean/build/lean_mod_Sol_mon_J0.log` … `lean_mod_Sol_mon_J9.log` (22:08:22 … 22:42:08).

**Evidence.** Each of those logs records `file: /workspace/leanenv/<name>.lean`, and every
one of those files has mtime **22:49:56–22:49:57**, i.e. *after* the build that the log
documents.  The whole Lean tree was rewritten in one generator run at 22:49:55
(`lean/gen_monomials.py` itself has mtime 22:49:54), so the modular branch modules as they
stand today are not the bytes that were compiled at 22:08–22:46.

**Resolution (this one is recoverable, and I checked the chain).**

1. `lean/Sol_monomials.lean` (22:49:55) and `lean/build/Sol_monomials_axioms.lean` (21:50:09)
   are byte-identical apart from the appended receipt.  Therefore the *branch* content of the
   combined file did not change between 21:50 and 22:49 — the generator's branch data was
   stable across the whole window in which the modular modules were produced (22:07).
2. Each modular branch body is byte-identical to the corresponding namespace of the combined
   file (my check F3: ten branches compared, all identical).
3. The *self-contained* per-monomial files, which carry the same branch content with the
   preamble inlined, **were** compiled after the rewrite: `lean/build/lean_J0.log` …
   `lean_J9.log`, 22:54:12 … 23:32:05, every one with `=== exit status: 0 ===`, and the logs'
   `file:` lines point at the current files with matching mtimes.
4. The modular combined file — the one that carries the card's statement — was compiled at
   22:49:59, i.e. **after** the rewrite: `lean_mod_combined.log` has `=== exit status: 0 ===`
   and the receipt, and the file it compiled
   (`/workspace/leanenv/Sol_monomials_axioms.lean`, md5 `9908f533…` = the card's
   `lean/mod/Sol_monomials.lean`) is byte-identical to the current one (my check E10).

So the proof that the kernel checked is the proof that is in the tree.  **Fix (housekeeping):**
re-run the modular build so that the logs and the sources carry the same timestamp, and keep
the old logs under a name that says what they are.

### D4 — the D1 style survives in the modular twin of the root theorem

**File:** `cards/3f8b747a/lean/mod/Sol_monomials.lean`, **lines 21–23**.

```
21: theorem solution
22:  :
23:     ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
```

**This is harmless.**  Lean 4 is whitespace-insensitive in a declaration header, so the token
stream is `theorem solution : ¬ ∃ … := by …` — exactly the form that was a *syntax error* in
the combined file only because the colon was **doubled** there.  The decisive evidence is
empirical: this very file was compiled at 22:49:59 with `=== exit status: 0 ===` and produced
the axiom receipt (`lean/build/lean_mod_combined.log`).  It is nevertheless the same
cosmetic shape as the defect D1, and the fix was applied inconsistently (the combined file
now reads `theorem solution :` on one line).  **Fix:** join lines 21–22 as
`theorem solution :`.

---

## What I checked, and what it showed

### A. The model (3 checks)

**Method.** I transcribed the platform by hand from `/workspace/leanenv/Definitions/*.lean`:
`F` (the sextic with the three half-coefficient cross terms), `sparseSource` (the two
monomials −9 and 1/2), `normal F = pderiv 0 F`, `chartDivergence`, `gradedLinear`,
`gradedInhomogeneous`, `sixthRootWeight = (2,1,0,3,2,1)` and
`numeratorCharacter j = 5 + sixthRootWeight (j.succ)`.  Then I compared my transcription with
the base polynomials that the Lean files themselves carry (`expF`, `expSrc`) — those are
machine-checked against the platform by the kernel (`F_eq`, `src_eq`), so the two independent
readings must agree.

**Evidence.**

```
[PASS] A1  expF == the platform F             9 monomials, identical: True
[PASS] A2  expSrc == the platform sparseSource {…}
[PASS] A3  normal F == pderiv 0 F             {…}
```

**Result: PASS.**

### B. The mathematics — the certificate functional of each of the ten monomials (41 checks)

**Method.** For each \(J\) I loaded `certificates/shadow_J{J}.json`, formed the functional
\(\psi\) from its `cert_rows`, and evaluated it on the columns of the chart system and on
the multiples of \(F^2\), with my own polynomial arithmetic over `Fraction`.  The column of
slot \(j\) for \(W_j = X^m\) is
\(\mathrm{normal}^2 S \partial_{j+1} X^m - \mathrm{normal}\, S \partial_{j+1} F \partial_0 X^m + C_j X^m\),
where \(C_j = \partial_{j+1}F (S\partial_0 \mathrm{normal} + \mathrm{normal}\partial_0 S) - \mathrm{normal}(S\partial_{j+1}\mathrm{normal} + \mathrm{normal}\partial_{j+1} S)\).
A column is homogeneous of degree 22, as it must be.  The right-hand side is
\(-S^2\,\mathrm{sparseSource}\).

**Evidence** (the number of columns is the number the certificate can see; the deep probe in §H
covers all of them):

| \(J\) | \(S\) | chart columns annihilated | \(F^2\) multiples annihilated | \(\psi(-S^2\,\mathrm{src})\) | certificate `rhs.value` |
|---|---|---|---|---|---|
| 0 | \(X_4^3\) | 136 | 31 | 3/110591 | 3/110591 |
| 1 | \(X_3X_4X_5\) | 86 | 24 | −3981288/276481 | −3981288/276481 |
| 2 | \(X_2X_3^2\) | 173 | 29 | 166338722303081/1693440 | 166338722303081/1693440 |
| 3 | \(X_2^3\) | 171 | 35 | 456193/124415 | 456193/124415 |
| 4 | \(X_1X_3X_4\) | 144 | 29 | 497657/10 | 497657/10 |
| 5 | \(X_0X_4^2\) | 155 | 36 | −13824/7 | −13824/7 |
| 6 | \(X_0X_3X_5\) | 183 | 42 | −41018203/2130048 | −41018203/2130048 |
| 7 | \(X_0X_1X_3\) | 177 | 33 | −41471/5 | −41471/5 |
| 8 | \(X_0^2X_4\) | 152 | 38 | 2 | 2 |
| 9 | \(X_0^3\) | 143 | 41 | 3/4 | 3/4 |

Every one of these columns is annihilated **exactly** (zero, not a small number), and
\(\psi(-S^2\,\mathrm{sparseSource})\neq 0\) for all ten, so the existential in the card is
empty for each of the ten monomials.  The certificate's own `rhs.m1`, `rhs.m2` are exactly
the exponents \(2S + \mathrm{src}\) (my check B4).

**Result: PASS.**

### C. The Lean transcription (131 checks in C, 89 in C2)

**Method.** I re-implemented the files' own monomial-sum algebra from their Lean definitions
(`mlmulS`, `mladdS`, `mlscaleS`, `mlpderivS`, `contrib`, `contrib0`, `sleB`) — note that
`contrib`/`contrib0` work on *lists* with duplicates, so I reproduced the lists, not just the
polynomials — and then recomputed every activity lemma, every multiplier and every closing
number of the ten files, of the ten namespaces of the combined file, and of the ten modular
branch modules.

**Evidence.**

* *Rows.*  For \(J \neq 3\) the file's rows are the certificate table's rows multiplied by a
  single rational scalar:

  | \(J\) | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 |
  |---|---|---|---|---|---|---|---|---|---|
  | scalar | 53496118960128 | 696572866944 | 5120962560 | 311040 | 4334176304640 | 9769315946397696 | 85995561600 | 933120 | 206389347840 |

  For \(J = 3\) the file uses the **raw template table** (145 rows, the one in
  `lean/Sol_X2Cubed_template.lean`), not `shadow_J3.json` (154 rows).  These are two different
  functionals for the same monomial.  Both are valid: I verified the file's functional on its
  own (it annihilates every column and gives 225921215321919936 ≠ 0), and the shadow
  certificate on its own (456193/124415 ≠ 0).  The card's claim does not depend on which one
  is used; I report it so that nobody reads the file's number as the certificate file's
  number.
* *Activity lemmas.*  **71 184 lemmas** recomputed (23 728 in the ten self-contained files,
  23 728 in the combined file's ten namespaces, 23 728 in the ten modular modules):
  **0 mismatching**, in all three packagings.  Every lemma is a `contrib`/`contrib0`
  evaluation with the exact slot, multiplicity and coefficient.
* *The `ring` step.*  I reproduced the coefficient of every slot variable in
  \(\psi(\mathrm{hExp}\,\partial_{j+1}p - \mathrm{h2Exp}_j\partial_0 p + \mathrm{cExp}_j p)\)
  and in \(\psi(F^2 Q)\): **1 510 chart slots and 337 \(F^2\) slots per packaging**
  (4 530 and 1 011 over the three packagings), **0 non-zero**.  This is the arithmetic that the
  `ring` tactic closes in the files.
* *The multipliers.*  `hExp`, `h2Exp j`, `cExp j`, `f2Exp` of every file were compared,
  as polynomials, with the platform's own `normal F`, `F`, `pderiv j F` and `S`: all equal.
  `expF`, `expS`, `expSrc` likewise.
* *The closing numbers.*  `psi_inhomogeneous` and the `have hz : (0 : ℂ) = N` of the closing
  step equal my own \(\psi(-S^2\,\mathrm{source})\) for the file's functional, in all three
  packagings, for all ten monomials:
  e.g. \(J=0\): the file says 1451188224 and I compute 1451188224;
  \(J=9\): the file says 154792010880 and I compute 154792010880.
* *`rowSum_A` / `rowSum_B`.*  These are the two rows that see the inhomogeneous term; the
  file's labels A/B swap between monomials (for \(J=9\), A carries the value and B is 0),
  which is harmless.  I checked the values themselves against my own row sums: all ten agree.

**Result: PASS.**

### C2. The same, on the other two packagings (89 checks)

**Method.** The combined file's ten namespaces and the ten modular branch modules were
analysed exactly as the self-contained files.

**Evidence.**  For each of the ten branches: the rows are equal to the self-contained file's
rows (list equality, not merely the support); all activity lemmas match; the ring step is
clean; the closing number equals my \(\psi(-S^2\,\mathrm{src})\).  The modular preamble is a
verbatim prefix (12 782 characters) of every self-contained file.

**Result: PASS.**

### D. The statement (33 checks)

**Method.** I extracted the type of the card's theorem from `lean/monomials_statement.lean`
and the types of the two root theorems, and compared them with all whitespace removed; then
I parsed the ten disjuncts of the card's disjunction and compared them with the ten branch
statements.

**Evidence.**

```
[PASS] D1  combined root theorem == the card statement (whitespace removed)  card 1016 chars, combined 1016 chars, equal: True
[PASS] D2  modular root theorem == the card statement (whitespace removed)    card 1016 chars, modular 1016 chars, equal: True
[PASS] D3  the card statement has ten disjuncts
[PASS] D4.k branch Monomial_Jk is the card disjunct k          (all ten, in the card's order)
[PASS] D5.k branch Monomial_Jk keeps the card ten conjuncts      (251 chars of shared tail)
[PASS] D6  the root theorem splits the disjunction into ten cases in order
        rcases: hk0 | hk1 | … | hk9 ; exact: 0->hk0,1->hk1,…,9->hk9
[PASS] D7  the modular file imports the ten branch modules
[PASS] D9.k the self-contained file Sol_mon_Jk carries the single-monomial form (all ten)
```

**The exact text difference** (the brief asks for it) is three things and nothing more:

1. the *name* of the theorem — the card's is
   `HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible`,
   both root theorems are named `solution`; a name is not part of the proposition;
2. **one extra space** before the final `:=` in both files:
   card `gradedLinear S W Q = gradedInhomogeneous S := by`,
   files `gradedLinear S W Q = gradedInhomogeneous S  := by`;
3. in the modular file the `:` sits on a line of its own (see D4).

After the whitespace is removed the two propositions are the same 1016 characters, disjunct by
disjunct, conjunct by conjunct.

**Result: PASS.**

### E. The logs (27 log files: 23 compiler logs + 4 summary logs)

**Method.** Every file in `lean/build/` was read.  For each compiler log I compared the
recorded `=== exit status: N ===` with the compiler's own output in the same file (a
"Killed" line must go with 137), and I searched every log for `error`, `unsolved goals` and
`declaration uses 'sorry'`.  I then compared the four summary logs against the compiler logs
they summarise, and checked the file each log claims to have compiled against that file's
mtime.

**Evidence.**

* All ten `lean_J*.log`: `=== exit status: 0 ===`, no error-like line, and the `file:` line
  points at the current `lean/Sol_mon_J{J}.lean` with a matching mtime.
* `lean_combined.log`: two attempts, both `Killed`, both `=== exit status: 137 ===`; no
  error-like line.
* The eleven `lean_mod_*.log`: `=== exit status: 0 ===`, no error-like line.
* `lean_mod_combined.log`: `=== exit status: 0 ===` **and** the receipt
  `'solution' depends on axioms: [propext, Classical.choice, Quot.sound]` — exactly the three
  standard axioms, nothing else.
* `build_combined.log` (137) agrees with `lean_combined.log` (137); `build_branch.log` (ten
  entries) agrees with the ten per-monomial logs; `build_mod.log` (eleven entries) agrees with
  the eleven modular logs; `build_mod.log` also records the *first* modular combined build
  failing with status 1 — that is the D1 run — and the rerun after the fix with status 0 and
  the receipt.
* `build_all.log` **disagrees** — that is finding D2 above.
* The eleven modular logs are stale — that is finding D3 above.

**Result: PASS** (with D2 and D3 recorded).

### F. The fidelity (5 checks + the byte comparisons)

**Method.** Byte comparisons with sha256 over the whole tree, plus the row counts, the
scaling factors and the closing values against the certificate tables.

**Evidence.**

```
[PASS] F1  lean/gen/ holds byte-identical copies of the eleven files   11/11 identical
[PASS] F2  Sol_mon_J3.lean is byte-identical to Sol_X2Cubed_template.lean
        sha256 f617963fc4a40e797e682795…
[PASS] F3  each modular branch body == the combined file namespace of the same branch
[PASS] F4  the certificate row counts in the docstrings match the rows themselves
        counts: [131, 97, 152, 145, 130, 157, 190, 174, 156, 151]
[PASS] F5  the certificate tables row counts
        shadow_J*: [131, 97, 152, 154, 130, 157, 190, 174, 156, 151]
```

The single difference between the two lists is the \(J=3\) entry (145 vs 154) — the raw
template table versus the shadow certificate, as explained in §C.

I did **not** run `lean/gen_monomials.py` (the brief forbids using the prover's code as my
check), so I did not verify the generator's determinism directly; I verified its **output**
instead: the file it produced for \(J=3\) is byte-identical to the hand-written template, and
the row counts, the scaling factors and the closing values of all ten outputs agree with the
certificate tables.

**Result: PASS.**

### G. The scale trap (40 checks)

**Method.** With \(F_{\mathrm{int}} = 2F\) and \(\mathrm{src}_{\mathrm{int}} = 4\,\mathrm{sparseSource}\)
I rebuilt the chart columns from scratch and compared them with the platform columns; I
computed \(\psi(-S^2\cdot 4\,\mathrm{src})\); and I compared the certificate's recorded
`rhs.value` and the Lean closing numbers with both scales.

**Evidence.**

* The model column is **exactly** the platform column multiplied by 4 (40 sampled columns per
  monomial, 0 mismatching), and \(\psi\) annihilates the model columns too.
* \(\psi(-S^2\cdot 4\,\mathrm{src}) = 4\,\psi(-S^2\,\mathrm{src})\) for all ten.
* **The value recorded in `shadow_J*.json` is the PLATFORM-scale value**, not the model-scale
  one: e.g. \(J=0\): the file says 3/110591, my platform-scale computation gives 3/110591,
  the model-scale value would be 12/110591.
* **The Lean closing numbers are the platform-scale value multiplied by the scalar that
  clears the denominators of the file's rows**: e.g. \(J=0\): 1451188224 =
  53496118960128 × 3/110591; \(J=9\): 154792010880 = 206389347840 × 3/4.  All nine
  \(J\neq3\) branches satisfy this identity exactly; the \(J=3\) branch closes with the raw
  table's own value 225921215321919936.

**Result: PASS.**  The factor 4 is real, but it sits between the two *scales*, not between the
certificate file and the platform: the certificate file and the Lean files are both at the
platform scale.

### H. The adversarial probes (58 checks)

* **H0 — brute force.**  229 columns per monomial rebuilt from scratch as explicit
  polynomials (not by the fast sweep) and evaluated with \(\psi\): 0 not annihilated, 0 of
  the wrong degree.  This cross-checks my fast enumeration against a direct construction.
* **H1 — sensitivity.**  Perturbing **one** certificate weight by +1 breaks the annihilation
  for every monomial (1–2 columns stop being annihilated).  The check is not vacuous.
* **H2 — deep probe.**  With the character restriction dropped, all 15 015 chart columns and
  all 3 003 multiples of \(F^2\) are annihilated for every monomial.  So the certificate is
  *stronger* than the card needs: the character hypotheses on \(W j\) and on \(Q\) are not
  load-bearing for it.  (A strengthening, not a defect.)
* **H3 — no slack rows.**  Every certificate row is seen by at least one column of the chart
  system or of an \(F^2\) multiple: 0 unseen rows in all ten (131, 97, 152, 154, 130, 157,
  190, 174, 156, 151).  Cross-check: the certificate files' own `chart_slots`/`f2_slots`
  data mention exactly the same number of distinct exponents.
* **H4 — syntax.**  37 Lean files scanned: the D1 signature (a doubled colon in a theorem
  header) occurs **nowhere**; brackets are balanced and strings terminated in every file.  The
  only surviving lone-colon line is the harmless one of D4.
* **H5/H6 — the monomials.**  The ten certificates are exactly the card's ten monomials
  (\(X_4^3, X_3X_4X_5, X_2X_3^2, X_2^3, X_1X_3X_4, X_0X_4^2, X_0X_3X_5, X_0X_1X_3,
  X_0^2X_4, X_0^3\)), and each has character 0.
* **H7 — no holes.**  35 generated files scanned: **no `sorry`, no `admit`, no `axiom`
  declaration**.  (The card's own `lean/monomials_statement.lean` still ends in `sorry` —
  that is the *unproved* statement, which is what the generated files replace.)

**Result: PASS.**

---

## The prover's claims, one by one

| # | claim | my verdict |
|---|---|---|
| 1 | the ten self-contained per-monomial files compile with exit status 0 | **verified** from the logs (10 × `=== exit status: 0 ===`, no errors, sources current) |
| 2 | the ten modular branch modules and the preamble compile with exit status 0 | **verified, with D3**: the logs say 0, but they predate the current bytes; the content is provably identical and the same content compiled at 22:54–23:32 |
| 3 | `lean/mod/Sol_monomials.lean` compiles with exit status 0 and the axiom receipt is `[propext, Classical.choice, Quot.sound]` | **verified** (log of 22:49:59; the compiled file is byte-identical to the card's) |
| 4 | no `sorry`, no `admit`, no `axiom` declaration in the generated files | **verified** (35 files, 0 hits) |
| 5 | the single self-contained combined file could not be compiled here (killed by the 5 GB limit) | **verified** (two attempts, both `Killed`, both 137; `free -m` shows `MemTotal 5120`) — with **D2**, an obsolete summary log in the same directory claims the opposite |
| 6 | the generator is faithful: regenerating \(X_2^3\) from the template's own raw table reproduces the template byte for byte | **verified at the level of the artefact** (`Sol_mon_J3.lean` ≡ `Sol_X2Cubed_template.lean`, sha256 identical); I did **not** re-run the generator, as instructed |

## What I did NOT check (explicitly)

1. **No Lean compilation, no elaboration, no kernel re-check, no `#print axioms` audit.**  I
   was instructed not to touch the Lean toolchain.  So I have not proved that the `rfl`
   closures close in the kernel, that the `simp`/`ring`/`Finset.sum_congr` steps succeed, that
   the `asN`/`cast5` bridges resolve, or that the final theorem uses no axiom beyond the three
   standard ones — I only read the compiler's own record of that.
2. **The GitHub issue text** was not reachable from this sandbox; the comparison was against
   the card's local statement file `lean/monomials_statement.lean`.
3. **I did not re-derive the certificates** from scratch (they are the artefacts under test);
   I verified them with my own model.  I did not run or import `lean/gen_monomials.py`.
4. **The auxiliary `certificates/cq2_exact_J*.json`** (the elimination witnesses the tables
   were built from) were not examined; they are not read by the Lean pipeline.  I read their
   headers only.
5. **The first modular combined build** (the failing one with status 1) left no compiler log:
   `lean_mod_combined.log` was overwritten by the successful rerun.  I therefore cannot see
   the compiler's own diagnosis of the D1 failure — only `build_mod.log`'s record of it.
6. The **21:32 build** behind `build_all.log` (finding D2): the file it compiled is
   unrecoverable, so I cannot say whether its status 0 was true or an artefact of the old
   harness.

## Timings

One full run of `python3 independent_check3.py` on this machine: about 100 s (single core,
exact rational arithmetic).

## Reproduction

```
cd cards/3f8b747a/independent3
python3 independent_check3.py            # -> independent_check3.log, prints VERDICT: PASS
```

The checker exits 0 and its last line is `VERDICT: PASS`.  It prints its 13 findings (D2, D3,
D4) in the summary block; they do not affect the exit status because they do not affect the
proof.
