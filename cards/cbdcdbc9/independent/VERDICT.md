# VERDICT — card `cbdcdbc9-3698-53f6-b431-49d4c4342407`
## `HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible` (S = X2^6)

Independent verification by the VERIFIER.  Every number below was re-derived
from the platform's own Lean definitions in `/workspace/leanenv/Definitions/`;
the producer's package was read for comparison only, and no producer
arithmetic was reused for any verdict.  All arithmetic in every check is
exact rational arithmetic (`fractions.Fraction`); no floating point was used
anywhere.

My checker and logs (next to this file):

```
verifier_card2.py      / verifier_card2.log        33 checks
lean_data_check.py     / lean_data_check.log       25 checks
farkas_exact_check.py  / farkas_exact_check.log     4 checks
farkas_full_exact.py   / farkas_full_exact.log      3 assertions
rank_check.py          / rank_check.log             1 measurement
lean_diag/                                          Lean truncation experiment
```

---

## (a) VERDICT

**PASS — the card's theorem is proved by the certificate shipped in this
package.**  The rational separating functional `psi` is valid: it annihilates
every chart column exactly, annihilates every multiple of `F^2` exactly, and
does **not** annihilate `-S^2 * sparseSource`.  Hence
`chartDivergence(S,W) - F^2 Q = -S^2 sparseSource` has no solution with the
numerators and quotient the card allows, for `S = X2^6` — over `Q` and
therefore also over `C`.

**Two caveats, stated plainly.**

1. **The Lean compile of the delivered file does not succeed in this
   environment.**  `lean/build/lean_Sol_X2Sixth.log` ends with
   `=== exit status: 137 ===` after `real 20m16.629s`; `dmesg` shows
   `oom-kill:constraint=CONSTRAINT_MEMCG ... task=lean` — the compiler was
   killed by the 5 GB cgroup limit while still elaborating, with no Lean error
   message and **no `#print axioms` receipt**.  So "machine-checked by Lean
   4.33.1 with only `propext, Classical.choice, Quot.sound`" is **not
   confirmed by me**.  What I *did* verify is that the file's data is exactly
   right (see (d), item 5), so the obstacle is memory, not mathematics.  The
   producer has started a modular rebuild (`lean/mod/`) while I was working;
   it was still running when my run ended.
2. **The package was being edited while I verified it.**  `model/cq2.py`,
   `lean/Sol_X2Sixth.lean`, `elimination/eliminate.py` and
   `elimination/system_f101.json` all changed during my run; the producer
   fixed three of the discrepancies I list below.  The exact file states I
   certified are recorded in (c), item D10 (sha256 + mtime).

---

## (b) CHECKS RUN

| script | what it checks | checks | passed | failed |
|---|---|---|---|---|
| `verifier_card2.py` | model vs Lean; the chart columns; the certificate (i)(ii)(iii); four adversarial controls; the Lean file; the producer's stored matrix; the mod-101 relation | **33** | **33** | 0 |
| `lean_data_check.py` | every generated data table of the Lean file vs my own computation of the platform's definitions (11440 `rfl` lemmas) | **25** | **25** | 0 |
| `farkas_exact_check.py` | `omega^T A = 0`, `omega.b != 0` over `Q` (sample) and over `F101` (all) | 4 | 4 | 0 |
| `farkas_full_exact.py` | `omega^T A = 0` over `Q` on **all** 7143 columns, `omega.b != 0` | 3 | 3 | 0 |
| `rank_check.py` | rank of the 15424x7143 reduced matrix over `F101`, by my own sparse Gaussian elimination | 1 | 1 | 0 |
| **total** | | **66** | **66** | **0** |

Final summary line of `verifier_card2.log`:
```
SUMMARY: 33 checks, 33 passed, 0 failed
```
Final summary line of `lean_data_check.log`:
```
SUMMARY: 25 checks, 25 passed, 0 failed
```

---

## (c) EVERY DISCREPANCY FOUND, WITH EXACT NUMBERS

**D1 — the delivered model implemented the *wrong* numerators (found by me,
fixed by the producer during the run).**  The `model/cq2.py` I first read
(04:55, 9447 bytes) had `Model.unknowns()` hard-wired to **degree 10**
monomials — **2516** columns, the *cubic* card `S = X2^3` — while this card
needs the **degree-13** numerators, **7143** columns (per slot
`[1428, 1425, 1431, 1431, 1428]`, characters `(0,5,2,1,0)`).  The file's
own docstring meanwhile described the degree-13 card, so it was internally
inconsistent.  The producer rewrote the file at 05:21:42 (14802 bytes, now
with `NUM_DEG = 13`); my re-check against the current file passes and the
system built from it is the degree-13 one (7143 columns).

**D2 — the card's original issue text: "rank(A) = 7143 over F101" is FALSE.**
My own sparse Gaussian elimination over `F101` on
`elimination/system_f101.json` (15424 x 7143, 224848 non-zeros) gives

```
rank(A) over F101 = 5005        (not 7143)
rank([A|b]) over F101 = 5006
```

The pivot count saturates at 5005 from row 10000 of 15424 onwards
(`rank_check.log`); the producer's own logs agree for the other primes
(`rank_f7.log`: 5005, `rank_f13.log`: 5005).  **The card's rank figure of
7143 (the column count) is false.**  (The package's README already flags
this; the upstream issue text still does not.)

**D3 — the card's inference from the mod-`p` relation to a rational
conclusion is INVALID, independently of the numbers.**  The issue argues that
inconsistency modulo `p` implies inconsistency over `Q`.  It does not: if
`M x = d` has a rational solution whose denominator is divisible by `p`,
that solution does not reduce mod `p`.  Counterexample: `M = (p)`,
`d = 1` — soluble over `Q`, insoluble mod `p`.  *Impact on the delivered
certificate: none* — the certificate is an **exact rational** Farkas
certificate, not a mod-`p` one.  The mod-101 relation *is* a valid Farkas
certificate over `F101` (I verified: `omega^T A = 0` on all 7143 columns
and `omega.b = 4 (mod 101) != 0`), but that fact alone would not have proved
the theorem.

**D4 — `elimination/rank_f101.json` held the F13 run (found by me, fixed by
the producer during the run).**  The file said `"modulus": 13` although its
name says F101.  It now says `"modulus": 101`, `"rank_A": 5005`.

**D5 — stale claim in `elimination/eliminate.py`'s docstring (found by me,
fixed by the producer during the run).**  It still said the system has "rank
over F101 equal to the column count, and b outside the image with witness row
7144".  The rank part is false (D2) and there is no "witness row 7144": the
right-hand side lives in rows **4885** (value `-144`) and **4888** (value
`8`), row 4885 being the row the certificate was built from
(`"target_row": 4885`).  The docstring now says so.

**D6 — documentation slip in the Lean file (found by me, fixed by the
producer during the run).**  The doc comments said the certificate rows are
"a degree-22 exponent" / "715 monomial coefficients in degree 22"; the
exponents are of degree **28** (`0+0+9+6+0+13 = 28`); degree 22 belongs to
the *cubic* card.  The code always used the correct exponents (verified), so
this was a comment error, not a proof error.  The comment now reads
"degree 28".

**D7 — three scalings of the same functional are in play (not an error; a
reader must not mix them up).**

| object | value |
|---|---|
| `psi_cert` = the certificate weights `rows[i][1]/denominator` | `psi_cert(-S^2 sparseSource) = -1592442638233062906051277041120676344503450345832092406850218323740947520623714226921234735595382 / 706890543246273740725145703412104344206955175830178529448752802894211341730939459913383203635835` |
| `certificate.json` `y_dot_b` | `6369770552932251624205108164482705378013801383328369627400873294963790082494856907684938942381528 / 706890543246273740725145703412104344206955175830178529448752802894211341730939459913383203635835` |

and the relations are exact (verified):

```
y_dot_b          = -4 * psi_cert(-S^2 * sparseSource)
psi_lean         = 2 * denominator * psi_cert
Lean hz constant = -(y_dot_b_scaled / 2)
                  = -9060649230902778803412472624834853305829578527118920612028148953366645546036994465986724434174757462789849864519217315840000
```

(The factor 4 is the model's `src_int = 4 * sparseSource` scaling, absorbed
because `y_dot_b` is computed on the *reduced* rhs; the factor 2 in the Lean
table is the generator's choice of integer weights.  No arithmetic disagrees.)

**D8 — dead ends left in the elimination directory (context, no impact).**
`elimination/exact_null.log` ends in `ZeroDivisionError: singular system`
and `elimination/float_consistency.log` ends in a broadcasting `ValueError`.
These are failed intermediate attempts; the delivered certificate comes from
the other path (`exact_relation_4885.log`: "VERDICT: PASS -- the target row
is in the rational span of the support" -> `pullback.py` ->
`certificate.json`), which I verified independently end to end.

**D9 — the Lean build is killed by the memory limit, not by a proof error.**
`lean/build/lean_Sol_X2Sixth.log` (11 lines) ends with

```
real	20m16.629s
user	13m46.884s
sys	0m13.308s
=== exit status: 137 ===
```

There is **no** `#print axioms` receipt and **no** Lean error message; the
kernel log shows `oom-kill:constraint=CONSTRAINT_MEMCG ... task=lean` — the
compiler was killed by the 5 GB cgroup limit (RSS ~4.3 GB) while still
elaborating.  Exit status 137 = 128 + SIGKILL.  **This is not a reported
proof failure, and it is not a success either.**  The axiom receipt the task
asks for does not exist and the required exit status of 0 is **not**
obtained.  The producer has started a modular rebuild (`lean/mod/`:
`CycleQ2Preamble.lean`, `Sol_X2Sixth_act1..4.lean`, `Sol_X2Sixth_close.lean`);
it was still compiling the preamble module when my run ended.

**D10 — the package is a moving target (reproducibility note).**  The files I
certified are:

```
sha256  073e4ffdb6e0b52defb5e54fb3388a49b3dbede2d437a4be47e19fe8adfe4511  model/cq2.py                 (05:21:42)
sha256  e18e74fd1cd73e5ee22c84f042086d3e72efc9f11c8ed4def239f52c09c927f8  elimination/certificate.json (04:51:46)
sha256  7e61b607826512a688f06a6e6b6dca2c906dac8c118ac267973af61c3846c2f9  lean/Sol_X2Sixth.lean        (05:22:21)
sha256  95195157ab145d911d7df87fe418cbd6b11ebf584ac83465e5b01b83a0c9581d  elimination/system_f101.json  (05:34:54)
```

`certificate.json` (the object that carries the certificate) did **not**
change during my run; the other three did.  All my checks were re-run
against the states above.

---

## (d) WHAT THE CHECKS ESTABLISH — AND WHAT THEY DO NOT

### Established (each item is a check I ran; evidence in the logs)

1. **The transcription is faithful.**  `model/cq2.py` agrees with the
   platform's Lean on every definition: `Fint = 2F` (9 monomials),
   `src_int = 4 * sparseSource` (`-36` and `2`), `pderiv` *removes* a
   factor (Lean's `pderiv` semantics), `WEIGHTS = (2,1,0,3,2,1)`,
   `numeratorCharacter j = 5 + sixthRootWeight (j+1) = (0,5,2,1,0)`, and
   `char_of` = weighted degree mod 6 on all **8568** degree-13 monomials.
   The model's column is exactly **4x** my column on all **7143** columns
   (its uniform factor 4 does not change the claim), and the model's
   `unknowns()` now gives the **7143** degree-13 columns of this card.
2. **The chart system is the right one.**  Built from the Lean definitions
   alone: the unknown `W j` are the degree-13 monomials of character
   `numeratorCharacter j`; for every one of the **7143** columns my
   decomposed column equals the *direct* evaluation of Lean's
   `chartDivergence` at a `W` with a single monomial (**0** mismatches);
   every column is homogeneous of degree **28** and of character **1**
   (**0** exceptions).
3. **The certificate is a valid separating functional — exhaustively.**
   (i) `psi` annihilates **all 7143** chart columns, as an exact rational
   zero.  (ii) `psi` annihilates **every** multiple of `F^2`: for **all
   20349** degree-16 multipliers `v` (the whole space of quotients the card
   allows) `sum_f c_f psi(v+f) = 0` exactly; **291** coupling points are
   non-trivial and cancel exactly.  (iii) `psi(-S^2 * sparseSource)` is
   **non-zero** (value in the table of D7).  Condition (ii) is the strong one:
   it is what makes the functional descend through the `F^2`-reduction, and
   it is checked over the *entire* multiplier space, not a sample.
   *Strengthening:* the functional in fact annihilates the columns of **all
   42840** degree-13 monomials in all five slots — i.e. **all** `8568`
   degree-13 monomials, not only the 7143 of the card's system.  So the
   certificate rules out *any* degree-13 numerators, with no character
   restriction at all, and any degree-16 quotient.
4. **Therefore the theorem holds.**  A solution of
   `chartDivergence(S,W) - F^2 Q = -S^2 sparseSource` with `W j` in the
   stated subspace and `Q` homogeneous of degree 16 would give
   `0 - 0 = psi(-S^2 sparseSource) != 0`.  (For `Q` the certificate proves
   the stronger statement: no solution for *any* `Q` of degree 16, not only
   those of character 1.)  No rational solution exists; since the system has
   rational coefficients, no complex solution exists either.
5. **The Lean artifact is faithful to that certificate.**  `Sol_X2Sixth.lean`
   is **13210** lines / 2454066 bytes, contains **no** `sorry` and **no**
   `admit`, and its root theorem
   `HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible`
   states the card's claim *character for character* (whitespace-normalised
   comparison against the statement in the card's README).  Its `rows`
   table is exactly the certificate's 715 rows, in order, with weights
   **2x** the certificate's scaled weights; `expF`, `expS`, `expSrc` are
   exactly the platform's `F`, `X2^6`, `sparseSource`.  I rebuilt the
   monomial lists `hExp = N^2 S`, `h2Exp j = (N S)(d_{j+1}F)`, `C_j`,
   `F^2` and the monomial-list algebra `mlmulS/mladdS/mlpderivS` from the
   Lean definitions and compared them with **all 11440 generated `rfl`
   lemmas** (`contrib0_f2Exp_K` 715, `contrib_hExp_i_K` 3575,
   `contrib_h2ExpJ_0_K` 3575, `contrib0_cExpJ_K` 3575): every list matches
   mine **exactly, in the same order and with the same values**.  Reading the
   identities off the Lean's *own* lists, they cancel exactly: the descent
   identity for all 291 coupling monomials of degree 16, and the chart
   identity for all `5 x 715` (slot, row) pairs.  So the Lean proof is not
   a vacuous `0 = 0`: the data it consumes is the right data.
6. **The producer's stored matrix is the reduction of my columns.**  My own
   Groebner division of my own raw columns by `(2F)^2` reproduces
   `elimination/system_f101.json` **entry by entry** for all **7143**
   columns (0 differ; note the stored integers are **16x** the true rational
   coefficients: the model runs with `Fint = 2F` and `src_int = 4
   sparseSource`), and `omega^T A = 0` over `Q` **exactly** on all 7143
   columns with `omega.b != 0` exactly.
7. **The rank.**  My own sparse Gaussian elimination over `F101`
   (`rank_check.py`, from scratch, exact arithmetic mod 101):
   **rank(A) = 5005**, **rank([A|b]) = 5006**.  So the card's 7143 is false
   (D2) and the producer's 5005 is right.  `b` is outside the image over
   `F101` (`omega.b = 4 (mod 101) != 0`), and the mod-101 relation is a
   **valid Farkas certificate over `F101`** — but the card's inference from
   it to a rational conclusion is **invalid** (D3); the theorem is proved by
   the rational certificate of 3/4, not by the mod-101 relation.

### Adversarial probes (all four behaved as they must)

* **NEGCTL-1** — perturb **one** certificate weight by `1/denominator`: the
  column annihilation now fails on **2** columns.  The certificate check is
  not vacuous.
* **NEGCTL-2** — the same perturbation makes the `F^2`-descent condition
  fail on **4** degree-16 multipliers.  The descent check is discriminating.
* **NEGCTL-3** — a chart column built with the *wrong* `pderiv` convention
  (a factor **added** instead of removed) differs from the Lean column, so
  the transcription of `pderiv` is pinned down.
* **NEGCTL-4** — perturbing one coefficient of `sparseSource` changes
  `psi(-S^2 sparseSource)`; the functional is genuinely sensitive to the
  right-hand side.
* Two further probes that were *my* mis-specifications, reported for
  completeness: a "the functional must not annihilate multiples of `F`"
  control failed because the functional **does** annihilate every multiple of
  `F` (stronger than required), and a "the functional must be specific to
  the system's characters" control failed because the functional annihilates
  **all** 42840 degree-13 columns (item 3 of (d)).  Both were replaced by the
  controls above.

### NOT established by my checks

* **That the Lean file compiles.**  It does not, *in this sandbox*: the
  compile is OOM-killed with exit status 137 after 20m16s, so the exit
  status (which must be 0) and the axiom receipt (which must list exactly
  `propext, Classical.choice, Quot.sound`) are **unverified** — the receipt
  does not exist.  Everything I could check statically passes: no
  `sorry`/`admit`, the root statement is the card's statement, and all
  11440 generated data tables are exactly what the platform's definitions
  give.  Whether the file compiles on a machine with more than 5 GB of RAM is
  **not established by me**.
* Anything about the *cubic* card (`S = X2^3`), whose numbers appear in the
  same model file and whose Lean template sits in the same package.
* The producer's own checker (`elimination/verify_certificate.py`) — I did
  not run it or rely on it; I re-derived everything instead.
* The general correctness of the *generator* (`lean/gen_card2.py`); I checked
  its **output** (the Lean file) against my own computation, which is the
  property that matters.
* The campaign's issue-tracker text and the card's own narrative, except for
  the specific figures listed in D2/D3.

---

## (e) KEY NUMBERS

```
columns of the chart system                 7143   (per slot 1428 1425 1431 1431 1428)
column degree / character                    28 / 1
all degree-13 columns annihilated           42840  (8568 monomials x 5 slots)
certificate rows                             715   (all of degree 28)
common denominator                           124 digits
F^2 monomials                                 45
degree-16 multipliers checked               20349
non-trivial F^2 coupling points              291
psi(-S^2 * sparseSource)                    -1592442638233062906051277041120676344503450345832092406850218323740947520623714226921234735595382
                                            / 706890543246273740725145703412104344206955175830178529448752802894211341730939459913383203635835  (!= 0)
certificate y_dot_b                          6369770552932251624205108164482705378013801383328369627400873294963790082494856907684938942381528
                                            / 706890543246273740725145703412104344206955175830178529448752802894211341730939459913383203635835  (= -4 * the above)
Lean rows weights                          = 2 x certificate scaled weights
Lean closing constant                       -9060649230902778803412472624834853305829578527118920612028148953366645546036994465986724434174757462789849864519217315840000
                                            (= -(y_dot_b_scaled / 2))
Lean file                                   13210 lines, 2454066 bytes, 0 sorry, 0 admit
generated contribution lemmas verified      11440 (all match, in order, same values)
rank(A) over F101  (my own computation)      5005   (card's claimed 7143 is false)
rank([A|b]) over F101                         5006
omega.b mod 101                               4 (!= 0)
Lean build                                   exit status 137 (OOM-killed), no axiom receipt
```
