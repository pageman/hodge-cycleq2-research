# Card 3f8b747a — monomial certificates, packaged and independently verified

Card: HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible
Card id: 3f8b747a-4e5a-5ca9-a797-216be9834012
Service: https://prove2.me/theorems/3f8b747a-4e5a-5ca9-a797-216be9834012
Issue: https://github.com/pageman/hodge-cycleq2-research/issues/3

## The statement

For each of the ten degree-three monomials of character zero,
X0^3, X0^2 X4, X0 X1 X3, X0 X3 X5, X0 X4^2, X1 X3 X4, X2^3, X2 X3^2, X3 X4 X5, X4^3,
there are no numerators W0..W4 of degree 10 in the characters numeratorCharacter j
and no quotient Q of degree 10 in character 1 with

    chartDivergence(S, W) - F^2 Q = -S^2 * sparseSource.

## What this package establishes

**The card's own theorem is proved in Lean 4, and the proof is machine-checked.**

The file `lean/mod/Sol_monomials.lean` carries the card's statement verbatim —
the same text as `lean/monomials_statement.lean`, with the `sorry` replaced by
the proof — and proves it by case analysis on the ten disjuncts: the branch
`Monomial_Jk` shows that for the k-th monomial no numerators `W 0 … W 4` of
degree 10 in the characters `numeratorCharacter j` and no quotient `Q` of
degree 10 in character 1 satisfy the chart equation.

* the ten branch modules and the file with the card's statement compile with
  **exit status 0** (Lean 4.33.1, Mathlib at
  0df444a360eaa60ab8c11dca51a86af692955474); one log per file in `build/`;
* there is **no `sorry`, no `admit` and no `axiom` declaration** anywhere in
  the ten branches or in the file with the card's statement;
* the **axiom receipt** — `#print axioms solution`, appended to the file that was
  compiled — reads:

      'solution' depends on axioms: [propext, Classical.choice, Quot.sound]

**The packaging constraint, and what it costs.** The card's `NEXT_STEP.md` asks
for one file. The single self-contained file `lean/Sol_monomials.lean` — the ten
branches inlined, 32 512 lines — is generated, and it is the file the platform
would take, but it does not fit in the memory of this verification machine: the
ten branches keep their proof terms in one elaboration environment, and the
compiler was killed by the 5 GB limit of the container, after eight minutes at
5.0 GB resident (`build/lean_combined.log`). The same proof was therefore
checked in the modular packaging — the same declarations, the same statements,
the same namespaces, split over a preamble module, ten branch modules, and the
file with the card's statement — and the kernel checks the same proof.
Re-compiling the single file needs more than 5 GB, and filing on the service
stays with the human.  The resident-size trace of the run is in
`build/lean_combined_rss.log`: the compiler sat at the container's ceiling
(4 892-5 013 MB, against a 5 234 491 392 byte limit) and had not finished the
32 514-line file after sixteen minutes.

**The independent verdict, and the three findings it recorded.** The verdict is
PASS — 415 checks, 415 passed, 0 failed (`independent3/VERDICT3.md`, with the
verifier's own checker and log).  It recorded three findings; none of them
affects the proof, and all three are now closed:

  D2  the summary log `build/build_all.log` contradicted the compiler's own
      record, because it was written by the harness before the exit-status bug
      was fixed.  The file now says exactly that, and points at the logs that
      are the record.
  D3  the eleven modular compiler logs carried timestamps from before the last
      regeneration of the sources.  The modular set was compiled again after
      that regeneration, so every log now stands next to the source it compiled.
  D4  the root theorem of the modular file had its colon on a line of its own.
      That is harmless — Lean is insensitive to that whitespace, and the file
      compiled — but it is the same cosmetic shape as the defect D1 of the
      previous round, so the generator now writes `theorem solution :` on one
      line, as the combined file already did.

## The three layers of evidence

1. **The mathematics, re-verified exactly.** The certificate for each monomial is a
   rational functional psi on polynomials of degree 22 that annihilates every column
   of the chart system and every multiple of F^2, but does not annihilate
   -S^2 * sparseSource. Such a functional proves that the chart equation has no
   solution for that denominator.
2. **The Lean packaging.** Ten Lean 4 branches, one per monomial, and the file that
   proves the card's own statement by case analysis on the ten disjuncts.
3. **The independent verification** of both, by a separate agent in a separate
   context.

## Files

  certificates/shadow_J0.json ... shadow_J9.json
      the certificate table (the pullback functional on raw degree-22 monomials),
      the chart slots, the F^2 slots and the right-hand side, one file per monomial.
  certificates/cq2_exact_J0.json ... cq2_exact_J9.json
      the elimination witnesses the tables were built from.
  verify/verify_certificates.py, verify/verify_certificates.log
      the exact re-verification of the ten certificates.
  independent/VERDICT.md, independent/independent_check.py, independent/independent_check.log
      the independent verification of 21 December 2026.
  independent2/VERDICT2.md, independent2/independent_check2.py, independent2/independent_check2.log
      the independent verification of 22 December 2026 of the Lean packaging: FAIL on
      one discrepancy (D1, a stray colon in the root theorem of the combined file).
  independent3/VERDICT3.md, independent3/independent_check3.py, independent3/independent_check3.log
      the independent verification of the final tree, after the fix of D1 and of the
      product-monomial defect the first Lean build exposed.
  lean/Sol_X2Cubed_template.lean
      the worked Lean example: the same argument for the single monomial X2^3,
      in the platform's own definitions. It is the template for the nine remaining
      monomials, and it is the fidelity test of the generator below.
  lean/monomials_statement.lean
      the card's own Lean statement; the finished file replaces its `sorry`.
  lean/gen_monomials.py
      the generator: it reconstructs the lost pipeline (_gen_s6.py, _gen_pkg4.py,
      _gen_body4.py) and emits the ten branch files, the combined file, and the
      modular set.  Its fidelity test is `python3 gen_monomials.py --validate`:
      regenerating the X_2^3 monomial from the template's own raw table must
      reproduce the template byte for byte.
  lean/Sol_mon_J0.lean ... Sol_mon_J9.lean, lean/Sol_monomials.lean
      one Lean file per monomial (self-contained), and the combined file: the ten
      branches in the namespaces Monomial_J0..J9, and the card's own statement at
      the root of the file.  (Byte-identical copies live in `lean/gen/`.)
  lean/mod/CycleQ2Preamble.lean, lean/mod/Sol_mon_J0.lean ... Sol_mon_J9.lean,
  lean/mod/Sol_monomials.lean
      the same proof, split into modules: the shared preamble once, one module per
      branch, and the file that carries the card's statement.  This is the
      packaging that is compiled here.
  lean/gen/selfcheck_structure.py
      a structural self-check of the generated files (namespaces, no sorry, the
      statement of the root theorem against the card's statement).
  build/
      the build logs: one per Lean file, and the axiom receipt.

## Environment

Lean 4.33.1 (the prove2.me default for this environment) with Mathlib at
0df444a360eaa60ab8c11dca51a86af692955474; the arithmetic in this package is exact
rational arithmetic (fractions.Fraction), no floating point anywhere in the checks.

Note on the card text: the issue states Lean 4.34.1 with Mathlib at
0df444a360eaa60ab8c11dca51a86af692955474. The pinned environment here, and the
platform default recorded in the project lakefile, is Lean 4.33.1 with that same
Mathlib commit. The 4.34.1 in the card text appears to be a transcription slip and is
flagged for correction.
