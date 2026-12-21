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

The exact certificate for each monomial is a rational functional psi on polynomials of
degree 22 that annihilates every column of the chart system and every multiple of F^2,
but does not annihilate -S^2 * sparseSource. Such a functional proves that the chart
equation has no solution for that denominator.

On 21 December 2026 the ten certificates were re-verified from scratch, in exact
rational arithmetic, by a checker that does not use the elimination, the witness search
or the slot arithmetic of the generator:

  * psi annihilates all 2516 columns of the system, for each of the ten monomials
    (every column checked exactly, not sampled);
  * psi(-S^2 * sparseSource) is exactly non-zero for each of the ten monomials;
  * the recomputed right-hand side value equals the value recorded in the certificate
    file times the scale factor 4 of the model (Fint = 2F, src_int = 4 * sparseSource),
    in all ten cases;
  * the model's column for (j, m) equals the direct evaluation of the Lean formula for
    chartDivergence on 80 columns per monomial, and every column is homogeneous of
    degree 22.

Result: 10 of 10 monomials certified infeasible over Q.
Log: verify/verify_certificates.log. Checker: verify/verify_certificates.py.
A second, independent check was run the same day by a separate agent that did not
write these artefacts and did not read the checker above. It transcribed the
platform model directly from the Lean sources (the definitions of F, the sixth-root
weights, the characters, chartDivergence, gradedLinear and sparseSource), checked
the reducer by F^2, and then verified, for each of the ten monomials and
exhaustively, that the certificate annihilates all 2516 chart columns and all 3003
multiples F^2 * X^q while not annihilating the right-hand side. It also perturbed
single certificate weights and confirmed that the annihilation breaks, and checked
that the certificate annihilates the columns of degree-10 numerators of any
character. Its verdict: every check on the ten certificates passed.
Files: independent/.

One discrepancy was found and is recorded in that log: the auxiliary 126-row file
cq2_x2cube_psi_table.json is not a valid certificate. It is not the file the Lean
pipeline reads (the pipeline reads the 145-row cq2_x2cube_psi_raw.json), so the ten
certificates are unaffected, but the next iteration must not read it.


## Files

  certificates/shadow_J0.json ... shadow_J9.json
      the certificate table (the pullback functional on raw degree-22 monomials),
      the chart slots, the F^2 slots and the right-hand side, one file per monomial.
  certificates/cq2_exact_J0.json ... cq2_exact_J9.json
      the elimination witnesses the tables were built from: rank over Q of A and of
      [A | b], the free row, the support and the rational weights.
  verify/verify_certificates.py, verify/verify_certificates.log
      the independent exact re-verification described above.
  lean/Sol_X2Cubed_template.lean
      the worked Lean example: the same argument for the single monomial X2^3,
      proved in the platform's own definitions (AmbientPoly, chartDivergence,
      gradedLinear, gradedInhomogeneous). It is the template for the nine remaining
      monomials. It was compiled clean with exit 0 on 17 December 2026, and was
      re-checked on 21 December 2026: exit 0, 0 errors, 7m02s (lean/lean_sol_check.log).

## What this package does NOT establish

The Lean-level proof of the card's own statement. The card's statement is the
disjunction over the ten monomials, in the platform's AmbientPoly terms; the package
above establishes the mathematical content of each disjunct by exact computation, and
the Lean template shows how one disjunct is formalised. The statement file itself,
monomials_statement.lean, still ends with sorry, and no Lean proof of the card's
theorem exists yet. The remaining work is to generalise the generator pipeline (the
Lean data emitter, the generated rfl lemmas and the closing argument, currently
written for X2^3 only) to the other nine monomials, and to combine the ten proofs by
disjunction elimination.

Filing on the service (acceptance-test step 3) cannot run yet: the prove2.me API key
currently returns 401 for both stored credentials. That step needs a reissued key.

## Environment

Lean 4.33.1 (the prove2.me default for this environment) with Mathlib at
0df444a360eaa60ab8c11dca51a86af692955474; the arithmetic in this package is exact
rational arithmetic (fractions.Fraction), no floating point anywhere in the checks.

Note on the card text: the issue states Lean 4.34.1 with Mathlib at
0df444a360eaa60ab8c11dca51a86af692955474. The pinned environment here, and the
platform default recorded in the project lakefile, is Lean 4.33.1 with that same
Mathlib commit. The 4.34.1 in the card text appears to be a transcription slip and is
flagged for correction.

## Provenance

Certificate tables: produced by the campaign of 16-17 December 2026 from the
elimination witnesses in cq2_exact_J*.json. Re-verification: 21 December 2026.
All files are committed to this repository; the checker can be re-run by a reader with

    python3 verify/verify_certificates.py

from this directory, with model/cq2.py (the platform model, transcribed from the Lean
definitions) on the import path. Both files are pure standard library: no numpy, no
scipy, no floating point.
