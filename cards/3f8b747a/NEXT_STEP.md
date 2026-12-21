# Next step for card 3f8b747a — the Lean packaging

## Goal

One Lean 4 file, under Lean 4.33.1 with Mathlib at
0df444a360eaa60ab8c11dca51a86af692955474, that proves the card's own statement:

    theorem HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible :
      ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
        (S = X0^3 ∨ S = X0^2 X4 ∨ S = X0 X1 X3 ∨ S = X0 X3 X5 ∨ S = X0 X4^2
         ∨ S = X1 X3 X4 ∨ S = X2^3 ∨ S = X2 X3^2 ∨ S = X3 X4 X5 ∨ S = X4^3) ∧
        S ≠ 0 ∧ S.IsHomogeneous 3 ∧ S.totalDegree = 3 ∧ IsRelPrime F S ∧
        (∀ j, (W j).IsHomogeneous (3 + 7)) ∧ Q.IsHomogeneous (2 * 3 + 4) ∧
        IsCharacter 0 (S : AmbientPoly 5) ∧ IsCharacter 1 (Q : AmbientPoly 5) ∧
        (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) ∧
        gradedLinear S W Q = gradedInhomogeneous S

## What exists already

- lean/Sol_X2Cubed_template.lean — the same argument for the single monomial X2^3,
  in the platform's own definitions. It was compiled clean (exit 0) on 17 December 2026.
- Three generators, all written for X2^3 only, in /workspace/hodge_lean:
    _gen_leanpkg.py  the Lean data block (certRowsP, hExp, h2Exp0..4, cExp0..4,
                     f2Exp, inhExp and the slot tables)
    _gen_pkg4.py     the generated rfl activity lemmas (_pkg_contrib.lean,
                     _pkg_contrib_names.txt)
    _gen_body4.py    the closing argument: the five per-j chart lemmas and the final
                     theorem that turns psi(chart) = 0 and psi(inhomogeneous) ≠ 0 into
                     "no solution"
    _gen_x2cube.py   the certificate table for X2^3 (145 rows)
- Certificate tables for all ten monomials, already computed in the campaign of
  16-17 December 2026 and committed here as certificates/shadow_J{0..9}.json: the
  pullback functional on the raw degree-22 monomials, together with the chart slots,
  the F^2 slots and the right-hand side value. Row counts run from 97 (J=1) to 190 (J=6).

## The work, in order

1. Parameterise the three generators by J and read the certificate from
   certificates/shadow_J{J}.json for the nine monomials that have no raw table;
   for J = 3 the raw table already in the pipeline stays as it is. The Lean data
   block becomes a direct transcription of that JSON: the certificate rows are the
   weights, the chart slots are the slot sums, the F^2 slots are the F^2 side, and
   rhs is the inhomogeneous value.

   Note (independent verification, discrepancy D1): the 145-row raw table and the
   certificate encoded in shadow_J3.json are NOT the same functional, up to any
   scalar - their supports differ and the ratios on the common support points take
   69 distinct values. Both are independently valid certificates for S = X2^3, and
   _gen_leanpkg.py uses the raw one. Each branch therefore needs one valid
   certificate for its own monomial, and the branches may use different ones.
2. Emit one solution file per monomial, each shaped like the template, and compile
   each with the project harness (check2.sh, which sets Lean 4.33.1 and the pinned
   Mathlib and reports the exit status). Measured: the X2^3 template compiles in
   7m02s with exit 0 and 0 errors on this machine (lean/lean_sol_check.log). The file
   grows with the certificate, so expect the same order per monomial.
3. Combine the ten per-monomial theorems into the card's statement. The functional is
   different for every monomial, so the combination is a case analysis on the ten
   alternatives for S, with the matching psi in each branch. The inhomogeneous values
   that close the branches are, in the scale of the certificate files:
       J=0  3/110591              J=1  -3981288/276481
       J=2  166338722303081/1693440   J=3  456193/124415
       J=4  497657/10             J=5  -13824/7
       J=6  -41018203/2130048     J=7  -41471/5
       J=8  2                     J=9  3/4
   All ten are non-zero, which is what makes each branch close.
4. Check the axioms of the finished file: only propext, Classical.choice and
   Quot.sound, and no sorry anywhere.
5. File on the service. Blocked: the stored prove2.me API key returns 401 for both
   credentials, so acceptance-test step 3 needs a reissued key.

## Two things to settle first

- The issue text says Lean 4.34.1. The pinned environment in this project, and the
  platform default recorded in the project lakefile, is Lean 4.33.1 with the same
  Mathlib commit 0df444a3. The 4.34.1 in the card text looks like a transcription
  slip and should be corrected before the card is filed.
- The X2^3 template and the nine other monomials use different functionals. A
  combined proof must not reuse one functional for all ten; each branch needs its own
  certificate.
- The card's own Lean statement, monomials_statement.lean, still ends with sorry.
  That file is the theorem to be proved and it is committed here as
  lean/monomials_statement.lean; the finished file must replace the sorry and
  carry the proof.

## What the independent verification found

The verifier, working from the Lean sources, recorded three discrepancies. None of
them invalidates the card, and all three are recorded in independent/VERDICT.md.

  D1  the 145-row raw table and the shadow_J3 certificate are different
      functionals, both valid for X2^3; see step 1 above
  D2  the auxiliary 126-row cq2_x2cube_psi_table.json is not a valid certificate:
      it fails to annihilate 1 of 2516 columns and 13 of 3003 F^2 multiples, and
      its psi(rhs) disagrees with the expected value stored in the same file. It is
      not the file the Lean pipeline reads, so the certificates are unaffected, but
      the generators must not read it.
  D3  the card's Lean theorem is still sorry; what is verified so far is the
      certificate data, not a machine-checked Lean proof.
