# Next step for card cbdcdbc9 — the certificate is proved, the filing is not

## What this attempt established

The card's theorem is true and is now certified over ℚ: there is an exact
rational functional on the raw degree-28 polynomials that annihilates all
7143 chart columns and every multiple of F^2 and does not annihilate
-S^2 sparseSource (`elimination/certificate.json`, re-verified exactly by
`elimination/verify_certificate.py`).  The Lean packaging of that certificate
is `lean/Sol_X2Sixth.lean`.

Two claims in the issue text are false and should be corrected there (a
statement change, so this is left to the human):

  * the rank of the reduced chart matrix over F101 is **5005**, not 7143
    (the column count); the same rank is measured over F7 and F13;
  * a certificate over F101 does not by itself certify infeasibility over ℚ
    (M x = b with M = [p], b = 1 is infeasible over F_p and feasible over
    ℚ).  The certificate in this attempt is over ℚ, and it was obtained by
    solving the modular relation exactly and checking the exact solution
    against all 7143 equations.

## What is left, and who does it

1. **Filing on prove2.me is a human action.**  The acceptance test's third
   item (the statement filed on the service and accepted) is guardrail-blocked
   for the loop.  The file to file is `lean/Sol_X2Sixth.lean`; it carries the
   card's statement verbatim at its root, with the `sorry` replaced by the
   proof.
2. **The Lean version in the issue text.**  The issue says Lean 4.34.1; the
   pinned environment and the platform default are 4.33.1 with Mathlib at
   0df444a360eaa60ab8c11dca51a86af692955474.  Same flag as card 3f8b747a.
3. **The issue's certificate paragraph.**  It should be replaced by the
   certificate in this directory, with the rank corrected.

## If the single file does not fit in memory

It does not, and this is measured, not assumed: the single-file build is
OOM-killed by the 5 GB cgroup limit after 20m16s (`lean/build/lean_Sol_X2Sixth.log`,
exit status 137).  The proof is therefore compiled in twelve modules, cut
mechanically at the section markers by `lean/package_modular.py`:

    CycleQ2Preamble.lean       the definitions, the certificate table, the monomial algebra
    Sol_X2Sixth_act1..4.lean   the 11440 activity-resolution lemmas
    Sol_X2Sixth_close_j0..j4.lean  the five heavy Section 7 lemmas, one module each
    Sol_X2Sixth_close.lean     the vanishing of the functional on the chart divergence
    Sol_X2Sixth.lean           the card's statement, with the axiom receipt

Two things have to be carried over by hand in such a cut, because Lean
scopes them per file: the `set_option maxHeartbeats` / `maxRecDepth`
budgets that were in force at the cut point, and the namespace
(`set_option autoImplicit false`, `noncomputable section`, the `open`s,
`namespace HodgeComputer.CycleQ2`).  `lean/package_modular.py` does both.

The card's theorem is declared at the *root* of the file, outside the
namespace, with its fully qualified name.  Inside `namespace
HodgeComputer.CycleQ2` a dotted name resolves relatively, so a theorem
declared there as `HodgeComputer.CycleQ2.foo` would really be
`HodgeComputer.CycleQ2.HodgeComputer.CycleQ2.foo`.

## One more thing the compiler caught, worth keeping

The generator once emitted `lemma rowSum_A : ... :=` followed by a tactic,
with the `by` missing - which Lean reads as a *term*, not a tactic, and
reports as `unknown identifier 'simp'`.  The generator now checks for that
class of mistake itself (`gen_card2.py --validate`: "every proof body is
introduced by `by`"), and the file it emits is compiled, not assumed.

## Where these lessons are stored

In the agent's own memory as the topic `cycleq2-lean-packaging` (created
2026-12-23; the memory service refuses a *new* topic with "Insufficient
resources" once an agent's store holds 10 topics - that per-store cap, not
the body size, is the cause), mirrored in the topic
`research-study-production-pipeline`; and here, in `README.md` and this file.
