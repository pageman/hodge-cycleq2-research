# The CycleQ2 research backlog

This repository is the backlog of the HodgeComputer.CycleQ2 campaign: one issue per
open theorem obligation, each carrying the card own statement, the action the card
requires, and the acceptance test that must pass before the issue may close.

Generated on 21 December 2026 from the card census of 17 December 2026. The statements
are the cards own; nothing here is a restatement.

## The cards

The census holds 47 cards of the campaign: **25 open** (filed as issues here), 16 proved
and 6 disproved. This repository files the 25 open ones:

- 7 cards whose statement is a **negation** - to be **proved**.
- 18 cards whose statement asserts **existence** - to be **disproved**.

That polarity rule is the campaign own, read off its record rather than assumed: the
card whose statement negates the X2^3 existential
(`54e36c9a-5495-5ea4-8ee2-bdd5428e01ea`) was **proved**, and the two whose
statements are existentials (`26b82810-966d-465a-92ab-8c5860e9dc0c`,
`9d61a7a7-7131-42df-99dc-7b9dc57a83d2`) were **disproved**. A negation is closed
by a proof; an existence claim is closed by a refutation.

## The acceptance test (every issue repeats it)

1. A Lean 4 file compiles under Lean 4.34.1 with Mathlib at commit `d13f23b7`: exit
   status 0, no `sorry`, no `axiom` beyond `propext`, `Classical.choice`, `Quot.sound`.
2. The proof is checked by a verifier that did not write it - a separate agent in a
   separate context - and the verifier command and its output are recorded in the issue.
3. The result is filed on the proof-checking service and the service reports the
   required action as accepted.
4. The file, the build log and the verification log stay in the repository under the
   card short name, so a reader can re-run the claim.

A proof-generating agent never certifies its own work: step 2 is the separation that
makes the result worth having.

## Files

- `backlog.json` - the machine-readable backlog: one row per issue, with the card id,
  the action, the public card URL and the digest of the statement the issue was built
  from.
- `state.json` - the loop own state: the status of every card, the attempt count,
  the last update, and the next task the orchestrator selected.

## Where the mathematics lives

- `WORMHOLE_DONORS.md` - the donor map: which donor concepts to transport into which card.
- `FINDINGS_hodge_computer.md`, `RESULTS_cluster_a.md` - what the earlier passes established.
- `LEAN_PLAN_X2CUBED.md`, `LEAN_ARCHITECTURE_VEC.md` - the design the compiled
  proof follows, including why the certificate is carried in a computable shadow world.

The cards themselves are public on the proof-checking service; each issue links its card.
