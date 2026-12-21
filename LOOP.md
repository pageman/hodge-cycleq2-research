# The CycleQ2 research loop

This repository is the persistent memory of the loop. The issues are the
obligations, backlog.json is the machine-readable backlog, state.json is what the
loop reads and writes, and cards/<card-id>/ holds the artefacts of each attempt.

## Components

| component | where |
|---|---|
| research backlog | the 25 issues (1-25) of the open HodgeComputer.CycleQ2 cards |
| orchestrator | /workspace/_hxn_work/orchestrator.py (scan, select, record, report, commit) |
| automatic trigger | scheduled task 476327007826138, daily 03:17 UTC, one iteration per firing |
| verification harness | Lean 4.33.1 with Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474, project /workspace/leanenv, harness /workspace/hodge_lean/check2.sh |
| persistent memory | this repository: state.json, backlog.json, the issues, and cards/ |

## How one iteration runs

1. orchestrator.py --scan reads the backlog and the state.
2. orchestrator.py --select picks the next eligible card, records the attempt in
   state.json, and comments on the issue. The agent never picks a card by hand.
3. The card is worked on in an isolated worktree
   /workspace/_hxn_work/worktrees/<card-id-prefix>.
4. Independent verification: a different code path from the one that produced the
   result, and, where the cost allows, a different agent. A Lean result counts only
   if the file compiles with exit 0, has no sorry, and uses no axiom beyond
   propext, Classical.choice, Quot.sound.
5. The artefacts (file, build log, verification log) are committed under cards/,
   then orchestrator.py --record CARD_ID STATUS NOTE writes the outcome to state.json.
6. orchestrator.py --report prints the exceptions: verified results, failed or
   blocked tasks, mathematical ambiguities, significant discoveries, and the
   decisions that need human approval.

## Selection policy

Readiness first (certificate_verified, then certificate_ready, then
needs_rederivation, then untouched), then the polarity class (prove before
disprove), then the issue number. A card is skipped when it is verified or
escalated, or when it has failed twice. depends_on gates eligibility: a card whose
dependency is not verified is not eligible.

## Polarity

A card whose statement is a negation of an existential is proved by showing the
existential is empty. A card whose statement is an existential is disproved by
showing it fails. The rule was read off the campaign's own record, not assumed.

## Guardrails

Theorem changes, scientific acceptance and any public or breakthrough claim stay
subject to human approval. The loop does not file on prove2.me, does not push to
the published mirror repository pageman/formalization-audit-isp, and does not
publish. A card is never marked verified unless independent verification passed
and the logs are committed.

## Two things that bite

- The commit helper gh_commit_batch.py needs the owner-prefixed repository slug
  (pageman/hodge-cycleq2-research). With a bare name the ref lookup returns 404
  and the state is silently not committed.
- The platform model scales by 4: Fint = 2F and src_int = 4 * sparseSource. The
  certificate machinery and the Lean data pipeline use different scales, and the
  two must be reconciled by that factor.

## Environment pins

Lean 4.33.1 (the platform default) with Mathlib at
0df444a360eaa60ab8c11dca51a86af692955474. Card texts that say Lean 4.34.1 with
that Mathlib commit are a transcription slip; the pinned environment and the
project lakefile say 4.33.1.
