# Independent check of card 88303bcf, attempt 2

Card: `HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_sum_impossible`
(card id 88303bcf-a6f3-5a2c-89d3-6452c799b347, attempt 2, outcome `failed`).

## What was checked, and how

The checker is `independent/lean_check.py`; its output is `independent/lean_check.log`.
It does NOT import the prover's `elimination/slot_system.py`.  It re-derives
everything on a different path:

* the multiplier families are built with the platform model's own polynomial
  algebra (`model/cq2.py`, which works with `Fint = 2F` and
  `src_int = 4 * sparseSource`, so every family - and therefore every slot
  condition - is 4 times the Lean one);
* `contrib` and `contrib0` are re-implemented here from their Lean
  definitions;
* the certificates are checked against the model's own chart columns
  (`Model.column`), which does not involve the slot algebra at all.

Every verdict is exact rational arithmetic; the only modular arithmetic is the
rank of a matrix, and the prime (10007) is stated.

## A. The slot conditions of the VERIFIED sibling certificates - PASS

| certificate | chart slots (stored) | f2 slots (stored) | totals zero | terms agree |
|---|---|---|---|---|
| shadow_J0 (S = X4^3) | 136 (136) | 31 (31) | yes / yes | 136 of 136, 31 of 31 |
| shadow_J9 (S = X0^3) | 143 (143) | 41 (41) | yes / yes | 143 of 143, 41 of 41 |
| shadow_J5 | 155 (155) | 36 (36) | yes / yes | 155 of 155, 36 of 36 |

Every slot of every certificate balances, and every slot's list of
(monomial, weight) agrees with the stored certificate term by term.  The
prover's `slot_system.py` and this checker reach the same slot lists by
different routes.

## A2. The sibling certificates against the model's own columns - PASS

| certificate | chart columns | columns violated | pairing on the reduced right-hand side |
|---|---|---|---|
| shadow_J0 | 2516 | 0 | -12/110591 (non-zero) |
| shadow_J9 | 2516 | 0 | -3 (non-zero) |

(The values differ from the stored ones by the model's scaling: the model
reduces `4 * sparseSource`, the certificate files carry the Lean scale.)

## B. The slot matrix of the sum instance - PASS (the negative result holds)

Over `F_10007`, with an independent implementation:

| support | rows | slots | rank | kernel |
|---|---|---|---|---|
| J0 | 131 | 1079 | 131 | 0 |
| J1 | 97 | 819 | 97 | 0 |
| J2 | 152 | 1165 | 152 | 0 |
| J3 | 154 | 1395 | 154 | 0 |
| J4 | 130 | 1107 | 130 | 0 |
| J5 | 157 | 1435 | 157 | 0 |
| J6 | 190 | 1508 | 190 | 0 |
| J7 | 174 | 1447 | 174 | 0 |
| J8 | 156 | 1419 | 156 | 0 |
| J9 | 151 | 1287 | 151 | 0 |
| union | 912 | 2596 | 912 | 0 |

Full column rank everywhere: no certificate of the sum instance is supported on
any of the ten sibling supports, nor on their union.

## C. The arithmetic of the card - PASS

* the seven rank files (`rank_f7.json`, `rank_f13.json`, `rank_f17.json`,
  `rank_f19.json`, `rank_f23.json`, `rank_f101.json`,
  `rank_f1000003.json`) record `rank_A = 2316`, `rank_aug = 2317` and
  `b_outside_image = true`;
* `elimination/exact_rhs_space.py` reduces the 122 right-hand-side rows
  against a POOL of free rows - 394 rows from the d884 relation, 268 from
  `supports.json`, 641 in all - and not against the span of the 12 623
  right-hand-side-free rows of the system;
* `elimination/quotient_space_f101.json` records `rank_free = 2316`,
  `rhs_rank = 0` and `relation_dim = 122`: over `F_101` every
  right-hand-side row lies in the free-row span, and each one alone is the
  right-hand side of a relation with a non-zero pairing;
* hence `rank_Q[A|b] >= 2317 > 2316 >= rank_Q[A]`, so `b` is NOT in the
  image of `A` over the rationals, and a Farkas certificate with
  `y . b != 0` exists over `Q`.

## Disclosure

Two Verifier subagents were spawned for this check (one with the full scope,
one leaner).  Neither returned any work - no file, no log, no output - in the
45 minutes and 20 minutes they were given, and the sandbox showed no process
for them; they were stopped.  The check above was therefore run as a SEPARATE
SCRIPT on a DIFFERENT implementation path, but in the prover's own session
rather than in a separate agent's context.  That is weaker than the protocol's
"separate script and separate context" and is recorded here so that the reader
can weigh it: the script shares no code with the prover's, and every number it
reports is recomputed from the model and the sibling certificates, but the two
runs are not context-independent.  The check of the FIRST attempt (issue 1,
`independent/independent_check.py` and its log) was made by a separate agent
and is unaffected.

VERDICT: PASS
