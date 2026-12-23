# The Lean build of card cbdcdbc9 (S = X_2^6)

Every module of the modular build, with the exit status its own log records.
The monolithic single-file build is listed last: it was killed by the 5 GB
memory limit (exit status 137 = 128 + SIGKILL), which is why the proof is
built in modules.

| log | exit status | wall clock | error lines |
|---|---|---|---|
| `lean_mod_CycleQ2Preamble.log` | 0 | 1m45.447s | 0 |
| `lean_mod_Sol_X2Sixth_act1.log` | 0 | 17m39.631s | 0 |
| `lean_mod_Sol_X2Sixth_act2.log` | 0 | 15m31.512s | 0 |
| `lean_mod_Sol_X2Sixth_act3.log` | 0 | 8m26.874s | 0 |
| `lean_mod_Sol_X2Sixth_act4.log` | 0 | 8m26.553s | 0 |
| `lean_mod_Sol_X2Sixth_close_j0.log` | 0 | 2m49.381s | 0 |
| `lean_mod_Sol_X2Sixth_close_j1.log` | 0 | 4m47.767s | 0 |
| `lean_mod_Sol_X2Sixth_close_j2.log` | 0 | 0m56.588s | 0 |
| `lean_mod_Sol_X2Sixth_close_j3.log` | 0 | 2m49.592s | 0 |
| `lean_mod_Sol_X2Sixth_close_j4.log` | 0 | 4m37.340s | 0 |
| `lean_mod_Sol_X2Sixth_close.log` | 0 | 1m53.220s | 0 |
| `lean_mod_statement.log` | 0 | 0m29.497s | 0 |
| `lean_Sol_X2Sixth.log` | 137 | 20m16.629s | 0 |

The statement module carries the axiom receipt:

```
'HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

`build_mod.log` is the raw console record of every run, including the failed
ones: the first cut of the close module carried a duplicated
`end HodgeComputer.CycleQ2`, which the compiler reported.
