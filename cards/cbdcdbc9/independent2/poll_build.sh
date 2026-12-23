#!/bin/bash
# Independent poller: waits for the producer's modular build to produce
# finished module logs.  Read-only w.r.t. the package.
PKG=/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9
B=$PKG/lean/build
OUT=/workspace/_hxn_work/verifier_scratch/card2b
LOG=$OUT/build_poll.log
MODS="CycleQ2Preamble Sol_X2Sixth_act1 Sol_X2Sixth_act2 Sol_X2Sixth_act3 Sol_X2Sixth_act4 Sol_X2Sixth_close Sol_X2Sixth_statement"
DEADLINE=$(( $(date +%s) + 2700 ))
while :; do
  NOW=$(date -u +%Y-%m-%dT%H:%M:%SZ)
  DONE=0; MISS=""
  for m in $MODS; do
    f=$B/lean_mod_$m.log
    if [ -f "$f" ] && tail -5 "$f" 2>/dev/null | grep -q '=== exit status:'; then
      DONE=$((DONE+1))
    else
      MISS="$MISS $m"
    fi
  done
  echo "$NOW finished=$DONE/7 missing:$MISS" >> "$LOG"
  if [ $DONE -eq 7 ]; then echo "$NOW ALL DONE" >> "$LOG"; break; fi
  if [ $(date +%s) -ge $DEADLINE ]; then echo "$NOW TIMEOUT" >> "$LOG"; break; fi
  sleep 45
done
