#!/bin/bash
# Generic watcher: report every lean_mod_*.log in the producer's build dir and
# whether it has reached a final '=== exit status: N ===' line.
PKG=/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9
B=$PKG/lean/build
OUT=/workspace/_hxn_work/verifier_scratch/card2b
LOG=$OUT/build_poll2.log
DEADLINE=$(( $(date +%s) + 2400 ))
while :; do
  NOW=$(date -u +%Y-%m-%dT%H:%M:%SZ)
  {
    echo "===== $NOW ====="
    for f in $(ls -1 $B/lean_mod_*.log 2>/dev/null | sort); do
      st=$(grep -o '=== exit status: [0-9]* ===' "$f" | tail -1)
      if [ -n "$st" ]; then echo "  DONE   $(basename $f)  $st"; else echo "  RUNNING $(basename $f)  (no exit status yet)"; fi
    done
  } >> "$LOG"
  if [ -f "$B/lean_mod_statement.log" ] && grep -q '=== exit status:' "$B/lean_mod_statement.log"; then
     echo "$NOW STATEMENT LOG FINISHED" >> "$LOG"; break
  fi
  if [ $(date +%s) -ge $DEADLINE ]; then echo "$NOW TIMEOUT" >> "$LOG"; break; fi
  sleep 45
done
