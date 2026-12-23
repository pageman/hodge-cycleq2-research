#!/bin/bash
# The Lean build of card cbdcdbc9 (S = X_2^6).
#
# One compile: the certificate file with the axiom receipt appended, so that
# the exit status and the axiom receipt come from the same elaboration.
# --threads=1, because the machine has two cores and 5 GB of RAM.
set -o pipefail

export HOME=/workspace/.home
export ELAN_HOME=/workspace/.elan
export PATH=/workspace/.elan/bin:$PATH

SRC=${SRC:-/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9/lean}
OUT=${OUT:-$SRC/build}
PROJECT=/workspace/leanenv
mkdir -p "$OUT" "$PROJECT/work"

cat "$SRC/Sol_X2Sixth.lean" > "$OUT/Sol_X2Sixth_axioms.lean"
printf '\n#check HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible\n#print axioms HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible\n' >> "$OUT/Sol_X2Sixth_axioms.lean"
cp "$OUT/Sol_X2Sixth_axioms.lean" "$PROJECT/work/Sol_X2Sixth_axioms.lean"

{
  echo "=== environment ==="
  echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "file: $OUT/Sol_X2Sixth_axioms.lean"
  echo "toolchain: $(/workspace/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean --version 2>&1 | head -1)"
  echo "mathlib rev: $(grep -o '"rev": "[0-9a-f]*"' $PROJECT/lake-manifest.json | head -20 | tr '\n' ' ')"
  echo "=== build ==="
  cd "$PROJECT"
  time lake env lean --threads=1 work/Sol_X2Sixth_axioms.lean
  STATUS=$?
  echo "=== exit status: $STATUS ==="
  exit $STATUS
} 2>&1 | tee "$OUT/lean_Sol_X2Sixth.log"

exit ${PIPESTATUS[0]}
