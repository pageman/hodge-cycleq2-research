#!/bin/bash
# The modular build of card 88303bcf (S = S0, the sum of the ten monomials).
#
# The single file holds the proof terms of all the activity lemmas in one
# elaboration environment, and on this machine (5 GB) that environment does
# not fit: the single-file build is OOM-killed (exit 137).  The modular build
# carries the same declarations in the same namespaces - the preamble once,
# the activity lemmas in four modules, the closing lemmas in one, and the file
# with the card's own statement - so the proof the kernel checks is the same
# proof, and the axiom receipt is the receipt for that proof.
#
# Two properties of this machine shape the driver:
#   * 'lake env' costs about two minutes per call here, so the Lean path is
#     captured once and the Lean binary is called directly afterwards;
#   * a background job is capped at 30 minutes, so the driver is resumable: a
#     module whose .olean is newer than its source is skipped, and the driver
#     takes explicit module names so the set can be split across jobs.
set -o pipefail

export HOME=/workspace/.home
export ELAN_HOME=/workspace/.elan
export PATH=/workspace/.elan/bin:$PATH

MOD=${MOD:-/workspace/_hxn_work/worktrees/88303bcf/cards/88303bcf/lean/mod}
OUT=${OUT:-/workspace/_hxn_work/worktrees/88303bcf/cards/88303bcf/lean/build}
PROJ=/workspace/leanenv
LEAN_BIN=/workspace/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean

mkdir -p "$OUT" "$PROJ/.lake/build/lib/lean"

for f in "$MOD"/*.lean; do
  b=$(basename "$f")
  if [ ! -f "$PROJ/$b" ] || ! cmp -s "$f" "$PROJ/$b"; then
    cp "$f" "$PROJ/$b"
    echo "copied $b"
  fi
done

if [ ! -f "$OUT/lean_path.txt" ]; then
  (cd "$PROJ" && /workspace/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lake env printenv LEAN_PATH) > "$OUT/lean_path.txt"
fi
export LEAN_PATH=$(cat "$OUT/lean_path.txt")

echo "=== modular build started $(date -u +%Y-%m-%dT%H:%M:%SZ) ===" | tee -a "$OUT/build_mod.log"

build_one () {
  local name="$1"
  local olean="$PROJ/.lake/build/lib/lean/$name.olean"
  if [ -f "$olean" ] && [ "$olean" -nt "$PROJ/$name.lean" ]; then
    echo "$name: up to date, skipped" | tee -a "$OUT/build_mod.log"
    return 0
  fi
  {
    echo "=== environment ==="
    echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
    echo "file: $PROJ/$name.lean"
    echo "module: $name"
    echo "=== build ==="
    cd "$PROJ"
    time "$LEAN_BIN" --threads=1 "$name.lean" -o ".lake/build/lib/lean/$name.olean"
    STATUS=$?
    echo "=== exit status: $STATUS ==="
    exit $STATUS
  } 2>&1 | tee "$OUT/lean_mod_$name.log"
  echo "$name exit status: ${PIPESTATUS[0]}" | tee -a "$OUT/build_mod.log"
}

if [ $# -gt 0 ]; then
  for name in "$@"; do
    build_one "$name"
  done
  echo "=== modular build finished $(date -u +%Y-%m-%dT%H:%M:%SZ) ===" | tee -a "$OUT/build_mod.log"
  exit 0
fi

build_one CycleQ2Preamble

for pair in "Sol_S0Sum_act1 Sol_S0Sum_act2" "Sol_S0Sum_act3 Sol_S0Sum_act4"; do
  for name in $pair; do
    build_one "$name" &
  done
  wait
done

for pair in "Sol_S0Sum_close_j0 Sol_S0Sum_close_j1" "Sol_S0Sum_close_j2 Sol_S0Sum_close_j3" "Sol_S0Sum_close_j4"; do
  for name in $pair; do
    build_one "$name" &
  done
  wait
done

build_one Sol_S0Sum_close

{
  echo "=== environment ==="
  echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "file: $PROJ/Sol_S0Sum.lean"
  echo "=== build ==="
  cd "$PROJ"
  time "$LEAN_BIN" --threads=1 Sol_S0Sum.lean -o ".lake/build/lib/lean/Sol_S0Sum.olean"
  STATUS=$?
  echo "=== exit status: $STATUS ==="
  exit $STATUS
} 2>&1 | tee "$OUT/lean_mod_statement.log"
echo "statement exit status: ${PIPESTATUS[0]}" | tee -a "$OUT/build_mod.log"

echo "=== modular build finished $(date -u +%Y-%m-%dT%H:%M:%SZ) ===" | tee -a "$OUT/build_mod.log"
