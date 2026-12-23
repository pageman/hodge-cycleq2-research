#!/bin/bash
# The modular build of card cbdcdbc9 (S = X_2^6).
#
# The single file holds the proof terms of all 11440 activity lemmas in one
# elaboration environment, and on this machine (5 GB) that environment does
# not fit: the single-file build is OOM-killed (exit 137).  The modular build
# carries the same declarations in the same namespaces - the preamble once,
# the activity lemmas in four modules, the closing lemmas in one, and the file
# with the card's own statement - so the proof the kernel checks is the same
# proof, and the axiom receipt is the receipt for that proof.
#
# Two properties of this machine shape the driver:
#   * `lake env` costs about two minutes per call here (the workspace is on a
#     network mount), so the Lean path is captured once and the Lean binary is
#     called directly afterwards;
#   * a background job is capped at 30 minutes, so the driver is resumable: a
#     module whose .olean is newer than its source is skipped.
#
# The four activity modules are independent of each other (each imports only
# the preamble), so they are compiled two at a time.
set -o pipefail

export HOME=/workspace/.home
export ELAN_HOME=/workspace/.elan
export PATH=/workspace/.elan/bin:$PATH

MOD=${MOD:-/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9/lean/mod}
OUT=${OUT:-/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9/lean/build}
PROJ=/workspace/leanenv
LEAN_BIN=/workspace/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean

mkdir -p "$OUT" "$PROJ/.lake/build/lib/lean"

# copy the modules into the project, but only when the content differs, so
# that the mtimes of the sources stay older than the .oleans they produced
for f in "$MOD"/*.lean; do
  b=$(basename "$f")
  if [ ! -f "$PROJ/$b" ] || ! cmp -s "$f" "$PROJ/$b"; then
    cp "$f" "$PROJ/$b"
    echo "copied $b"
  fi
done

# the Lean path, captured once (it costs two minutes to ask lake for it)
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

# The modules to build.  With no argument the whole set is built; with
# arguments, only those modules - a background job is capped at 30 minutes,
# so the set is split across jobs when a single run does not fit in the cap.
if [ $# -gt 0 ]; then
  for name in "$@"; do
    build_one "$name"
  done
  echo "=== modular build finished $(date -u +%Y-%m-%dT%H:%M:%SZ) ===" | tee -a "$OUT/build_mod.log"
  exit 0
fi

build_one CycleQ2Preamble

# the four activity modules, two at a time
for pair in "Sol_X2Sixth_act1 Sol_X2Sixth_act2" "Sol_X2Sixth_act3 Sol_X2Sixth_act4"; do
  for name in $pair; do
    build_one "$name" &
  done
  wait
done

# the five heavy lemmas of Section 7, one module each, two at a time
for pair in "Sol_X2Sixth_close_j0 Sol_X2Sixth_close_j1" "Sol_X2Sixth_close_j2 Sol_X2Sixth_close_j3" "Sol_X2Sixth_close_j4"; do
  for name in $pair; do
    build_one "$name" &
  done
  wait
done

build_one Sol_X2Sixth_close

# the file that carries the card's statement, with the axiom receipt
{
  echo "=== environment ==="
  echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "file: $PROJ/Sol_X2Sixth.lean"
  echo "=== build ==="
  cd "$PROJ"
  time "$LEAN_BIN" --threads=1 Sol_X2Sixth.lean -o ".lake/build/lib/lean/Sol_X2Sixth.olean"
  STATUS=$?
  echo "=== exit status: $STATUS ==="
  exit $STATUS
} 2>&1 | tee "$OUT/lean_mod_statement.log"
echo "statement exit status: ${PIPESTATUS[0]}" | tee -a "$OUT/build_mod.log"

echo "=== modular build finished $(date -u +%Y-%m-%dT%H:%M:%SZ) ===" | tee -a "$OUT/build_mod.log"