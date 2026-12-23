#!/bin/bash
# Independent build of the two closing modules, into MY OWN output directory.
# Nothing in the package or in the producer's .lake/build is touched.
# The four activity modules and the preamble are imported from the producer's
# already-built .olean files (their exit-0 logs are checked separately, and I
# have verified byte-identity of their sources with the delivered mod/*.lean).
set -o pipefail
export HOME=/workspace/.home
export ELAN_HOME=/workspace/.elan
export PATH=/workspace/.elan/bin:$PATH

PROJ=/workspace/leanenv
PKG=/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9
OUT=/workspace/_hxn_work/verifier_scratch/card2b
OLEANS=$OUT/oleans
LEAN_BIN=/workspace/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
mkdir -p "$OLEANS"

# the producer's LEAN_PATH, with MY directory first so that my own
# Sol_X2Sixth_close.olean is picked up
export LEAN_PATH="$OLEANS:$PROJ/.lake/build/lib/lean:$(cat $PKG/lean/build/lean_path.txt | tr -d '\n')"

{
  echo "=== environment ==="
  echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "lean: $($LEAN_BIN --version)"
  echo "module source: $PROJ/Sol_X2Sixth_close.lean  (byte-identical to $PKG/lean/mod/Sol_X2Sixth_close.lean: $(cmp -s $PROJ/Sol_X2Sixth_close.lean $PKG/lean/mod/Sol_X2Sixth_close.lean && echo yes || echo NO))"
  echo "=== build ==="
  cd "$PROJ"
  time "$LEAN_BIN" --threads=1 Sol_X2Sixth_close.lean -o "$OLEANS/Sol_X2Sixth_close.olean"
  STATUS=$?
  echo "=== exit status: $STATUS ==="
  exit $STATUS
} 2>&1 | tee "$OUT/lean_mod_close_MINE.log"
echo "close exit status: ${PIPESTATUS[0]}" >> "$OUT/lean_mod_close_MINE.status"

{
  echo "=== environment ==="
  echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "lean: $($LEAN_BIN --version)"
  echo "module source: $PROJ/Sol_X2Sixth.lean  (byte-identical to $PKG/lean/mod/Sol_X2Sixth.lean: $(cmp -s $PROJ/Sol_X2Sixth.lean $PKG/lean/mod/Sol_X2Sixth.lean && echo yes || echo NO))"
  echo "=== build ==="
  cd "$PROJ"
  time "$LEAN_BIN" --threads=1 Sol_X2Sixth.lean -o "$OLEANS/Sol_X2Sixth.olean"
  STATUS=$?
  echo "=== exit status: $STATUS ==="
  exit $STATUS
} 2>&1 | tee "$OUT/lean_mod_statement_MINE.log"
echo "statement exit status: ${PIPESTATUS[0]}" >> "$OUT/lean_mod_statement_MINE.status"
echo "MY BUILD DONE"
