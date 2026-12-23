#!/bin/bash
# FINAL independent build of the statement module from the CURRENT package source,
# into MY OWN output directory, using the producer's already-built activity and
# close .olean files.  The package is not touched.
set -o pipefail
export HOME=/workspace/.home ELAN_HOME=/workspace/.elan
export PATH=/workspace/.elan/bin:$PATH
PROJ=/workspace/leanenv
PKG=/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9
OUT=/workspace/_hxn_work/verifier_scratch/card2b
FIN=$OUT/final
OLEANS=$OUT/oleans3
LEAN_BIN=/workspace/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
mkdir -p "$FIN" "$OLEANS"
cp "$PROJ/Sol_X2Sixth.lean" "$FIN/Sol_X2Sixth.lean"
export LEAN_PATH="$OLEANS:$PROJ/.lake/build/lib/lean:$(cat $PKG/lean/build/lean_path.txt | tr -d '\n')"
{
  echo "=== environment ==="
  echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "lean: $($LEAN_BIN --version)"
  echo "source: MY COPY of the package's lean/mod/Sol_X2Sixth.lean"
  echo "        (byte-identical to the package's: $(cmp -s $FIN/Sol_X2Sixth.lean $PKG/lean/mod/Sol_X2Sixth.lean && echo yes || echo NO))"
  echo "=== build ==="
  cd "$FIN"
  time "$LEAN_BIN" --threads=1 Sol_X2Sixth.lean -o "$OLEANS/Sol_X2Sixth.olean"
  STATUS=$?
  echo "=== exit status: $STATUS ==="
  exit $STATUS
} 2>&1 | tee "$OUT/lean_mod_statement_MINE_FINAL.log"
echo "DONE"
