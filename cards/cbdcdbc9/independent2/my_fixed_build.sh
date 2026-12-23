#!/bin/bash
# Decisive test: is the DUPLICATE 'end HodgeComputer.CycleQ2' the only obstacle
# in the close module?  I build MY OWN copy with that one line removed (the
# package is not touched), then build the statement module against it and read
# the #check / #print axioms receipt.
set -o pipefail
export HOME=/workspace/.home
export ELAN_HOME=/workspace/.elan
export PATH=/workspace/.elan/bin:$PATH

PROJ=/workspace/leanenv
PKG=/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9
OUT=/workspace/_hxn_work/verifier_scratch/card2b
FIX=$OUT/fixed
OLEANS=$OUT/oleans2
LEAN_BIN=/workspace/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
mkdir -p "$FIX" "$OLEANS"

# my copy of the close module with the SECOND (duplicate) 'end' line removed
python3 - "$PROJ/Sol_X2Sixth_close.lean" "$FIX/Sol_X2Sixth_close.lean" <<'PY'
import sys
src, dst = sys.argv[1], sys.argv[2]
lines = open(src).read().split("\n")
out, n = [], 0
for ln in lines:
    if ln.strip() == "end HodgeComputer.CycleQ2":
        n += 1
        if n == 2:
            continue
    out.append(ln)
open(dst, "w").write("\n".join(out))
print("source: %d 'end HodgeComputer.CycleQ2' lines, kept %d" % (n, n - 1))
PY
cp "$PROJ/Sol_X2Sixth.lean" "$FIX/Sol_X2Sixth.lean"

export LEAN_PATH="$OLEANS:$PROJ/.lake/build/lib/lean:$(cat $PKG/lean/build/lean_path.txt | tr -d '\n')"

{
  echo "=== environment ==="
  echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "lean: $($LEAN_BIN --version)"
  echo "source: MY COPY $FIX/Sol_X2Sixth_close.lean (package untouched)"
  echo "=== build ==="
  cd "$FIX"
  time "$LEAN_BIN" --threads=1 Sol_X2Sixth_close.lean -o "$OLEANS/Sol_X2Sixth_close.olean"
  STATUS=$?
  echo "=== exit status: $STATUS ==="
  exit $STATUS
} 2>&1 | tee "$OUT/lean_mod_close_FIXED.log"

{
  echo "=== environment ==="
  echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "lean: $($LEAN_BIN --version)"
  echo "source: MY COPY $FIX/Sol_X2Sixth.lean (byte-identical to the package's mod/Sol_X2Sixth.lean: $(cmp -s $FIX/Sol_X2Sixth.lean $PKG/lean/mod/Sol_X2Sixth.lean && echo yes || echo NO))"
  echo "=== build ==="
  cd "$FIX"
  time "$LEAN_BIN" --threads=1 Sol_X2Sixth.lean -o "$OLEANS/Sol_X2Sixth.olean"
  STATUS=$?
  echo "=== exit status: $STATUS ==="
  exit $STATUS
} 2>&1 | tee "$OUT/lean_mod_statement_FIXED.log"
echo "FIXED BUILD DONE"
