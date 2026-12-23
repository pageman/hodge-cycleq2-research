#!/bin/bash
# Final decisive build: the statement module with the stray 'end HodgeComputer.CycleQ2'
# (line 12) removed, against my already-built (fixed) close module.
set -o pipefail
export HOME=/workspace/.home ELAN_HOME=/workspace/.elan
export PATH=/workspace/.elan/bin:$PATH
PROJ=/workspace/leanenv
PKG=/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9
OUT=/workspace/_hxn_work/verifier_scratch/card2b
FIX2=$OUT/fixed2
OLEANS=$OUT/oleans2
LEAN_BIN=/workspace/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
mkdir -p "$FIX2" "$OLEANS"

python3 - "$OUT/fixed/Sol_X2Sixth.lean" "$FIX2/Sol_X2Sixth.lean" <<'PY'
import sys
src, dst = sys.argv[1], sys.argv[2]
lines = open(src).read().split("\n")
out, n = [], 0
for ln in lines:
    if ln.strip() == "end HodgeComputer.CycleQ2":
        n += 1
        continue
    out.append(ln)
open(dst, "w").write("\n".join(out))
print("removed %d stray 'end HodgeComputer.CycleQ2' line(s)" % n)
PY

export LEAN_PATH="$OLEANS:$PROJ/.lake/build/lib/lean:$(cat $PKG/lean/build/lean_path.txt | tr -d '\n')"

{
  echo "=== environment ==="
  echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "lean: $($LEAN_BIN --version)"
  echo "source: MY COPY $FIX2/Sol_X2Sixth.lean"
  echo "        (the package's mod/Sol_X2Sixth.lean with the stray 'end' line removed;"
  echo "         the rest is byte-identical: $(cmp -s <(grep -v '^end HodgeComputer.CycleQ2$' $PKG/lean/mod/Sol_X2Sixth.lean) <(grep -v '^end HodgeComputer.CycleQ2$' $OUT/fixed/Sol_X2Sixth.lean) && echo yes || echo NO))"
  echo "=== build ==="
  cd "$FIX2"
  time "$LEAN_BIN" --threads=1 Sol_X2Sixth.lean -o "$OLEANS/Sol_X2Sixth.olean"
  STATUS=$?
  echo "=== exit status: $STATUS ==="
  exit $STATUS
} 2>&1 | tee "$OUT/lean_mod_statement_FIXED2.log"
echo "FINAL BUILD DONE"
