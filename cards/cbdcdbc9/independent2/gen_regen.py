#!/usr/bin/env python3
"""Independent check: does lean/gen_card2.py regenerate the delivered
lean/Sol_X2Sixth.lean byte-for-byte?  (read-only: the generator is imported,
never run with --emit, and nothing is written to the package.)
"""
import importlib.util, hashlib, sys
from pathlib import Path

LEAN = Path("/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9/lean")
spec = importlib.util.spec_from_file_location("gen_card2", LEAN / "gen_card2.py")
g = importlib.util.module_from_spec(spec); spec.loader.exec_module(g)

T = g.load_template()
raw, data = g.load_certificate()
rows, D = g.scale_rows(raw)
print("certificate rows:", len(rows), " scale factor D =", D)
out = g.emit_card2(rows, T)
delivered = (LEAN / "Sol_X2Sixth.lean").read_text()
print("regenerated length:", len(out), " delivered length:", len(delivered))
print("identical:", out == delivered)
if out != delivered:
    import difflib
    d = list(difflib.unified_diff(delivered.splitlines(), out.splitlines(),
                                  "delivered", "regenerated", lineterm="", n=1))
    print("diff lines:", len(d))
    for ln in d[:40]:
        print("   ", ln[:200])
print("sha256 regenerated:", hashlib.sha256(out.encode()).hexdigest())
print("sha256 delivered :", hashlib.sha256(delivered.encode()).hexdigest())

# the modular modules must be the packaging of the SAME text
mods = sorted((LEAN / "mod").glob("*.lean"))
print()
print("module files:", [p.name for p in mods])
print()
print("GEN-REGEN:", "PASS" if out == delivered else "FAIL")
