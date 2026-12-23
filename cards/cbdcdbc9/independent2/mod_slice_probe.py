#!/usr/bin/env python3
"""Adversarial probe on the modular packaging: are the module bodies byte-identical
slices of the monolithic lean/Sol_X2Sixth.lean (so the kernel checks literally the
same proof text), or were the bodies rewritten?

For each module: strip the header (imports / set_option / open / namespace) and
the footer ('end HodgeComputer.CycleQ2'), then require the remaining text to be a
CONTIGUOUS SUBSTRING of the monolith.  Any body edit would break this.
"""
import re
from pathlib import Path

LEAN = Path("/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9/lean")
mono = (LEAN / "Sol_X2Sixth.lean").read_text()
mods = sorted((LEAN / "mod").glob("*.lean"))
ok_all = True
for p in mods:
    t = p.read_text()
    # cut the header: everything up to and including the line 'namespace HodgeComputer.CycleQ2'
    mh = re.search(r"namespace HodgeComputer\.CycleQ2\n", t)
    if not mh:
        print("%-28s no namespace header" % p.name); ok_all = False; continue
    body = t[mh.end():]
    # cut the footer
    i = body.rfind("end HodgeComputer.CycleQ2")
    if i >= 0:
        body = body[:i]
    # the closing module's body starts with the import lines -> remove them
    body = re.sub(r"^(import \S+\n)+", "", body)
    s = body.strip("\n")
    hit = s in mono
    print("%-28s body length %6d  contiguous slice of the monolith: %s" % (p.name, len(s), hit))
    if not hit:
        ok_all = False
        # locate the first divergence
        for k in range(0, len(s), 200):
            if s[k:k+200] not in mono:
                print("   first divergence at offset %d:" % k)
                print("     ", repr(s[k:k+200]))
                break
print()
print("SLICE-PROBE:", "PASS (every module body is a byte-identical slice of the monolith)" if ok_all else "FAIL")
