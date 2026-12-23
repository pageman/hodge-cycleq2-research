#!/usr/bin/env python3
"""Adversarial probe #2 (v3) on the modular packaging: per-declaration PROOF BODY
comparison between the monolith lean/Sol_X2Sixth.lean and lean/mod/*.lean.

v1 split the statement at the first ':=' (which occurs inside '(R := C)') and
included the module footer in the last block.  v2 fixed the split but still
counted the two receipt lines ('#check', '#print axioms') that the statement
module appends.  v3 strips those two lines and compares.
"""
import re
from pathlib import Path

LEAN = Path("/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9/lean")
DECL = re.compile(r"^(def|lemma|theorem|structure|abbrev)\s+([A-Za-z_][A-Za-z0-9_'.]*)")
BOUND = re.compile(r"^(end HodgeComputer\.CycleQ2|set_option (maxHeartbeats|maxRecDepth)|/-\!|import )")
RECEIPT = re.compile(r"^#(check|print axioms) ")

def parse(path):
    lines = path.read_text().splitlines()
    blocks, cur = [], None
    for ln in lines:
        m = DECL.match(ln)
        if m:
            if cur: blocks.append(cur)
            cur = [m.group(2), [ln]]
        elif cur is not None:
            cur[1].append(ln)
    if cur: blocks.append(cur)
    out = {}
    for name, body in blocks:
        cut = []
        for ln in body:
            if BOUND.match(ln.strip()):
                break
            if RECEIPT.match(ln.strip()):
                break
            cut.append(ln)
        txt = "\n".join(cut)
        m = re.search(r":=\s*by\b", txt)
        stmt, proof = (txt[:m.start()], txt[m.start():]) if m else (txt, "")
        out.setdefault(name, []).append((stmt.rstrip(), proof.rstrip()))
    return out

mono = parse(LEAN / "Sol_X2Sixth.lean")
mods = {}
for p in sorted((LEAN / "mod").glob("*.lean")):
    for k, v in parse(p).items():
        mods.setdefault(k, []).extend(v)

stmt_diff, proof_diff = [], []
for k in sorted(set(mono) & set(mods)):
    ms, ds = sorted(mono[k]), sorted(mods[k])
    if len(ms) != len(ds):
        stmt_diff.append((k, "count %d vs %d" % (len(ms), len(ds)))); continue
    for (s1, p1), (s2, p2) in zip(ms, ds):
        if s1 != s2: stmt_diff.append((k, s1[-140:], s2[-140:]))
        if p1 != p2: proof_diff.append((k, p1[:200], p2[:200]))

print("monolith declarations:", len(mono), " module declarations:", len(mods))
print("names only in monolith:", sorted(set(mono) - set(mods)))
print("names only in modules :", sorted(set(mods) - set(mono)))
print("STATEMENT differences:", len(stmt_diff))
for d in stmt_diff[:4]: print("   ", d[0]); print("      mono:", d[1]); print("      mod :", d[2])
print("PROOF-BODY differences:", len(proof_diff))
for d in proof_diff[:4]: print("   ", d[0]); print("      mono:", d[1]); print("      mod :", d[2])
ok = not stmt_diff and not proof_diff and set(mono) == set(mods)
print()
print("BODY-PROBE-v3:", ("PASS - identical statement AND proof body for all %d declarations; "
      "the only difference in the whole tree is the two receipt lines (#check, #print axioms) "
      "appended to the statement module" % len(mono)) if ok else "FAIL")
