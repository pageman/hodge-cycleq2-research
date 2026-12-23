#!/usr/bin/env python3
"""Adversarial probe #2 (v2) on the modular packaging: per-declaration PROOF BODY
comparison between the monolith lean/Sol_X2Sixth.lean and lean/mod/*.lean.

v1 was buggy: it split the statement at the first ':=', which occurs inside
'(R := ℁)', and it included the module footer in the last block.
v2 splits at the ':= by' that starts the proof, and truncates every block at the
first line that is a module/section boundary.
"""
import re
from pathlib import Path

LEAN = Path("/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9/lean")
DECL = re.compile(r"^(def|lemma|theorem|structure|abbrev)\s+([A-Za-z_][A-Za-z0-9_'.]*)")
BOUND = re.compile(r"^(end HodgeComputer\.CycleQ2|set_option (maxHeartbeats|maxRecDepth)|/-\!|import )")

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
        # cut at the first boundary line
        cut = []
        for ln in body:
            if BOUND.match(ln.strip()):
                break
            cut.append(ln)
        txt = "\n".join(cut)
        m = re.search(r":=\s*by\b", txt)
        if m:
            stmt, proof = txt[:m.start()], txt[m.start():]
        else:
            i = txt.rfind(":=")
            stmt, proof = (txt[:i], txt[i:]) if i >= 0 else (txt, "")
        out.setdefault(name, []).append((stmt.rstrip(), proof.rstrip()))
    return out

mono = parse(LEAN / "Sol_X2Sixth.lean")
mods = {}
for p in sorted((LEAN / "mod").glob("*.lean")):
    for k, v in parse(p).items():
        mods.setdefault(k, []).extend(v)

print("monolith declarations:", len(mono), " module declarations:", len(mods))
print("names only in monolith:", sorted(set(mono) - set(mods)))
print("names only in modules :", sorted(set(mods) - set(mono)))

stmt_diff, proof_diff = [], []
for k in sorted(set(mono) & set(mods)):
    ms, ds = sorted(mono[k]), sorted(mods[k])
    if len(ms) != len(ds):
        stmt_diff.append((k, "count %d vs %d" % (len(ms), len(ds)))); continue
    for (s1, p1), (s2, p2) in zip(ms, ds):
        if s1 != s2:
            stmt_diff.append((k, s1[-160:], s2[-160:]))
        if p1 != p2:
            proof_diff.append((k, p1[:200], p2[:200]))

print()
print("STATEMENT differences:", len(stmt_diff))
for d in stmt_diff[:4]: print("   ", d[0]); print("      mono:", d[1]); print("      mod :", d[2])
print("PROOF-BODY differences:", len(proof_diff))
for d in proof_diff[:4]: print("   ", d[0]); print("      mono:", d[1]); print("      mod :", d[2])
noProof = [k for k in mono if any(not p for _s, p in mono[k])]
print("declarations with an empty proof body in the monolith:", len(noProof), noProof[:10])
ok = not stmt_diff and not proof_diff and set(mono) == set(mods)
print()
print("BODY-PROBE-v2:", "PASS (identical statement AND proof body for all %d declarations)" % len(mono)
      if ok else "FAIL")
