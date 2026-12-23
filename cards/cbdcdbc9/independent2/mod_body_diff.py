#!/usr/bin/env python3
import re, difflib
from pathlib import Path
LEAN = Path("/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9/lean")
DECL = re.compile(r"^(def|lemma|theorem|structure|abbrev)\s+([A-Za-z_][A-Za-z0-9_'.]*)")
BOUND = re.compile(r"^(end HodgeComputer\.CycleQ2|set_option (maxHeartbeats|maxRecDepth)|/-\!|import )")
def parse(path):
    lines = path.read_text().splitlines(); blocks=[]; cur=None
    for ln in lines:
        m = DECL.match(ln)
        if m:
            if cur: blocks.append(cur)
            cur=[m.group(2),[ln]]
        elif cur is not None: cur[1].append(ln)
    if cur: blocks.append(cur)
    out={}
    for name, body in blocks:
        cut=[]
        for ln in body:
            if BOUND.match(ln.strip()): break
            cut.append(ln)
        txt="\n".join(cut)
        m=re.search(r":=\s*by\b", txt)
        stmt,proof = (txt[:m.start()], txt[m.start():]) if m else (txt,"")
        out.setdefault(name,[]).append((stmt.rstrip(),proof.rstrip()))
    return out
mono=parse(LEAN/"Sol_X2Sixth.lean"); mods={}
for p in sorted((LEAN/"mod").glob("*.lean")):
    for k,v in parse(p).items(): mods.setdefault(k,[]).extend(v)
k="HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible"
a=mono[k][0][1]; b=mods[k][0][1]
print("mono proof length", len(a), " mod proof length", len(b))
for line in difflib.unified_diff(a.splitlines(), b.splitlines(), "monolith", "module", lineterm="", n=2):
    print(line)
