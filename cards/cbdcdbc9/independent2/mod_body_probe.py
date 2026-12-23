#!/usr/bin/env python3
"""Adversarial probe #2 on the modular packaging: are the PROOF BODIES of every
declaration byte-identical between the monolithic lean/Sol_X2Sixth.lean and the
module lean/mod/*.lean?

(The modules deliberately REORDER the declarations - the activity groups are
distributed round-robin over the four activity modules - so a whole-file
contiguous-slice test is the wrong test.  The right test is per-declaration.)

For every declaration name we compare
    statement := the declaration line up to the first ':='
    proof     := the text after that ':=' up to the next declaration, with
                 trailing blank lines and trailing comment lines removed.
"""
import re
from pathlib import Path

LEAN = Path("/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9/lean")
DECL = re.compile(r"^(def|lemma|theorem|structure|abbrev)\s+([A-Za-z_][A-Za-z0-9_'.]*)")

def parse(path):
    lines = path.read_text().splitlines()
    blocks = []
    cur = None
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
        txt = "\n".join(body)
        i = txt.find(":=")
        stmt = txt if i < 0 else txt[:i]
        proof = "" if i < 0 else txt[i:]
        # strip trailing blank lines and trailing comment-only lines
        pl = proof.splitlines()
        while pl and (pl[-1].strip() == "" or pl[-1].lstrip().startswith("/-")
                      or pl[-1].lstrip().startswith("--")):
            pl.pop()
        out.setdefault(name, []).append((stmt.rstrip(), "\n".join(pl).rstrip()))
    return out

mono = parse(LEAN / "Sol_X2Sixth.lean")
mods = {}
for p in sorted((LEAN / "mod").glob("*.lean")):
    for k, v in parse(p).items():
        mods.setdefault(k, []).extend(v)

print("monolith declarations:", len(mono), " module declarations:", len(mods))
print("names only in monolith:", sorted(set(mono) - set(mods))[:10])
print("names only in modules :", sorted(set(mods) - set(mono))[:10])

stmt_diff, proof_diff, missing_proof = [], [], []
for k in sorted(set(mono) & set(mods)):
    ms = mono[k]; ds = mods[k]
    if len(ms) != len(ds):
        stmt_diff.append((k, "count %d vs %d" % (len(ms), len(ds)))); continue
    for (s1, p1), (s2, p2) in zip(sorted(ms), sorted(ds)):
        if s1 != s2:
            stmt_diff.append((k, s1[:120], s2[:120]))
        if p1 != p2:
            proof_diff.append((k, p1[:160], p2[:160]))
    if any(not p for _s, p in ms):
        missing_proof.append(k)

print()
print("STATEMENT differences:", len(stmt_diff))
for d in stmt_diff[:6]: print("   ", d)
print("PROOF-BODY differences:", len(proof_diff))
for d in proof_diff[:6]: print("   ", d[0]); print("      mono:", d[1]); print("      mod :", d[2])
print("declarations whose proof body is EMPTY in the monolith:", len(missing_proof), missing_proof[:10])

ok = not stmt_diff and not proof_diff and not missing_proof and set(mono) == set(mods)
print()
print("BODY-PROBE:", "PASS (every declaration carries a byte-identical statement AND proof body)" if ok else "FAIL")
