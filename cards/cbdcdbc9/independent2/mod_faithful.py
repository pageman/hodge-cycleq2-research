#!/usr/bin/env python3
"""Independent check: does the modular packaging (lean/mod/*.lean) carry exactly
the same declarations as the monolithic lean/Sol_X2Sixth.lean?

Method (independent of the producer's package_modular.py):
  * parse each file into top-level declaration blocks (a block starts at a
    line that begins in column 0 with def/lemma/theorem/structure/abbrev/
    noncomputable/open/import and runs to the next such line);
  * key each block by the declared name;
  * compare the SETS of names and the statement text of every shared block
    between the monolith and the union of the modules.
Also compares the data tables (rows, expF, expS, expSrc) and the closing
constant by exact string match.
"""
import re, sys, json
from pathlib import Path

LEAN = Path("/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9/lean")
MONO = LEAN / "Sol_X2Sixth.lean"
MOD  = LEAN / "mod"
OUT  = Path("/workspace/_hxn_work/verifier_scratch/card2b")

DECL = re.compile(r"^(def|lemma|theorem|structure|abbrev)\s+([A-Za-z_][A-Za-z0-9_'.]*)")

def blocks(path):
    lines = path.read_text().splitlines()
    out = []
    cur = None
    for ln in lines:
        m = DECL.match(ln)
        if m:
            if cur: out.append(cur)
            cur = [m.group(1), m.group(2), ln]
        elif cur is not None:
            cur.append(ln)
    if cur: out.append(cur)
    return out

def stmt(block):
    """the declaration line + everything up to the ':=' that starts the proof"""
    txt = "\n".join(block[2:])
    i = txt.find(":=")
    return txt if i < 0 else txt[:i]

res = {}
mono = blocks(MONO)
mono_names = {}
for b in mono:
    mono_names.setdefault(b[1], []).append(b)
mods = sorted(MOD.glob("*.lean"))
mod_names = {}
per_mod = {}
for p in mods:
    bl = blocks(p)
    per_mod[p.name] = [b[1] for b in bl]
    for b in bl:
        mod_names.setdefault(b[1], []).append((p.name, b))

print("monolith declarations:", len(mono), " modules:", {k: len(v) for k, v in per_mod.items()})
only_mono = sorted(set(mono_names) - set(mod_names))
only_mod  = sorted(set(mod_names) - set(mono_names))
both = sorted(set(mono_names) & set(mod_names))
print("names in monolith only:", len(only_mono), only_mono[:20])
print("names in modules only  :", len(only_mod), only_mod[:20])
print("names in both          :", len(both))

# statement text equality for the shared names
diffs = []
for nm in both:
    ms = [stmt(b) for b in mono_names[nm]]
    ds = [stmt(b) for _, b in mod_names[nm]]
    if sorted(ms) != sorted(ds):
        diffs.append((nm, ms[:1], ds[:1]))
print("shared names with DIFFERENT statement text:", len(diffs))
for d in diffs[:5]:
    print("  ", d[0]); print("    mono:", d[1][0][:300]); print("    mod :", d[2][0][:300])

# duplicates
dup_mod = {k: [x[0] for x in v] for k, v in mod_names.items() if len(v) > 1}
print("names declared in MORE THAN ONE module:", len(dup_mod), list(dup_mod.items())[:5])
dup_mono = {k: len(v) for k, v in mono_names.items() if len(v) > 1}
print("names declared more than once in the monolith:", len(dup_mono), list(dup_mono.items())[:5])

# the data tables and the closing constant, by exact string presence
mtext = MONO.read_text()
def grab(pat):
    m = re.search(pat, mtext, re.S)
    return m.group(0) if m else None

targets = {
  "rows-table": r"def rows\s*:.*?\n\n",
  "expF": r"def expF.*?\n\n",
  "expS": r"def expS.*?\n\n",
  "expSrc": r"def expSrc.*?\n\n",
  "closing-constant": r"-9060649230902778803412472624834853305829578527118920612028148953366645546036994465986724434174757462789849864519217315840000",
}
for key, pat in targets.items():
    s = grab(pat)
    if s is None:
        print("  %-18s NOT FOUND in monolith" % key); continue
    where = [p.name for p in mods if s in p.read_text()]
    print("  %-18s found in modules: %s" % (key, where if where else "NONE"))

# degree-28 doc comments
print()
print("occurrences of 'degree 22' in monolith:", mtext.count("degree 22"),
      " 'degree 28':", mtext.count("degree 28"))
for p in mods:
    t = p.read_text()
    if "degree 22" in t or "degree 28" in t:
        print("   %-28s degree22=%d degree28=%d" % (p.name, t.count("degree 22"), t.count("degree 28")))

res["only_mono"] = only_mono
res["only_mod"] = only_mod
res["n_shared"] = len(both)
res["stmt_diffs"] = [d[0] for d in diffs]
res["dup_mod"] = dup_mod
res["dup_mono"] = dup_mono
(OUT / "mod_faithful.json").write_text(json.dumps(res, indent=2))
ok = (not only_mono) and (not only_mod) and (not diffs) and (not dup_mod)
print()
print("MOD-FAITHFUL:", "PASS" if ok else "FAIL")
