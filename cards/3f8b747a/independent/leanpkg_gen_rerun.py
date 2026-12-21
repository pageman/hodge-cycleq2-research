#!/usr/bin/env python3
"""Lean-side data for the 54e36c9a packaging (the X_2^3 separating functional).

Everything is taken from the platform model in _psi_check.py (exact F, N, S, src).
Emits: certRowsP, hExp, h2Exp0..4, cExp0..4, f2Exp, inhExp, slotsJ0..4, slotsF2.
Every slot total must be 0; that is the whole content of the certificate.
"""
from fractions import Fraction as Fr
import json, sys

exec(open('/workspace/hodge_lean/_psi_check.py').read().split("rows = json.load")[0])

# F, N, S, src, dS, Fj, Nj, N2, F2, Pj come from _psi_check.py (exact platform model).
items = lambda p: sorted((m, Fr(c)) for m, c in p.items())
assert len(items(F)) == 9, items(F)
assert items(N) == [((0, 0, 3, 1, 0, 1), Fr(1, 2)), ((2, 1, 0, 1, 1, 0), Fr(3, 2)),
                        ((5, 0, 0, 0, 0, 0), Fr(6, 1))], mon_items(N)

tab = json.load(open('/workspace/hodge_repo/cq2_x2cube_psi_raw.json'))['psi_rows']
T = [(tuple(r['exp']), Fr(r['w'])) for r in tab]
for m, w in T:
    assert w.denominator == 1, (m, w)
    assert sum(m) == 22, (m, sum(m))
print('certificate rows:', len(T), ' all integer weights, all degree 22')

SCALE = 4

H = pmul(pmul(N, N), S)
H2 = [pscale(-1, pmul(pmul(N, S), Fj[j])) for j in range(5)]
Cj = [Pj(j) for j in range(5)]
F2 = pmul(F, F)
INH = pscale(-1, pmul(pmul(S, S), src))

def slot_of(m, beta, shift_idx):
    d = [m[i] - beta[i] for i in range(6)]
    if any(x < 0 for x in d):
        return None
    if shift_idx is not None:
        d[shift_idx] += 1
    return tuple(d)

def build(j):
    out = []
    for m, w in T:
        for beta, hb in items(H):
            s = slot_of(m, beta, j + 1)
            if s is None: continue
            out.append((s, w * hb * s[j + 1] * SCALE))
        for beta, hb in items(H2[j]):
            s = slot_of(m, beta, 0)
            if s is None: continue
            out.append((s, w * hb * s[0] * SCALE))
        for beta, cb in items(Cj[j]):
            s = slot_of(m, beta, None)
            if s is None: continue
            out.append((s, w * cb * SCALE))
    return out

def build_f2():
    out = []
    for m, w in T:
        for beta, hb in items(F2):
            s = slot_of(m, beta, None)
            if s is None: continue
            out.append((s, w * hb * SCALE))
    return out

def slot_sums(terms):
    d = {}
    for s, v in terms:
        d[s] = d.get(s, Fr(0)) + v
    return d

chart = {}
for j in range(5):
    t = build(j)
    ss = slot_sums(t)
    bad = {s: v for s, v in ss.items() if v != 0}
    chart[j] = t
    print('j=%d terms=%d slots=%d nonzero=%d' % (j, len(t), len(ss), len(bad)))
    if bad:
        print('  BAD', list(bad.items())[:5]); sys.exit(1)

t2 = build_f2()
ss2 = slot_sums(t2)
bad2 = {s: v for s, v in ss2.items() if v != 0}
print('F^2 terms=%d slots=%d nonzero=%d' % (len(t2), len(ss2), len(bad2)))
if bad2:
    print('  BAD', list(bad2.items())[:5]); sys.exit(1)

psi_inh = Fr(0)
for m, w in T:
    for mm, cc in items(INH):
        if mm == m:
            psi_inh += w * cc
print('Psi(gradedInhomogeneous X2^3) =', psi_inh)
assert psi_inh == Fr(225921215321919936), psi_inh

def emit_list(name, p, scale=1):
    rows = items(p)
    assert all((c*scale).denominator == 1 for _, c in rows), (name, [c for _, c in rows if (c*scale).denominator != 1][:3])
    out = ['def %s : List (S6 * Int) := [' % name]
    for m, c in rows:
        out.append('    ((S6.mk %d %d %d %d %d %d), %d),' % (m + (int(c * scale),)))
    out.append('  ]')
    return '\n'.join(out)

def emit_slots(name, slots):
    out = ['def %s : List S6 := [' % name]
    for s in slots:
        out.append('    (S6.mk %d %d %d %d %d %d),' % s)
    out.append('  ]')
    return '\n'.join(out)

lines = []
lines.append(emit_list('certRowsP', {m: w for m, w in T}))
lines.append(emit_list('hExp', H, SCALE))
for j in range(5):
    lines.append(emit_list('h2Exp%d' % j, H2[j], SCALE))
for j in range(5):
    lines.append(emit_list('cExp%d' % j, Cj[j], SCALE))
lines.append(emit_list('f2Exp', F2, SCALE))
lines.append(emit_list('inhExp', INH, SCALE))
for j in range(5):
    lines.append(emit_slots('slotsJ%d' % j, sorted(slot_sums(chart[j]).keys())))
lines.append(emit_slots('slotsF2', sorted(ss2.keys())))
open('/workspace/_hxn_work/worktrees/3f8b747a/independent_check/_leanpkg_data_rerun.lean', 'w').write('\n'.join(lines) + '\n')
print('wrote _leanpkg_data.lean')
print('monomial counts: H=%d H2=%s C=%s F2=%d INH=%d' %
      (len(items(H)), [len(items(H2[j])) for j in range(5)],
       [len(items(Cj[j])) for j in range(5)], len(items(F2)), len(items(INH))))
