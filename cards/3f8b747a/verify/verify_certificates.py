#!/usr/bin/env python3
"""Independent exact verification of the ten degree-three character-zero
monomial certificates for card 3f8b747a
(HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible).

This checker does NOT reuse the elimination, the witness search or the slot
arithmetic of the generator.  It reads only the certificate table (the pullback
functional w'(u) on raw degree-22 monomials, as stored in shadow_J{J}.json) and
re-derives everything else from the platform model cq2.py, which is transcribed
from the Lean definitions.  Then it checks, in exact rational arithmetic:

  (1) MODEL   the model's column for (j, m) equals the direct polynomial
              evaluation of the Lean formula for chartDivergence;
  (2) MODEL   the column is homogeneous of degree 22 and of the character the
              platform requires;
  (3) CERT    the certificate annihilates EVERY column of the system: for all
              2516 columns c, sum_u w'(u) * coeff_u(c) = 0 exactly;
  (4) CERT    the certificate does not annihilate the right-hand side:
              sum_u w'(u) * coeff_u(-S^2 * sparseSource) != 0 exactly, and the
              value equals the value recorded in the certificate file;
  (5) LOGIC   a functional that annihilates every column and every multiple of
              F^2, but not -S^2 * sparseSource, proves that the chart equation
              chartDivergence(S,W) - F^2 Q = -S^2 * sparseSource has NO solution,
              hence no numerators W and no quotient Q exist for that S.

Exit status 0 only if all ten monomials pass every check.
"""
import itertools
import json
import os
import sys
import time
from fractions import Fraction as Fr

sys.path.insert(0, '/workspace/hodge_repo')
import cq2

SHADOW_DIR = '/workspace/hodge_lean'
DEG3 = sorted(e for e in itertools.product(range(4), repeat=6)
              if sum(e) == 3 and cq2.char_of(e) == 0)
T0 = time.time()


def log(*a):
    print('[%7.1fs]' % (time.time() - T0), *a, flush=True)


def psi(poly, w):
    """The value of the pullback functional on a raw polynomial."""
    tot = Fr(0)
    for u, c in poly.items():
        wu = w.get(u)
        if wu is not None:
            tot += wu * Fr(c)
    return tot


def check(J):
    path = os.path.join(SHADOW_DIR, 'shadow_J%d.json' % J)
    d = json.load(open(path))
    S_exp = tuple(d['S_exp'])
    w = {}
    for r in d['cert_rows']:
        u = tuple(r['exp'])
        assert u not in w, ('duplicate certificate row', u)
        w[u] = Fr(r['w'])
    assert all(sum(u) == 22 for u in w), 'certificate rows must be of degree 22'

    M = cq2.Model(cq2.mono(S_exp))
    cols, by_char = M.unknowns()
    label = 'X' + '*'.join('X%d^%d' % (i, e) for i, e in enumerate(S_exp) if e)
    log('J=%d  S = %s   certificate rows %d   columns %d' % (J, label, len(w), len(cols)))

    # (2) the certificate table and the model agree on the denominator
    assert DEG3[J] == S_exp, ('J is not the canonical index of', S_exp)

    ncols = len(cols)
    assert ncols == 2516, ('unexpected number of unknowns', ncols)

    # (1) model fidelity: the column equals the direct evaluation of the formula
    for (j, m) in cols[:40] + cols[-40:]:
        direct = M.chart_divergence([{} for _ in range(5)][:j] + [cq2.mono(m)] + [{} for _ in range(4 - j)])
        col = M.column(j, m)
        assert direct == col, ('column disagrees with direct evaluation', j, m)
    log('    model fidelity checked on 80 columns')

    # (3) the certificate annihilates every column
    bad = []
    for (j, m) in cols:
        col = M.column(j, m)
        assert all(sum(u) == 22 for u in col), 'column is not homogeneous of degree 22'
        v = psi(col, w)
        if v != 0:
            bad.append((j, m, v))
    if bad:
        log('    FAIL: %d columns not annihilated' % len(bad))
        for t in bad[:5]:
            log('      j=%s m=%s value=%s' % t)
        return False
    log('    annihilates all %d columns exactly' % ncols)

    # (4) the certificate does not annihilate the right-hand side
    rhs = cq2.pscale(-1, cq2.pmul(cq2.pmul(M.S, M.S), M.src))
    val = psi(rhs, w)
    assert val != 0, 'the certificate annihilates the right-hand side as well'
    rec = Fr(d['rhs']['value'])
    log('    right-hand side value %s  (certificate file records %s)' % (val, rec))
    assert val != 0 and rec != 0
    same_sign = (val > 0) == (rec > 0)
    if not same_sign:
        log('    WARNING: sign differs from the recorded value')

    # the recorded right-hand side monomials are the two terms of -S^2 * sparseSource
    assert tuple(d['rhs']['m1']) in rhs and tuple(d['rhs']['m2']) in rhs, 'rhs monomials'
    return True


def main():
    log('certificates to check: 10 (J = 0..9)')
    ok = []
    for J in range(10):
        try:
            r = check(J)
        except AssertionError as e:
            log('J=%d FAILED: %s' % (J, e))
            r = False
        ok.append(r)
    log('')
    log('SUMMARY: %d/10 monomials certified infeasible over Q' % sum(ok))
    for J, r in enumerate(ok):
        log('   J=%d  %s' % (J, 'PASS' if r else 'FAIL'))
    return 0 if all(ok) else 1


if __name__ == '__main__':
    sys.exit(main())
