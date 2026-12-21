#!/usr/bin/env python3
"""Cross-check the two transcriptions of the platform model, and re-verify the
ten monomial certificates in the transcription that feeds the Lean side.

Transcription A: /workspace/hodge_repo/cq2.py      (the certificate machinery)
Transcription B: /workspace/hodge_lean/_psi_model_J.py (the Lean data pipeline)

They are independent transcriptions of the same Lean definitions, written
separately, and they scale differently: A uses Fint = 2F and src_int = 4*src, so
every chart column of A is 4 times the corresponding column of B.

Checks, for each of the ten monomials J = 0..9, in exact rational arithmetic:
  (1) AGREEMENT  every one of the 2516 columns agrees: A.column(j,m) = 4 * B.column(j,m)
  (2) CERTIFICATE in transcription B: the certificate table of shadow_J{J}.json
      annihilates every column of B exactly, and does not annihilate -S^2*src
"""
import importlib
import itertools
import json
import os
import sys
import time
from fractions import Fraction as Fr

sys.path.insert(0, '/workspace/hodge_repo')
sys.path.insert(0, '/workspace/hodge_lean')
import cq2

T0 = time.time()
DEG3 = sorted(e for e in itertools.product(range(4), repeat=6)
              if sum(e) == 3 and cq2.char_of(e) == 0)


def log(*a):
    print('[%7.1fs]' % (time.time() - T0), *a, flush=True)


def load_model_B(S_exp):
    os.environ['CYCLEQ2_S_EXP'] = ','.join(str(x) for x in S_exp)
    import _psi_model_J
    importlib.reload(_psi_model_J)
    return _psi_model_J


def check(J):
    d = json.load(open('/workspace/hodge_lean/shadow_J%d.json' % J))
    S_exp = tuple(d['S_exp'])
    w = {tuple(r['exp']): Fr(r['w']) for r in d['cert_rows']}
    A = cq2.Model(cq2.mono(S_exp))
    B = load_model_B(S_exp)
    cols, by_char = A.unknowns()

    # (1) the two transcriptions agree
    for (j, m) in cols:
        ca = A.column(j, m)
        W = [dict() for _ in range(5)]
        W[j] = cq2.mono(m)
        cb = B.chart_divergence(W)
        cb4 = dict((k, 4 * v) for k, v in cb.items())
        assert ca == cb4, ('transcriptions disagree', J, j, m,
                           sorted(set(ca.items()) ^ set(cb4.items()))[:4])
    log('    transcriptions agree on all %d columns' % len(cols))

    # (2) the certificate in transcription B
    def psi(poly):
        tot = Fr(0)
        for u, c in poly.items():
            wu = w.get(u)
            if wu is not None:
                tot += wu * c
        return tot

    for (j, m) in cols:
        W = [dict() for _ in range(5)]
        W[j] = cq2.mono(m)
        v = psi(B.chart_divergence(W))
        assert v == 0, ('column not annihilated in transcription B', J, j, m, v)
    ginhom = B.pscale(-1, B.pmul(B.pmul(B.S, B.S), B.src))
    val = psi(ginhom)
    assert val != 0, 'the certificate annihilates the inhomogeneous term too'
    rec = Fr(d['rhs']['value'])
    log('    certificate annihilates every column; inhomogeneous value %s (file records %s, model scale 4)'
        % (val, rec))
    return True


def main():
    ok = []
    for J in range(10):
        try:
            ok.append(check(J))
        except AssertionError as e:
            log('J=%d FAILED: %s' % (J, e))
            ok.append(False)
    log('SUMMARY: %d/10 monomials pass the cross-check' % sum(ok))
    return 0 if all(ok) else 1


if __name__ == '__main__':
    sys.exit(main())
