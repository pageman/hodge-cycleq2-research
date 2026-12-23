import time, importlib.util
from fractions import Fraction as Fr
spec = importlib.util.spec_from_file_location('v','verifier_card2.py')
V = importlib.util.module_from_spec(spec)
try: spec.loader.exec_module(V)
except SystemExit: pass
L = V.LeanChart(V.S_X2_6)
cols, per, byc = V.unknowns13()
F2m = V.pmul(V.pscale(Fr(2), L.F), V.pscale(Fr(2), L.F))
red = V.make_reducer(F2m)
times = []
t00 = time.time()
for k,(j,m) in enumerate(cols):
    t0=time.time()
    r = red(L.column(j,m))
    times.append((time.time()-t0, k, len(r)))
print('total %.1fs' % (time.time()-t00), flush=True)
times.sort(reverse=True)
print('slowest 8:', [(round(t,3),k,n) for t,k,n in times[:8]], flush=True)
print('median %.4fs, sum of slowests %.1fs' % (times[len(times)//2][0], sum(t for t,_,_ in times[:50])), flush=True)
# also the all-character annihilation test
w = {}
import json
cert = json.loads(open('/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9/elimination/certificate.json').read())
den = Fr(cert['denominator'])
for i in range(len(cert['rows'])):
    e, v = cert['rows'][str(i)]
    w[tuple(int(x) for x in e)] = Fr(int(v))/den
t0=time.time(); bad=0; tot=0
for m in V.compositions(13, 6):
    for j in range(5):
        tot+=1
        if V.psi_of(L.column(j,m), w) != 0: bad += 1
print('ALL degree-13 columns (any character): %d of %d not annihilated  (%.0fs)'
      % (bad, tot, time.time()-t0), flush=True)
