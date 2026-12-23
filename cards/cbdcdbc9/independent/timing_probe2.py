import time, importlib.util, json
from fractions import Fraction as Fr
spec = importlib.util.spec_from_file_location('v','verifier_card2.py')
V = importlib.util.module_from_spec(spec)
try: spec.loader.exec_module(V)
except SystemExit: pass
t0=time.time()
L = V.LeanChart(V.S_X2_6)
cols, per, byc = V.unknowns13()
print('setup %.1fs, %d columns' % (time.time()-t0, len(cols)), flush=True)
F2m = V.pmul(V.pscale(Fr(2), L.F), V.pscale(Fr(2), L.F))
red = V.make_reducer(F2m)
t0=time.time()
for k in range(200):
    j,m = cols[k]
    r = red(L.column(j,m))
    if k % 50 == 0:
        print('  col %d  %.1fs  nnz=%d' % (k, time.time()-t0, len(r)), flush=True)
print('200 reductions in %.1fs -> projected 7143: %.0fs' % (time.time()-t0, (time.time()-t0)/200*7143), flush=True)
