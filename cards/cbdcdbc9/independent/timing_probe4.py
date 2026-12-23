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
t0=time.time(); worst=[]
for k,(j,m) in enumerate(cols):
    t1=time.time(); r = red(L.column(j,m)); worst.append((time.time()-t1,k,len(r)))
    if k % 1000 == 0: print('  col %d  %.1fs' % (k, time.time()-t0), flush=True)
print('ALL 7143 reductions in %.1fs' % (time.time()-t0), flush=True)
worst.sort(reverse=True); print('slowest:', [(round(t,3),k,n) for t,k,n in worst[:5]], flush=True)
print('max nnz of a reduced column:', max(n for _,_,n in worst), flush=True)
