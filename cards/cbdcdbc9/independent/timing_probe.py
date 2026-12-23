import time, importlib.util, sys
from fractions import Fraction as Fr
from itertools import product
sys.path.insert(0,'/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9/model')
import cq2
DEG=13
class M13(cq2.Model):
    def unknowns(self):
        by={}
        for m in product(range(DEG+1),repeat=6):
            if sum(m)==DEG: by.setdefault(cq2.char_of(m),[]).append(m)
        cols=[]
        for j in range(5):
            for m in by.get(cq2.numerator_character(j),[]): cols.append((j,m))
        return cols, by
M = M13({(0,0,6,0,0,0): Fr(1)})
cols,_ = M.unknowns()
print('degree-13 columns:', len(cols), flush=True)
j,m = cols[0]
t0=time.time(); col = M.column(j,m); t1=time.time()
print('column build %.2fs, %d monomials' % (t1-t0, len(col)), flush=True)
t0=time.time(); red = M.red2(col); t1=time.time()
print('PRODUCER reducer (degree 13): %.2fs -> %d monomials' % (t1-t0, len(red)), flush=True)
spec = importlib.util.spec_from_file_location('v','verifier_card2.py')
V = importlib.util.module_from_spec(spec)
try: spec.loader.exec_module(V)
except SystemExit: pass
L = V.LeanChart(V.S_X2_6)
mycol = L.column(j,m)
F2m = V.pmul(V.pscale(Fr(2), L.F), V.pscale(Fr(2), L.F))
red2 = V.make_reducer(F2m)
t0=time.time(); myred = red2(mycol); t1=time.time()
print('MY reducer (degree 13): %.2fs -> %d monomials' % (t1-t0, len(myred)), flush=True)
print('same normal form?', myred==dict(red), flush=True)
print('first 3 mine:', list(myred.items())[:3], flush=True)
print('first 3 prod:', list(red.items())[:3], flush=True)
