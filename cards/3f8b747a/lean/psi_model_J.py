
from fractions import Fraction as Fr
from itertools import product
import json
import os, random

NVAR = 6
def padd(a,b):
    out = dict(a)
    for k,v in b.items(): out[k] = out.get(k,0)+v
    return {k:v for k,v in out.items() if v}
def psub(a,b): return padd(a, {k:-v for k,v in b.items()})
def pscale(c,p): return {k:c*v for k,v in p.items()}
def pmul(a,b):
    out={}
    for m,c in a.items():
        for n,d in b.items():
            k=tuple(x+y for x,y in zip(m,n)); out[k]=out.get(k,0)+c*d
    return {k:v for k,v in out.items() if v}
def pderiv(p,i):
    out={}
    for m,c in p.items():
        if m[i]==0: continue
        mm=list(m); mm[i]-=1; mm=tuple(mm)
        out[mm]=out.get(mm,0)+c*m[i]
    return {k:v for k,v in out.items() if v}
def mono(pw,c=1): return {tuple(pw):c}

F = {}
for j in range(6): F = padd(F, mono([6 if i==j else 0 for i in range(6)]))
F = padd(F, mono([3,1,0,1,1,0], Fr(1,2)))
F = padd(F, mono([1,0,3,1,0,1], Fr(1,2)))
F = padd(F, mono([0,3,1,0,1,1], Fr(1,2)))
src = {(6,2,3,2,2,1): Fr(-9), (1,2,6,3,2,2): Fr(1,2)}
_S_EXP = tuple(int(x) for x in os.environ.get('CYCLEQ2_S_EXP', '0,0,3,0,0,0').split(','))
S = mono(_S_EXP)
N = pderiv(F,0); d0N = pderiv(N,0)
dS = [pderiv(S,i) for i in range(6)]
Fj = [pderiv(F,j+1) for j in range(5)]
Nj = [pderiv(N,j+1) for j in range(5)]
N2 = pmul(N,N); F2 = pmul(F,F)

def Pj(j):
    P = pmul(pmul(Fj[j], S), d0N)
    P = padd(P, pmul(pmul(Fj[j], N), dS[0]))
    P = psub(P, pmul(pmul(N,S), Nj[j]))
    P = psub(P, pmul(N2, dS[j+1]))
    return P

def chart_divergence(W):
    out={}
    for j in range(5):
        out = padd(out, pmul(N2, pmul(S, pderiv(W[j], j+1))))
        out = psub(out, pmul(pmul(pmul(N,S), Fj[j]), pderiv(W[j],0)))
        out = padd(out, pmul(Pj(j), W[j]))
    return out

