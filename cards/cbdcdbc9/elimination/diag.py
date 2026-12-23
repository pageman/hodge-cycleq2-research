#!/usr/bin/env python3
"""Diagnostic: why do the two mod-p solutions differ?"""
import json
HERE = "/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9/elimination/"
P = 101
d = json.load(open(HERE + "system_f101.json"))
ncols = d["ncols"]
byrow = {}
for r, c, v in d["entries"]:
    byrow.setdefault(r, []).append((c, v))
tgt = [0] * ncols
for c, v in byrow.get(4885, []):
    tgt[c] = v % P
sel = json.load(open(HERE + "selected_rows.json"))["selected"]
k = len(sel)
G = [[0] * ncols for _ in range(k)]
for i, r in enumerate(sel):
    for c, v in byrow.get(r, []):
        G[i][c] = v % P

H = [[G[i][e] for i in range(k)] + [tgt[e]] for e in range(ncols)]
eqperm = list(range(ncols))
rank = 0
piv = []
for c in range(k):
    nz = [r for r in range(rank, ncols) if H[r][c]]
    if not nz:
        continue
    r = nz[0]
    H[rank], H[r] = H[r], H[rank]
    eqperm[rank], eqperm[r] = eqperm[r], eqperm[rank]
    inv = pow(H[rank][c] % P, P - 2, P)
    H[rank] = [(x * inv) % P for x in H[rank]]
    for r in range(rank + 1, ncols):
        f = H[r][c]
        if f:
            H[r] = [(x - f * y) % P for x, y in zip(H[r], H[rank])]
    piv.append(c)
    rank += 1
    if rank == k:
        break
print("rank", rank, " free variables:", [c for c in range(k) if c not in piv][:10])

beta = [0] * k
for i in range(rank - 1, -1, -1):
    c = piv[i]
    acc = H[i][k]
    for j in range(i + 1, rank):
        acc -= H[i][piv[j]] * beta[piv[j]]
    beta[c] = (acc * pow(H[i][c] % P, P - 2, P)) % P

# the residual of the echelon solution on the ECHELON pivot rows
r1 = [ (sum(H[i][j] * beta[j] for j in range(k)) - H[i][k]) % P for i in range(rank) ]
print("echelon solution: residual on the echelon pivot rows:", sum(1 for x in r1 if x))

# the residual of the same solution on the ORIGINAL pivot equations
r2 = []
for i in range(rank):
    e = eqperm[i]
    s = sum(G[j][e] * beta[j] for j in range(k))
    r2.append((s - tgt[e]) % P)
print("echelon solution: residual on the original pivot equations:", sum(1 for x in r2 if x))

# now the square system built from the original pivot equations
M = [[G[piv[i]][eqperm[j]] for i in range(rank)] for j in range(rank)]
rhsv = [tgt[eqperm[j]] for j in range(rank)]
M2 = [row[:] for row in M]
r2v = rhsv[:]
for i in range(rank):
    nz = [r for r in range(i, rank) if M2[r][i] % P]
    if not nz:
        print("square singular at col", i)
        break
    rr = nz[0]
    if rr != i:
        M2[i], M2[rr] = M2[rr], M2[i]
        r2v[i], r2v[rr] = r2v[rr], r2v[i]
    inv = pow(M2[i][i] % P, P - 2, P)
    M2[i] = [(x * inv) % P for x in M2[i]]
    for rr in range(i + 1, rank):
        f = M2[rr][i]
        if f:
            M2[rr] = [(x - f * y) % P for x, y in zip(M2[rr], M2[i])]
b2 = [0] * k
for i in range(rank - 1, -1, -1):
    acc = r2v[i]
    for j in range(i + 1, rank):
        acc -= M2[i][j] * b2[piv[j]]
    b2[piv[i]] = (acc * pow(M2[i][i] % P, P - 2, P)) % P
print("square solution: residual on the square system rows:", sum(
    1 for i in range(rank)
    if (sum(M2[i][j] * b2[piv[j]] for j in range(i, rank)) - r2v[i]) % P))
print("square solution: residual on the original pivot equations:", sum(
    1 for i in range(rank)
    if (sum(G[j][eqperm[i]] * b2[j] for j in range(k)) - tgt[eqperm[i]]) % P))
print("solutions agree:", all(b2[i] == beta[i] for i in range(k)))
print("residual of the square solution on ALL equations:", sum(
    1 for e in range(ncols)
    if (sum(G[j][e] * b2[j] for j in range(k)) - tgt[e]) % P))
