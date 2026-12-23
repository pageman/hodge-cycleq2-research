#!/usr/bin/env python3
"""Debug: two ways of solving the mod-p system, compared."""
import json, time
import numpy as np

P = 101
HERE = "/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9/elimination/"
t0 = time.time()
d = json.load(open(HERE + "system_f101.json"))
nrows, ncols = d["nrows"], d["ncols"]
ent = np.array(d["entries"], dtype=np.int64)
byrow = {}
for r, c, v in d["entries"]:
    byrow.setdefault(r, []).append((c, v))
tgt = [0] * ncols
for c, v in byrow.get(4885, []):
    tgt[c] = v % P

cand = [r for r in range(nrows) if r != 4885]
r2c = np.full(nrows, -1, dtype=np.int64)
for i, r in enumerate(cand):
    r2c[r] = i
ce = ent[ent[:, 0] != 4885]
C = np.zeros((len(cand), ncols), dtype=np.int32)
C[r2c[ce[:, 0]], ce[:, 1]] = (ce[:, 2] % P).astype(np.int32)
res = np.array(tgt, dtype=np.int64)
selected = []
for step in range(600):
    cols = np.nonzero(res)[0]
    if len(cols) == 0:
        break
    c = int(cols[0])
    hit = np.nonzero(C[:, c])[0]
    if len(hit) == 0:
        break
    nzmask = res != 0
    scores = np.zeros(len(cand), dtype=np.int64)
    sub = C[hit][:, nzmask]
    scores[hit] = (sub != 0).sum(axis=1)
    best = int(hit[int(np.argmax(scores[hit]))])
    inv = pow(int(C[best, c]), P - 2, P)
    f = int(res[c]) * inv % P
    res = (res - f * C[best].astype(np.int64)) % P
    fac = C[:, c].astype(np.int64) * inv % P
    nzr = np.nonzero(fac)[0]
    upd = (C[nzr].astype(np.int64) - fac[nzr][:, None] * C[best].astype(np.int64)[None, :]) % P
    C[nzr] = upd.astype(np.int32)
    C[best] = 0
    selected.append(int(cand[best]))
print("greedy: %d rows, residual nnz %d, %.0fs" % (len(selected), int((res != 0).sum()), time.time() - t0))
json.dump({"selected": selected}, open(HERE + "selected_rows.json", "w"))

k = len(selected)
G = [[0] * ncols for _ in range(k)]
for i, r in enumerate(selected):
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
print("rank", rank, " rhs below rank nonzero:", sum(1 for r in range(rank, ncols) if H[r][k]))

beta = [0] * k
for i in range(rank - 1, -1, -1):
    c = piv[i]
    acc = H[i][k]
    for j in range(i + 1, rank):
        acc -= H[i][piv[j]] * beta[piv[j]]
    beta[c] = (acc * pow(H[i][c] % P, P - 2, P)) % P
bad = sum(1 for e in range(ncols) if sum(G[i][e] * beta[i] for i in range(k)) % P != tgt[e] % P)
print("echelon back-substitution residual failures:", bad)

M = [[G[piv[i]][eqperm[j]] for i in range(rank)] for j in range(rank)]
rhsv = [tgt[eqperm[j]] for j in range(rank)]
M2 = [row[:] for row in M]
r2 = rhsv[:]
for i in range(rank):
    nz = [r for r in range(i, rank) if M2[r][i] % P]
    if not nz:
        print("square singular at col", i)
        break
    r = nz[0]
    if r != i:
        M2[i], M2[r] = M2[r], M2[i]
        r2[i], r2[r] = r2[r], r2[i]
    inv = pow(M2[i][i] % P, P - 2, P)
    M2[i] = [(x * inv) % P for x in M2[i]]
    for r in range(i + 1, rank):
        f = M2[r][i]
        if f:
            M2[r] = [(x - f * y) % P for x, y in zip(M2[r], M2[i])]
b2 = [0] * k
for i in range(rank - 1, -1, -1):
    acc = r2[i]
    for j in range(i + 1, rank):
        acc -= M2[i][j] * b2[piv[j]]
    b2[piv[i]] = (acc * pow(M2[i][i] % P, P - 2, P)) % P
bad2 = sum(1 for e in range(ncols) if sum(G[i][e] * b2[i] for i in range(k)) % P != tgt[e] % P)
print("square-system residual failures:", bad2)
print("solutions agree:", all(b2[i] == beta[i] for i in range(k)))
