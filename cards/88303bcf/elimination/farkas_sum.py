#!/usr/bin/env python3
"""A sparse Farkas certificate for the sum instance's reduced chart system.

The system is the reduced chart system for S = S0 (the sum of the ten degree-3
character-zero monomials): 12745 rows (the monomials of degree 22 that survive
the reduction modulo F^2) and 2516 columns (the unknown coefficients of the
numerators W_0..W_4, of degree 10 in the characters numeratorCharacter j).  The
right-hand side is the reduction of S0^2 * sparseSource, with 122 non-zero rows.

A left null vector y of the system (y^T A = 0) with y . b != 0 is a Farkas
certificate of infeasibility of the inhomogeneous system over the field.

The certificate is built by expressing one right-hand-side row (the target) in
the span of a small set of other rows, by a greedy elimination over F101.  The
coefficients of that expression are TRACKED during the elimination (the
elimination is carried out on the rows of the system, so the coefficient
matrix of the selected rows is reduced in step with them).  Tracking them
directly is what card cbdcdbc9's script did NOT do: it re-derived them from a
square subsystem and got a vector that failed the check.

Everything is exact integer arithmetic modulo 101.
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
P = int(sys.argv[1]) if len(sys.argv) > 1 else 101
LIMIT = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
TARGET = int(sys.argv[3]) if len(sys.argv) > 3 else -1


def main():
    t0 = time.time()
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    ent = np.array(d["entries"], dtype=np.int64)
    rhs = np.zeros(nrows, dtype=np.int64)
    for r, v in d["rhs"]:
        rhs[r] = v % P
    print(f"A: {nrows} x {ncols}, {len(ent)} nonzeros, mod {P}", flush=True)
    nz_rhs = [int(i) for i in np.nonzero(rhs)[0]]
    target = nz_rhs[TARGET] if 0 <= TARGET < len(nz_rhs) else nz_rhs[0]
    print("target row:", target, "(a right-hand-side row)", flush=True)

    tgt = np.zeros(ncols, dtype=np.int64)
    m = ent[:, 0] == target
    tgt[ent[m, 1]] = ent[m, 2] % P

    cand_rows = [r for r in range(nrows) if r != target]
    row2c = np.full(nrows, -1, dtype=np.int64)
    for i, r in enumerate(cand_rows):
        row2c[r] = i
    ce = ent[ent[:, 0] != target]
    C = np.zeros((len(cand_rows), ncols), dtype=np.int32)
    C[row2c[ce[:, 0]], ce[:, 1]] = (ce[:, 2] % P).astype(np.int32)
    # CC[i] = the coefficients of the ORIGINAL rows in the current C[i]
    CC = np.eye(len(cand_rows), dtype=np.int32)
    res = tgt.copy()
    print(f"candidates {len(cand_rows)} rows, built in {time.time()-t0:.0f}s", flush=True)

    selected = []
    used = []          # (candidate index, the factor f_res, the copy of CC[best])
    for step in range(LIMIT):
        cols = np.nonzero(res)[0]
        if len(cols) == 0:
            break
        c = int(cols[0])
        hit = np.nonzero(C[:, c])[0]
        if len(hit) == 0:
            print(f"step {step}: no candidate carries column {c}", flush=True)
            break
        nzmask = res != 0
        overlap = (C[hit][:, nzmask] != 0).sum(axis=1).astype(np.int64)
        nnz = (C[hit] != 0).sum(axis=1).astype(np.int64)
        score = nnz - 2 * overlap
        best = int(hit[int(np.argmin(score))])
        inv = pow(int(C[best, c]), P - 2, P)
        f_res = int(res[c]) * inv % P
        used.append((best, f_res, CC[best].copy()))
        res = (res - f_res * C[best].astype(np.int64)) % P
        fac = C[:, c].astype(np.int64) * inv % P
        nzr = np.nonzero(fac)[0]
        upd = (C[nzr].astype(np.int64) - fac[nzr][:, None] * C[best].astype(np.int64)[None, :]) % P
        CCu = (CC[nzr].astype(np.int64) - fac[nzr][:, None] * CC[best].astype(np.int64)[None, :]) % P
        C[nzr] = upd.astype(np.int32)
        CC[nzr] = CCu.astype(np.int32)
        C[best] = 0
        selected.append(int(cand_rows[best]))
        if step % 50 == 0:
            print(f"  step {step}: pivot col {c}, row {cand_rows[best]}, residual nnz "
                  f"{int((res != 0).sum())}  {time.time()-t0:.0f}s", flush=True)

    nnzres = int((res != 0).sum())
    print(f"phase 1: {len(selected)} rows selected, residual nnz {nnzres}  "
          f"{time.time()-t0:.0f}s", flush=True)
    if nnzres != 0:
        print("the target row is not in the span of the selection", flush=True)
        return 1

    # the relation:  tgt = sum_k f_k * C[best_k]  and each C[best_k] is a
    # combination of the original rows, given by the tracked CC[best_k]
    k = len(selected)
    # the coefficients are tracked over the candidate rows; only the selected
    # ones carry a non-zero entry
    gamma_c = np.zeros(len(cand_rows), dtype=np.int64)
    for (best, f_res, cc) in used:
        gamma_c = (gamma_c + f_res * cc.astype(np.int64)) % P
    gamma = np.array([int(gamma_c[best]) for (best, _f, _c) in used], dtype=np.int64)
    idx = {int(r): i for i, r in enumerate(selected)}

    # the certificate: y = e_target - sum_j gamma_j e_{selected[j]}
    y = {target: 1}
    for j, r in enumerate(selected):
        g = int(gamma[j])
        if g:
            y[int(r)] = (-g) % P

    # the relation must hold on EVERY column
    G = np.zeros((k, ncols), dtype=np.int32)
    for i, r in enumerate(selected):
        mm = ent[:, 0] == r
        G[i, ent[mm, 1]] = (ent[mm, 2] % P).astype(np.int32)
    b = tgt
    bad = 0
    first = []
    for c in range(ncols):
        s = 0
        for r, w in y.items():
            if r == target:
                continue
            v = int(G[idx[r]][c])
            if v:
                s = (s + w * v) % P
        if (s + int(b[c])) % P != 0:
            bad += 1
            if len(first) < 3:
                first.append((c, s, int(b[c])))
    val = sum(w * int(rhs[r]) for r, w in y.items()) % P
    print(f"support {len(y)}  relation failures: {bad}  y . b = {val}  "
          f"{time.time()-t0:.0f}s", flush=True)
    if first:
        print("first failures (column, sum, target entry):", first, flush=True)
    if bad:
        print("THE RELATION DOES NOT HOLD", flush=True)
        return 1

    out = {"modulus": P, "target_row": target, "support": sorted(y),
           "selected": selected,
           "y": {str(r): int(w) for r, w in sorted(y.items())},
           "y_dot_b": int(val), "steps": len(selected),
           "seconds": round(time.time() - t0, 1)}
    tag = "" if TARGET < 0 else "_t%d" % TARGET
    (HERE / f"sparse_null_f{P}{tag}.json").write_text(json.dumps(out, indent=1))
    (HERE / f"selected_rows{tag}.json").write_text(json.dumps(
        {"selected": sorted(int(r) for r in y if int(r) != target),
         "target": int(target), "modulus": P, "y_dot_b": int(val)}, indent=1))
    print(f"wrote {HERE / (f'sparse_null_f{P}{tag}.json')}  {time.time()-t0:.0f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
