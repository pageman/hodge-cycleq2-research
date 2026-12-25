#!/usr/bin/env python3
"""Hunt for a Farkas certificate of card 88303bcf with a sparse support.

The certificate is a left null vector y of the reduced chart system over Q with
y . b != 0.  If the support of y consists of one right-hand-side row t and
rows on which the right-hand side vanishes, then

    y = e_t - sum(delta_i e_{z_i}),   y . A = 0,   y . b = b_t != 0,

because every z_i carries b = 0: the pairing cannot be cancelled by the
corrections.  So the task is to express row_t in the span of the right-hand-
side-free rows, with as few of them as possible.

This script does that with a matching pursuit over the reals: at each step the
residual's largest column is the pivot, and the candidate row whose correlation
with the residual is largest is selected.  The reals are used only to CHOOSE
the support; the verdict is decided afterwards in exact rational arithmetic.

usage: hunt_float.py <target> [max_steps]
"""
import json, sys, time
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent


def main():
    t0 = time.time()
    target = int(sys.argv[1])
    LIMIT = int(sys.argv[2]) if len(sys.argv) > 2 else 2516
    d = json.loads((HERE / "system_f101.json").read_text())
    nrows, ncols = d["nrows"], d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    if target not in rhs:
        print("the target must carry a right-hand-side value")
        return 1
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(r, []).append((c, v))

    free = [r for r in range(nrows) if r not in rhs]
    print(f"target {target} (b = {rhs[target]}), free rows {len(free)}", flush=True)

    C = np.zeros((len(free), ncols), dtype=np.float64)
    for i, r in enumerate(free):
        for c, v in byrow.get(r, []):
            C[i, c] = v
    res = np.zeros(ncols, dtype=np.float64)
    for c, v in byrow.get(target, []):
        res[c] = v
    print(f"built ({time.time()-t0:.0f}s)", flush=True)

    selected = []
    for step in range(LIMIT):
        cols = np.nonzero(np.abs(res) > 1e-9)[0]
        if len(cols) == 0:
            print(f"  step {step}: the residual vanishes  ({time.time()-t0:.0f}s)",
                  flush=True)
            break
        c = int(cols[int(np.argmax(np.abs(res[cols])))])
        hit = np.nonzero(C[:, c])[0]
        if len(hit) == 0:
            print(f"  step {step}: no free row carries column {c}", flush=True)
            break
        # correlation with the residual, over the candidates that carry c
        corr = C[hit] @ res
        best = int(hit[int(np.argmax(np.abs(corr)))])
        r_best = int(free[best])
        f = res[c] / C[best, c]
        res = res - f * C[best]
        # eliminate the pivot column from every candidate
        fac = C[:, c] / C[best, c]
        C = C - fac[:, None] * C[best][None, :]
        C[best] = 0.0
        selected.append(r_best)
        if step % 100 == 0:
            print(f"  step {step}: pivot col {c}, row {r_best}, residual nnz "
                  f"{int((np.abs(res) > 1e-9).sum())}, |res| "
                  f"{np.abs(res).max():.3g}  ({time.time()-t0:.0f}s)", flush=True)
    else:
        print(f"  step limit reached with residual nnz "
              f"{int((np.abs(res) > 1e-9).sum())}", flush=True)

    nnz = int((np.abs(res) > 1e-6 * max(1.0, np.abs(res).max())).sum())
    print(f"phase 1: {len(selected)} rows selected, residual nnz {nnz} "
          f"({time.time()-t0:.0f}s)", flush=True)
    out = {"target": target, "b": rhs[target], "selected": selected,
           "residual_nnz": nnz, "seconds": round(time.time() - t0, 1)}
    (HERE / ("float_hunt_%d.json" % target)).write_text(json.dumps(out, indent=1))
    print(f"wrote float_hunt_{target}.json", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
