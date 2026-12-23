#!/usr/bin/env python3
"""Re-derive the certificate of card 2 (S = X2^6) from the campaign's model.

The card's prior work claims an exact full-system certificate: A of size
15424 x 7143 with 224848 nonzero integer entries and common denominator 4,
b = NF_{F^2}(X2^12 * 4 * sparseSource) with two monomials, "rank over F101
equal to the column count", and "b outside the image with witness row 7144".

Two of those claims are false, and this script rebuilds the system so that
they can be measured: the rank of A over F101 (and over F7 and F13) is 5005,
not the column count 7143, and b is indeed outside the image - the witness
rows are the ones listed in rank_f101.json / rank_f7.json / rank_f13.json.
There is no "witness row 7144"; the right-hand side lives in rows 4885 and
4888, and row 4885 (the one carrying the value -144) is the row the exact
rational certificate uses.

This script rebuilds the system from the model (cards/cbdcdbc9/model/cq2.py,
the campaign's exact transcription of the platform's definitions) and writes
the sparse matrix over F101 to cards/cbdcdbc9/elimination/.  The rank and the
witness are computed by rank_f101.py.
"""
import json
import sys
import time
from fractions import Fraction as Fr
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "model"))
import cq2  # noqa: E402

NVAR = cq2.NVAR
DEG = 13                      # the degree of the numerators W_j for this card


class Model13(cq2.Model):
    """The campaign's model with the degree-13 numerators of this card."""

    def unknowns(self):
        d13 = [e for e in product(range(DEG + 1), repeat=NVAR) if sum(e) == DEG]
        by_char = {}
        for m in d13:
            by_char.setdefault(cq2.char_of(m), []).append(m)
        cols = []
        for j in range(5):
            for m in by_char.get(cq2.numerator_character(j), []):
                cols.append((j, m))
        return cols, by_char


def main():
    t0 = time.time()
    S = {(0, 0, 6, 0, 0, 0): Fr(1)}          # S = X2^6
    model = Model13(S)
    cols, by_char = model.unknowns()
    print(f"columns: {len(cols)}  (per slot {[len(by_char[cq2.numerator_character(j)]) for j in range(5)]})")
    red = model.red2                            # reduction modulo F^2

    rows = {}                                   # monomial -> row index
    entries = []                                # (row, col, value over F101)
    nonzero = 0
    for ci, (j, m) in enumerate(cols):
        col = red(model.column(j, m))
        for mon, val in col.items():
            if not val:
                continue
            r = rows.get(mon)
            if r is None:
                r = len(rows)
                rows[mon] = r
            # every coefficient carries the denominator 4 (the monic F^2)
            v = val * 4
            if v.denominator != 1:
                raise SystemExit(f"coefficient {val} is not a multiple of 1/4")
            entries.append((r, ci, int(v.numerator)))
            nonzero += 1
        if ci % 500 == 0:
            print(f"  column {ci}/{len(cols)}  rows {len(rows)}  nonzeros {nonzero}"
                  f"  {time.time()-t0:.0f}s", flush=True)

    rhs = red(cq2.pmul(cq2.pmul(model.S, model.S), model.src))
    rhs_terms = sorted((mon, val) for mon, val in rhs.items() if val)
    for mon, val in rhs_terms:
        r = rows.get(mon)
        if r is None:
            r = len(rows)
            rows[mon] = r

    print(f"rows: {len(rows)}   nonzero entries: {nonzero}")
    print(f"rhs monomials: {len(rhs_terms)}")
    for mon, val in rhs_terms:
        print(f"  {mon}  {val}")

    out = HERE / "system_f101.json"
    out.write_text(json.dumps({
        "nrows": len(rows), "ncols": len(cols), "nonzeros": nonzero,
        "denominator": 4, "modulus": 101,
        "rows": [" ".join(str(x) for x in mon) for mon, _ in
                 sorted(rows.items(), key=lambda kv: kv[1])],
        "entries": [[r, c, v] for r, c, v in entries],
        "rhs": [[rows[mon], int((val * 4).numerator)] for mon, val in rhs_terms],
    }))
    print(f"wrote {out}  ({time.time()-t0:.0f}s)")


if __name__ == "__main__":
    main()
