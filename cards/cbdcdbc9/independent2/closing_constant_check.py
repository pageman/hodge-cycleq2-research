#!/usr/bin/env python3
"""Independent re-derivation of the Lean closing constant from the certificate
table alone, in exact rational arithmetic.

The Lean proof ends with
    have hz : (0 : ℁) = -9060649230902778803412472624834853305829578527118920612028148953366645546036994465986724434174757462789849864519217315840000
    exact absurd hz (by norm_num)
so the whole theorem hinges on that integer being non-zero AND on it being the
true value of psi_lean(-S^2 * sparseSource).

psi_lean(P) = sum over the certificate rows w_lean(r) * P(r)
S = X2^6, src = -9 M0 + (1/2) M1 with
  M0 = X0^6 X1^2 X2^3 X3^2 X4^2 X5
  M1 = X0 X1^2 X2^6 X3^3 X4^2 X5^2
S^2 M0 = (6,2,15,2,2,1),  S^2 M1 = (1,2,18,3,2,2)
so psi_lean(S^2 src) = -9 w_lean(r0) + (1/2) w_lean(r1)  and
psi_lean(-S^2 src) = 9 w_lean(r0) - (1/2) w_lean(r1).

This script recomputes that number from elimination/certificate.json and from
the Lean table in lean/Sol_X2Sixth.lean and compares both with the constant the
Lean proof states.
"""
import json, re
from fractions import Fraction as Fr
from pathlib import Path

PKG = Path("/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9")
cert = json.loads((PKG / "elimination" / "certificate.json").read_text())
den = Fr(cert["denominator"])

w_cert = {}
for _r, (exp, val) in cert["rows"].items():
    w_cert[tuple(int(k) for k in exp)] = Fr(int(val)) / den
print("certificate rows:", len(w_cert), " denominator digits:", len(str(cert["denominator"])))

r0 = (6, 2, 15, 2, 2, 1)
r1 = (1, 2, 18, 3, 2, 2)
print("r0 =", r0, " present in the certificate:", r0 in w_cert)
print("r1 =", r1, " present in the certificate:", r1 in w_cert)

# the Lean table:  (S6.mk a b c d e f, w)
lean_txt = (PKG / "lean" / "Sol_X2Sixth.lean").read_text()
m = re.search(r"def rows\s*:.*?\n\n", lean_txt, re.S)
tbl = m.group(0)
entries = re.findall(r"\(S6\.mk (\d+) (\d+) (\d+) (\d+) (\d+) (\d+),\s*\((-?\d+) : .?\)", tbl)
print("Lean rows parsed:", len(entries))
w_lean = {}
for a,b,c,d,e,f,val in entries:
    w_lean[(int(a),int(b),int(c),int(d),int(e),int(f))] = Fr(int(val))
print("Lean rows distinct:", len(w_lean))

# 1. the Lean weights are 2 x the certificate weights
ratios = {w_lean[k] / w_cert[k] for k in w_cert if k in w_lean}
print("ratios Lean/certificate:", ratios, " (certificate rows not in the Lean table:", len(set(w_cert) - set(w_lean)), ")")

# 2. psi_lean(S^2 src) recomputed
psi_S2src = -9 * w_lean[r0] + Fr(1, 2) * w_lean[r1]
psi_neg_S2src = -psi_S2src
print()
print("psi_lean(S^2 * sparseSource)   =", psi_S2src)
print("psi_lean(-S^2 * sparseSource)  =", psi_neg_S2src)

# 3. the constant the Lean proof states
K = -9060649230902778803412472624834853305829578527118920612028148953366645546036994465986724434174757462789849864519217315840000
print()
print("the Lean closing constant       =", K)
print("constant == psi_lean(-S^2 src)  :", Fr(K) == psi_neg_S2src)

# 4. the certificate's own y_dot_b and the scaling relations
ydb = Fr(cert["y_dot_b"])
print()
print("certificate y_dot_b             =", ydb)
print("y_dot_b == -4 * psi_cert(-S^2 src):",
      ydb == -4 * (9 * w_cert[r0] - Fr(1, 2) * w_cert[r1]))
print("den * y_dot_b == y_dot_b_scaled  :",
      den * ydb == Fr(cert["y_dot_b_scaled"]))
print("K == -(den * y_dot_b) / 2        :", Fr(K) == -(den * ydb) / 2)
print()
print("K is non-zero:", K != 0)
