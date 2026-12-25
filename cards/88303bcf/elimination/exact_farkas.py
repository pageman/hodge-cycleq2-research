#!/usr/bin/env python3
"""The exact rational certificate behind an L1 Farkas candidate.

farkas_lp.py only CHOOSES a support with floats.  This script decides the
question exactly.  With S the support and A_S the rows of the reduced chart
system on S, the certificate is the solution of

    A_S^T z = 0,      b_S^T z = 1,

a rational system.  It is solved over several primes, the solutions are
combined by the Chinese remainder theorem, and each coordinate is recovered
as a rational number by rational reconstruction.  The result is then verified
over the rationals against EVERY one of the 2516 chart columns and against
the right-hand side: the verdict rests on exact arithmetic only.

    python3 exact_farkas.py <lp.json> [tag]
"""
import json
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
PRIMES = [1000003, 1000033, 10007, 10009, 10037]


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def rational_reconstruction(x, m):
    """Recover a/b with a/b == x (mod m), |a| <= m/2, 0 < b <= m/2."""
    if x == 0:
        return Fr(0)
    # continued fractions of x/m
    a0, b0, t0, t1 = 0, 1, m, x
    # standard algorithm
    num, den = x, m
    for _ in range(64):
        # find q such that |num/den - round(num/den)| small
        q = int(round(num / den))
        if abs(num - q * den) * 2 <= den:
            cand = Fr(q)
            if cand.denominator <= m // 2 and abs(cand.numerator) <= m // 2:
                return cand
        num, den = den, num - q * den
        if den == 0:
            break
    # fallback: brute force over small denominators
    for b in range(1, 200001):
        a = (x * b) % m
        if a > m // 2:
            a -= m
        if abs(a) <= m // 2:
            return Fr(a, b)
    raise ValueError("rational reconstruction failed for %d mod %d" % (x, m))


def solve_mod(M, e, p):
    """Solve M z = e over F_p; returns (z or None, rank)."""
    n, k = M.shape
    aug = np.concatenate([M.copy(), e.reshape(n, 1)], axis=1) % p
    piv_rows = []
    r = 0
    for col in range(k):
        if r >= n:
            break
        nz = np.nonzero(aug[r:, col])[0]
        if len(nz) == 0:
            continue
        pr = r + int(nz[0])
        if pr != r:
            aug[[r, pr]] = aug[[pr, r]]
        inv = pow(int(aug[r, col]) % p, p - 2, p)
        aug[r] = (aug[r] * inv) % p
        f = aug[r + 1:, col].copy()
        mask = f != 0
        if mask.any():
            idx = np.nonzero(mask)[0] + r + 1
            aug[idx] = (aug[idx] - np.outer(f[mask], aug[r])) % p
        piv_rows.append(col)
        r += 1
    rank = r
    if rank < n:
        return None, rank
    z = np.zeros(k, dtype=object)
    for i in range(rank - 1, -1, -1):
        col = piv_rows[i]
        s = int(aug[i, k])
        for j in range(col + 1, k):
            s -= int(aug[i, j]) * int(z[j])
        z[col] = s % p
    return np.array([int(v) for v in z], dtype=object), rank


def main():
    t0 = time.time()
    tag = sys.argv[2] if len(sys.argv) > 2 else "lp"
    cand = json.loads((HERE / sys.argv[1]).read_text())
    S = sorted(int(r) for r in cand["support_rows"])
    d = json.loads((HERE / "system_f101.json").read_text())
    ncols = d["ncols"]
    rhs = {int(r): int(v) for r, v in d["rhs"]}
    byrow = {}
    for r, c, v in d["entries"]:
        byrow.setdefault(int(r), []).append((int(c), int(v)))
    k = len(S)
    print("support: %d rows; float pairing %.12g; float residual %.3g"
          % (k, cand.get("pairing_float", 0.0), cand.get("residual_max", 0.0)),
          flush=True)

    M = np.zeros((ncols + 1, k), dtype=np.int64)
    for i, r in enumerate(S):
        for c, v in byrow.get(r, []):
            M[c, i] = v
        M[ncols, i] = rhs.get(r, 0)
    e = np.zeros(ncols + 1, dtype=np.int64)
    e[ncols] = 1

    sols = {}
    used = []
    for p in PRIMES:
        z, rank = solve_mod(M, e, p)
        print("mod %d: rank %d%s (%.0fs)" % (p, rank,
              "" if z is not None else " (INCONSISTENT)", time.time() - t0),
              flush=True)
        if z is None:
            continue
        sols[p] = z
        used.append(p)
        if len(used) >= 4:
            break

    if not used:
        print("no usable prime")
        return 1

    # Chinese remainder theorem over the used primes
    mod = 1
    for p in used:
        mod *= p
    zc = np.zeros(k, dtype=object)
    for i in range(k):
        v = int(sols[used[0]][i])
        for p in used[1:]:
            # combine z ≡ v (mod m1), z ≡ w (mod p)
            m1 = mod // p
            inv = pow(m1 % p, p - 2, p)
            v = v + m1 * ((int(sols[p][i]) - v) * inv % p)
        zc[i] = v % mod
    print("CRT modulus: %d (%.0fs)" % (mod, time.time() - t0), flush=True)

    bad = 0
    recon = []
    for i in range(k):
        try:
            q = rational_reconstruction(int(zc[i]), mod)
        except ValueError:
            q = None
        if q is None or abs(q) > 10 ** 9:
            bad += 1
            recon.append(None)
        else:
            recon.append(q)
    print("coordinates reconstructed: %d of %d" % (k - bad, k), flush=True)
    if bad:
        print("the reconstruction is not tight enough; more primes are needed")
        return 1

    beta = {}
    for i, r in enumerate(S):
        if recon[i]:
            beta[r] = recon[i]
    print("support after reconstruction: %d rows" % len(beta), flush=True)

    # EXACT verification against every column
    fail = 0
    first = []
    for c in range(ncols):
        s = Fr(0)
        for r, v in beta.items():
            for cc, vv in byrow.get(r, []):
                if cc == c:
                    s += vv * v
        if s != 0:
            fail += 1
            if len(first) < 3:
                first.append((c, s))
    print("columns checked: %d, failures: %d  (%.0fs)"
          % (ncols, fail, time.time() - t0), flush=True)
    if fail:
        print("the rational candidate does NOT annihilate the columns")
        for c, v in first:
            print("   column %d: residual %s" % (c, v))
        return 1

    val = Fr(0)
    for r, v in beta.items():
        val += rhs.get(r, 0) * v
    print("the pairing with the right-hand side: %s" % val, flush=True)
    if val == 0:
        print("the pairing vanishes: this is not a Farkas certificate")
        return 1

    den = 1
    for v in beta.values():
        den = den * v.denominator // gcd(den, v.denominator)
    scaled = {r: int(v * den) for r, v in beta.items()}
    out = {
        "verdict": "PASS",
        "rows": {str(r): scaled[r] for r in sorted(scaled)},
        "denominator": den,
        "y_dot_b": str(val),
        "y_dot_b_scaled": int(val * den),
        "target_row": S[0],
        "support_size": len(scaled),
        "primes": used,
        "crt_modulus": mod,
        "seconds": round(time.time() - t0, 1),
    }
    name = "certificate_reduced%s.json" % tag
    (HERE / name).write_text(json.dumps(out, indent=1))
    print("wrote %s (%.0fs)" % (name, time.time() - t0), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
