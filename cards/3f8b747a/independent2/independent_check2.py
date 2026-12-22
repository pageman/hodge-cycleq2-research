#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
independent_check2.py -- INDEPENDENT verification of card 3f8b747a
(HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible).

Written from scratch by the verifier.  It does not import, execute or copy the
prover's generator (lean/gen_monomials.py); it does not reuse the earlier
checkers in verify/ or independent/.  Every number below is recomputed here in
exact rational arithmetic (fractions.Fraction only, no float, no numpy).

Checks performed
  1  TRANSCRIPTION   rows in Sol_mon_J<J>.lean  vs  certificates/shadow_J<J>.json
  2  ACTIVITY LEMMAS every contrib/contrib0 lemma of every file, against a
                     model of the monomial-sum algebra written from the Lean
                     definitions found in the files themselves
  3  CLOSING         the certificate really annihilates every column of the
                     chart system and every multiple of F^2 (platform scale,
                     transcribed from /workspace/leanenv/Definitions/*.lean),
                     and does NOT annihilate -S^2 * sparseSource
  4  VALUE           the number the Lean files close with vs the number the
                     certificate files record; the exact factor is reported
  5  FILE LEVEL      no sorry/axiom/admit; root theorem == card statement;
                     ten branches cover the ten disjuncts, one each
  P  PROBES          model scale (Fint = 2F, src_int = 4*sparseSource),
                     tightness of the certificate (single-weight perturbation)

Usage:  python3 independent_check2.py [--deep]
"""
import json
import os
import re
import sys
import time
from fractions import Fraction

ROOT = "/workspace/_hxn_work/worktrees/3f8b747a/cards/3f8b747a"
GEN = os.path.join(ROOT, "lean", "gen")
CERT = os.path.join(ROOT, "certificates")
TEMPLATE = os.path.join(ROOT, "lean", "Sol_X2Cubed_template.lean")
STATEMENT = os.path.join(ROOT, "lean", "monomials_statement.lean")
DEFS = "/workspace/leanenv/Definitions"

PROBLEMS = []
CHECK_TIMES = {}


def problem(where, msg):
    PROBLEMS.append((where, msg))
    print("  !! PROBLEM [%s]: %s" % (where, msg))


def section(title):
    print()
    print("=" * 78)
    print(title)
    print("=" * 78)


# --------------------------------------------------------------------------
#  Lean literal parsing (my own; standard library only)
# --------------------------------------------------------------------------

_NUM_TOKEN = re.compile(r"\s*(\d+|[()*/+\-])")


def parse_rat(s):
    """Evaluate a Lean rational expression such as
       '((1 / 2 : C) * (3 : N))' or '(-954021888 : C)' or '(2^-1 : C)'."""
    s = s.replace("\u207b\u00b9", "^-1")
    s = re.sub(r"(\d+)\s*\^\s*-1", r"(1/\1)", s)
    s = re.sub(r"\s*:\s*(?:\u2102|\u2115|\u2124|\u211a)", "", s)
    toks = list(_NUM_TOKEN.findall(s))
    leftover = _NUM_TOKEN.sub("", s)
    leftover = re.sub(r"[\u2102\u2115\u2124\u211a:()\s]", "", leftover)
    if leftover:
        raise ValueError("cannot parse rational %r (leftover %r)" % (s, leftover))
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else None

    def eat(t):
        if peek() != t:
            raise ValueError("expected %r got %r in %r" % (t, peek(), s))
        pos[0] += 1

    def expr():
        v = factor()
        while peek() in ("*", "/"):
            op = toks[pos[0]]
            pos[0] += 1
            r = factor()
            v = v * r if op == "*" else v / r
        return v

    def factor():
        t = peek()
        if t == "(":
            eat("(")
            v = expr()
            eat(")")
            return v
        if t == "-":
            eat("-")
            return -factor()
        if t is None or not t.isdigit():
            raise ValueError("bad token %r in %r" % (t, s))
        eat(t)
        return Fraction(int(t))

    v = expr()
    if pos[0] != len(toks):
        raise ValueError("trailing tokens in %r" % s)
    return v


def split_top(s, sep=","):
    """Split on sep at parenthesis depth 0."""
    out, cur, depth = [], [], 0
    for ch in s:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == sep and depth == 0:
            out.append("".join(cur).strip())
            cur = []
            continue
        cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        out.append(tail)
    return out


def strip_outer_parens(s):
    """Remove one layer of enclosing parentheses, if the whole string is wrapped."""
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        ok = False
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    ok = (i == len(s) - 1)
                    break
        if not ok:
            break
        s = s[1:-1].strip()
    return s


_S6_RE = re.compile(r"^S6\.mk\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)$")


def parse_s6(s):
    m = _S6_RE.match(s.strip())
    if not m:
        raise ValueError("bad S6 %r" % s)
    return tuple(int(x) for x in m.groups())


def parse_mls(text):
    """Parse a Lean list literal [(S6.mk ..., c), ...] into [(exp, Fraction)]."""
    body = text.strip()
    assert body.startswith("[") and body.endswith("]"), body[:40]
    body = body[1:-1]
    out = []
    for item in split_top(body):
        parts = split_top(strip_outer_parens(item))
        if len(parts) != 2:
            raise ValueError("bad MLS entry %r" % item)
        out.append((parse_s6(parts[0]), parse_rat(parts[1])))
    return out


def parse_contrib_list(text):
    """Parse a Lean contribution list
       [(S6.mk ..., mult, c), ...]  (contrib)
       [(S6.mk ..., c), ...]        (contrib0)
       into [(exp, mult, coef)] / [(exp, coef)]."""
    body = text.strip()
    assert body.startswith("[") and body.endswith("]"), body[:40]
    body = body[1:-1]
    out = []
    for item in split_top(body):
        parts = split_top(strip_outer_parens(item))
        if len(parts) == 3:
            out.append((parse_s6(parts[0]), int(parts[1]), parse_rat(parts[2])))
        elif len(parts) == 2:
            out.append((parse_s6(parts[0]), parse_rat(parts[1])))
        else:
            raise ValueError("bad contribution entry %r" % item)
    return out


# --------------------------------------------------------------------------
#  My model of the monomial-sum (MLS) algebra, transcribed from the Lean
#  definitions of the generated files (mlsumS / mlmulS / mladdS / mlscaleS /
#  mlpderivS / contrib / contrib0 / sleB / ssub / sadd / sunit).
# --------------------------------------------------------------------------

def sadd(x, y):
    return tuple(a + b for a, b in zip(x, y))


def ssub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def sunit(i):
    e = [0] * 6
    e[i] = 1
    return tuple(e)


def mlmulS(L, M):
    """Lean's mlmulS: for every (n,c) of L, the image of M, in order."""
    out = []
    for n, c in L:
        for s, d in M:
            out.append((sadd(n, s), c * d))
    return out


def mladdS(L, M):
    return list(L) + list(M)


def mlscaleS(c, L):
    return [(e, c * v) for e, v in L]


def mlpderivS(L, i):
    out = []
    for r, c in L:
        if r[i] != 0:
            out.append((ssub(r, sunit(i)), c * r[i]))
    return out


def sleB(e, r):
    """Lean's sleB: componentwise order, as a Bool."""
    return all(a <= b for a, b in zip(e, r))


def contrib(L, r, i):
    """Lean's contrib: for every (e,c) of L with e <= r, the slot and the
       multiplicity of the derivative."""
    out = []
    for e, c in L:
        if sleB(e, r):
            out.append((sadd(ssub(r, e), sunit(i)), (r[i] - e[i]) + 1, c))
    return out


def contrib0(L, r):
    """Lean's contrib0: for every (e,c) of L with e <= r, the slot."""
    out = []
    for e, c in L:
        if sleB(e, r):
            out.append((ssub(r, e), c))
    return out


def families(expF, expS):
    """The multiplier families of the generated files."""
    nExp = mlpderivS(expF, 0)
    hExp = mlmulS(mlmulS(nExp, nExp), expS)
    f2Exp = mlmulS(expF, expF)
    h2, cE = {}, {}
    for j in range(5):
        i = j + 1
        h2[j] = mlmulS(mlmulS(nExp, expS), mlpderivS(expF, i))
        brA = mladdS(mlmulS(expS, mlpderivS(nExp, 0)),
                     mlmulS(nExp, mlpderivS(expS, 0)))
        brB = mladdS(mlmulS(expS, mlpderivS(nExp, i)),
                     mlmulS(nExp, mlpderivS(expS, i)))
        cE[j] = mladdS(mlmulS(mlpderivS(expF, i), brA),
                       mlmulS(mlscaleS(Fraction(-1), nExp), brB))
    return {"hExp": hExp, "h2Exp": h2, "cExp": cE, "f2Exp": f2Exp}


# --------------------------------------------------------------------------
#  My transcription of the platform definitions (/workspace/leanenv/Definitions)
# --------------------------------------------------------------------------

WEIGHTS = (2, 1, 0, 3, 2, 1)      # HodgeComputer.CycleQ2.sixthRootWeight


def numerator_character(j):
    """numeratorCharacter j = 5 + sixthRootWeight (j.succ);  j : Fin 5."""
    return (5 + WEIGHTS[j + 1]) % 6


def platform_F():
    """HodgeComputer.CycleQ2.F (Def_HodgeComputerCycleQ2.lean)."""
    F = {}
    for i in range(6):
        e = [0] * 6
        e[i] = 6
        F[tuple(e)] = Fraction(1)
    F[(3, 1, 0, 1, 1, 0)] = Fraction(1, 2)
    F[(1, 0, 3, 1, 0, 1)] = Fraction(1, 2)
    F[(0, 3, 1, 0, 1, 1)] = Fraction(1, 2)
    return F


def platform_sparseSource():
    """HodgeComputer.CycleQ2.sparseSource (Def_HodgeComputerCycleQ2SparseSource.lean)."""
    return {(6, 2, 3, 2, 2, 1): Fraction(-9),
            (1, 2, 6, 3, 2, 2): Fraction(1, 2)}


def model_src_int():
    """The campaign model's src_int = 4 * sparseSource (model/cq2.py)."""
    return {k: 4 * v for k, v in platform_sparseSource().items()}


# --------------------------------------------------------------------------
#  Polynomial arithmetic over exponent tuples (exact)
# --------------------------------------------------------------------------

def padd(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, Fraction(0)) + v
    return {k: v for k, v in out.items() if v}


def pneg(a):
    return {k: -v for k, v in a.items()}


def pscale(c, a):
    return {k: c * v for k, v in a.items()}


def pmul(a, b):
    out = {}
    for m, c in a.items():
        for n, d in b.items():
            k = sadd(m, n)
            out[k] = out.get(k, Fraction(0)) + c * d
    return {k: v for k, v in out.items() if v}


def pderiv(p, i):
    """Lean pderiv i p."""
    out = {}
    for m, c in p.items():
        if m[i]:
            k = ssub(m, sunit(i))
            out[k] = out.get(k, Fraction(0)) + c * m[i]
    return {k: v for k, v in out.items() if v}


def mono(e, c=1):
    return {tuple(e): Fraction(c)}


def pscalar_shift(p, e, c):
    """c * X^e * p."""
    return {sadd(k, e): v * c for k, v in p.items()}


def pdeg(p):
    return max((sum(k) for k in p), default=0)


# --------------------------------------------------------------------------
#  Monomial enumeration (degree 10) and characters
# --------------------------------------------------------------------------

def degree10_monomials():
    out = []

    def rec(prefix, rem, slots):
        if slots == 0:
            if rem == 0:
                out.append(tuple(prefix))
            return
        for v in range(rem + 1):
            rec(prefix + [v], rem - v, slots - 1)

    rec([], 10, 6)
    return out


def char_of(m):
    return sum(w * e for w, e in zip(WEIGHTS, m)) % 6



# --------------------------------------------------------------------------
#  Parsing the generated Lean files
# --------------------------------------------------------------------------

DEF_RE = re.compile(r"^def\s+(rows|expF|expS|expSrc)\s*:[^=]*:=\s*\[([^\[\]]*)\]", re.M)
LINE_ACT = re.compile(
    r"^lemma\s+(contrib[0-9A-Za-z_]*)\s*:\s*(contrib0?)\s+(.+?)\s*"
    r"\(S6\.mk\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\)"
    r"(?:\s+(\d+))?\s*=\s*(\[[^\[\]]*\])\s*(.*)$")
ROW_SUM_RE = re.compile(
    r"^lemma\s+rowSum_(\w+)\s*:\s*rowSum rows\s*\(S6\.mk\s+(\d+)\s+(\d+)\s+(\d+)\s+"
    r"(\d+)\s+(\d+)\s+(\d+)\)\s*=\s*(.+?)\s*:=", re.M)
INH_RE = re.compile(r"lemma\s+psi_inhomogeneous\s*:\s*psi \(gradedInhomogeneous.*?\)\s*=\s*"
                     r"(-?\d+)\s*:=", re.S)
HZ_RE = re.compile("have hz : \\(0 : \u2102\\) = (-?\\d+) :=")
S_EQ_RE = re.compile(r"^lemma S_eq\s*:\s*(.*?)\s*=\s*mlsumS expS", re.M | re.S)
MONO_RE = re.compile(
    "MvPolynomial\\.X \\(R := \u2102\\) \\((\\d+) : Fin 6\\)\\)?"
    "(?: \\^ \\((\\d+) : \u2115\\))?")
ACT_NAME_RE = re.compile(r"^contrib(0)?_([A-Za-z0-9]+?)_(\d+)(?:_(\d+))?$")
FAM_NAME_RE = re.compile(r"^(h2Exp|hExp|cExp|f2Exp)(\d*)$")


def parse_monomial_expr(expr):
    """Turn a Lean monomial expression into an exponent vector."""
    exp = [0] * 6
    n = 0
    for m in MONO_RE.finditer(expr):
        i = int(m.group(1))
        p = int(m.group(2)) if m.group(2) else 1
        exp[i] += p
        n += 1
    if n == 0:
        return None
    return tuple(exp)


def parse_lean(path):
    """Parse one generated Lean file."""
    with open(path, "r", encoding="utf-8") as fh:
        text = fh.read()
    out = {"path": path, "text": text, "defs": {}, "activity": [],
           "rowsum": {}, "inh": None, "hz": None, "s_eq": None,
           "bad_activity": []}
    for m in DEF_RE.finditer(text):
        out["defs"][m.group(1)] = parse_mls("[" + m.group(2) + "]")
    for m in ROW_SUM_RE.finditer(text):
        out["rowsum"][tuple(int(x) for x in m.groups()[1:7])] = parse_rat(m.group(8))
    m = INH_RE.search(text)
    if m:
        out["inh"] = Fraction(int(m.group(1)))
    m = HZ_RE.search(text)
    if m:
        out["hz"] = Fraction(int(m.group(1)))
    m = S_EQ_RE.search(text)
    if m:
        out["s_eq"] = parse_monomial_expr(m.group(1))
    ns = None
    for lineno, line in enumerate(text.splitlines(), 1):
        if line.startswith("namespace "):
            ns = line.split()[1]
        elif line.startswith("end "):
            ns = None
        if not re.match(r"^lemma contrib0?_[A-Za-z0-9]+_\d+", line):
            continue
        m = LINE_ACT.match(line)
        if not m:
            out["bad_activity"].append((lineno, line))
            continue
        out["activity"].append({
            "name": m.group(1), "kind": m.group(2), "fref": m.group(3).strip(),
            "row": tuple(int(m.group(k)) for k in range(4, 10)),
            "idx": int(m.group(10)) if m.group(10) else None,
            "stated": parse_contrib_list(m.group(11)),
            "tail": m.group(12).strip(), "ns": ns, "line": lineno})
    return out


def family_lookup(fref, fam):
    """Map a Lean family reference to the model family list."""
    s = fref.replace("(", "").replace(")", "").strip()
    parts = s.split()
    if parts[0] == "hExp":
        return fam["hExp"], None
    if parts[0] == "h2Exp":
        return fam["h2Exp"][int(parts[1])], int(parts[1])
    if parts[0] == "cExp":
        return fam["cExp"][int(parts[1])], int(parts[1])
    if parts[0] == "f2Exp":
        return fam["f2Exp"], None
    raise ValueError("unknown family reference %r" % fref)


def find_proof_sep(text, start):
    """The position of the ':=' that separates a statement from its proof.
    The separator is the first ':=' at parenthesis depth 0 -- the ':=' inside
    '(R := C)' is at depth 1 and must not be taken for the proof separator."""
    i = start
    depth = 0
    while i < len(text):
        ch = text[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif ch == ":" and depth == 0 and text[i + 1:i + 2] == "=":
            return i
        i += 1
    return None


def theorem_statement(text, name):
    """The statement of theorem name, up to (not including) the proof."""
    m = re.search(r"^theorem\s+" + re.escape(name) + r"\b", text, re.M)
    if not m:
        return None
    j = find_proof_sep(text, m.start())
    if j is None:
        return None
    return text[m.start():j]


def norm_stmt(stmt):
    if stmt is None:
        return None
    s = re.sub(r"^theorem\s+\S+", "", stmt)
    s = re.sub(r"\s+", " ", s)
    return s.strip()


def first_difference(a, b):
    i = 0
    while i < min(len(a), len(b)) and a[i] == b[i]:
        i += 1
    return i


def disjunction_of(stmt):
    """The ten disjuncts of the card statement, as exponent vectors."""
    i = stmt.index("(S = ")
    j = stmt.index(") \u2227", i)
    body = stmt[i + 1:j]
    out = []
    for part in body.split("\u2228"):
        part = part.strip()
        assert part.startswith("S = "), part
        out.append(parse_monomial_expr(part[4:]))
    return out


def namespace_blocks(text):
    blocks = []
    for m in re.finditer(r"^namespace\s+([\w.]+)\s*$", text, re.M):
        ns = m.group(1)
        e = re.search(r"^end\s+" + re.escape(ns) + r"\s*$", text[m.end():], re.M)
        if e:
            blocks.append((ns, m.end(), m.end() + e.start()))
    return blocks


def own_text(text, s0, e0, nested):
    parts, cur = [], s0
    for (ns2, a, b) in sorted(nested, key=lambda t: t[1]):
        if a >= s0 and b <= e0:
            parts.append(text[cur:a])
            cur = b
    parts.append(text[cur:e0])
    return "".join(parts)


def defs_by_namespace(text):
    blocks = namespace_blocks(text)
    out = {}
    for (ns, s0, e0) in blocks:
        nested = [(n2, a, b) for (n2, a, b) in blocks
                  if (n2, a, b) != (ns, s0, e0) and a >= s0 and b <= e0
                  and (b - a) < (e0 - s0)]
        ot = own_text(text, s0, e0, nested)
        d = {}
        for m in DEF_RE.finditer(ot):
            d[m.group(1)] = parse_mls("[" + m.group(2) + "]")
        out[ns] = d
    return out


def s6_to_dict(mls):
    d = {}
    for e, w in mls:
        d[e] = d.get(e, Fraction(0)) + w
    return d


def mls_equal(a, b):
    if len(a) != len(b):
        return False
    return s6_to_dict(a) == s6_to_dict(b)


# --------------------------------------------------------------------------
#  CHECK 1 -- transcription of the certificate rows
# --------------------------------------------------------------------------

def json_rows(path):
    with open(path, "r", encoding="utf-8") as fh:
        d = json.load(fh)
    rows = []
    for r in d["cert_rows"]:
        rows.append((tuple(int(x) for x in r["exp"]), Fraction(r["w"])))
    return d, rows


def check_transcription(J, lean, cert, note="", informational=False):
    """rows(lean) vs certificate table: same support, one common scalar."""
    where = "J%d" % J
    lrows = lean["defs"]["rows"]
    le = [e for e, _ in lrows]
    je = [e for e, _ in cert]
    if sorted(le) != sorted(je):
        only_l = sorted(set(le) - set(je))
        only_j = sorted(set(je) - set(le))
        msg = ("support differs: %d rows in file, %d in certificate; "
               "%d exponents only in file (e.g. %s), %d only in certificate (e.g. %s)"
               % (len(lrows), len(cert), len(only_l), only_l[:3], len(only_j), only_j[:3]))
        if informational:
            print("       (informational) %s" % msg)
        else:
            problem(where + "/rows", msg)
        return None
    lw = dict(lrows)
    jw = dict(cert)
    ratios = set()
    for e in le:
        if jw[e] == 0:
            problem(where + "/rows", "certificate weight is zero at %s" % (e,))
            return None
        ratios.add(lw[e] / jw[e])
    if len(ratios) != 1:
        problem(where + "/rows", "file rows are NOT a scalar multiple of the certificate "
               "table: %d distinct ratios" % len(ratios))
        return None
    c = ratios.pop()
    if c == 0:
        problem(where + "/rows", "scalar is zero")
        return None
    print("  J%d: %d rows, support identical, scalar = %s %s"
          % (J, len(lrows), c, note))
    return c


def check_row_consistency(J, lean):
    """rowSum / inhomogeneous / closing number vs the rows in the file."""
    where = "J%d" % J
    lrows = lean["defs"]["rows"]
    wmap = {}
    for e, w in lrows:
        wmap[e] = wmap.get(e, Fraction(0)) + w
    S = lean["defs"]["expS"]
    if len(S) != 1:
        problem(where + "/rows", "expS is not a single monomial: %r" % (S,))
        return None
    Sexp = S[0][0]
    src = platform_sparseSource()
    expS2 = tuple(2 * x for x in Sexp)
    m1 = sadd(expS2, (6, 2, 3, 2, 2, 1))
    m2 = sadd(expS2, (1, 2, 6, 3, 2, 2))
    if set(lean["rowsum"].keys()) != {m1, m2}:
        problem(where + "/rowsum", "rowSum lemmas are at %s, expected %s and %s"
                % (sorted(lean["rowsum"].keys()), m1, m2))
    for e, v in lean["rowsum"].items():
        if wmap.get(e, Fraction(0)) != v:
            problem(where + "/rowsum", "rowSum at %s stated %s, rows give %s"
                    % (e, v, wmap.get(e, Fraction(0))))
    psi_inh = -(wmap.get(m1, Fraction(0)) * src[(6, 2, 3, 2, 2, 1)]
                + wmap.get(m2, Fraction(0)) * src[(1, 2, 6, 3, 2, 2)])
    if lean["inh"] is None:
        problem(where + "/value", "no psi_inhomogeneous lemma found")
    elif lean["inh"] != psi_inh:
        problem(where + "/value", "psi_inhomogeneous states %s, the file's own rows give %s"
                % (lean["inh"], psi_inh))
    if lean["hz"] is not None and lean["inh"] is not None and lean["hz"] != lean["inh"]:
        problem(where + "/value", "the closing number hz = %s differs from "
                "psi_inhomogeneous = %s" % (lean["hz"], lean["inh"]))
    if psi_inh == 0:
        problem(where + "/value", "the functional does NOT see the right-hand side")
    return psi_inh



# --------------------------------------------------------------------------
#  CHECK 2 -- activity lemmas against my own model of the algebra
# --------------------------------------------------------------------------

def model_contrib(a, fam):
    L, _ = family_lookup(a["fref"], fam)
    if a["kind"] == "contrib":
        mine = contrib(L, a["row"], a["idx"])
        stated = [(e, m, c) for (e, m, c) in a["stated"]]
    else:
        mine = [(e, None, c) for (e, c) in contrib0(L, a["row"])]
        stated = [(e, None, c) for (e, c) in a["stated"]]
    return mine, stated


def same_list(mine, stated):
    if len(mine) != len(stated):
        return False
    for m, s in zip(mine, stated):
        if m[0] != s[0] or m[1] != s[1] or m[2] != s[2]:
            return False
    return True


def check_activity(J, lean, fam, where):
    """Every activity lemma of one file against the model."""
    nchecked = nbad = 0
    for a in lean["activity"]:
        mine, stated = model_contrib(a, fam)
        nchecked += 1
        if not same_list(mine, stated):
            nbad += 1
            if nbad <= 5:
                problem("%s/%s" % (where, a["name"]),
                        "activity list mismatch\n    model  : %r\n    file   : %r"
                        % (mine[:6], stated[:6]))
        if a["tail"] != ":= by rfl":
            problem("%s/%s" % (where, a["name"]),
                    "not closed by rfl, tail is %r" % a["tail"])
        m = ACT_NAME_RE.match(a["name"])
        if not m:
            problem("%s/%s" % (where, a["name"]), "cannot parse the lemma name")
            continue
        fname = m.group(2)
        fm = FAM_NAME_RE.match(fname)
        if not fm:
            problem("%s/%s" % (where, a["name"]), "cannot parse the family name %r" % fname)
            continue
        base, idx = fm.group(1), fm.group(2)
        fref = a["fref"].replace("(", "").replace(")", "").strip()
        fref_base, _, fref_idx = fref.partition(" ")
        if base != fref_base:
            problem("%s/%s" % (where, a["name"]),
                    "lemma name family %r != statement family %r" % (base, fref_base))
        elif fref_base in ("h2Exp", "cExp") and idx != fref_idx.strip():
            problem("%s/%s" % (where, a["name"]),
                    "lemma name index %r != statement index %r" % (idx, fref_idx))
        elif base == "hExp" and m.group(3) != str(a["idx"]):
            problem("%s/%s" % (where, a["name"]),
                    "lemma name derivative index %r != statement index %r"
                    % (m.group(3), a["idx"]))
    if lean["bad_activity"]:
        for lineno, line in lean["bad_activity"][:3]:
            problem("%s/line %d" % (where, lineno),
                    "activity lemma does not parse: %s" % line[:120])
    print("  %s: %d activity lemmas checked, %d mismatching" % (where, nchecked, nbad))
    return nchecked, nbad


# --------------------------------------------------------------------------
#  CHECK 3 -- the closing check in platform scale
# --------------------------------------------------------------------------

def chart_precompute(F, Smono):
    """Per j: the three pieces of the chart column."""
    n = pderiv(F, 0)
    out = {}
    for j in range(5):
        i = j + 1
        T1 = pmul(pmul(n, n), Smono)
        T2 = pmul(pmul(n, Smono), pderiv(F, i))
        B = padd(
            pmul(pderiv(F, i),
                 padd(pmul(Smono, pderiv(n, 0)), pmul(n, pderiv(Smono, 0)))),
            pneg(pmul(n,
                      padd(pmul(Smono, pderiv(n, i)), pmul(n, pderiv(Smono, i))))))
        out[j] = (i, T1, T2, B)
    return out


def build_columns(F, Smono, mons, restrict=True):
    """The chart columns and the F^2 columns, built directly from the platform
    definitions (my own transcription, not the prover's slot arithmetic)."""
    pre = chart_precompute(F, Smono)
    F2 = pmul(F, F)
    cols = []
    for j in range(5):
        i, T1, T2, B = pre[j]
        chi = numerator_character(j)
        for m in mons:
            if restrict and char_of(m) != chi:
                continue
            col = {}
            if m[i]:
                col = padd(col, pscalar_shift(T1, ssub(m, sunit(i)), m[i]))
            if m[0]:
                col = padd(col, pscalar_shift(T2, ssub(m, sunit(0)), -m[0]))
            col = padd(col, pscalar_shift(B, m, 1))
            cols.append(("W%d" % j, m, col))
    for q in mons:
        cols.append(("F2", q, pscalar_shift(F2, q, 1)))
    return cols


def check_closing(J, lean, mons, deep=False):
    """psi annihilates every chart column and every multiple of F^2,
    and does not annihilate -S^2 * sparseSource."""
    where = "J%d" % J
    F = platform_F()
    src = platform_sparseSource()
    Smono = mono(lean["defs"]["expS"][0][0])
    wmap = {}
    for e, w in lean["defs"]["rows"]:
        wmap[e] = wmap.get(e, Fraction(0)) + w

    def psi(P):
        tot = Fraction(0)
        for e, c in P.items():
            v = wmap.get(e)
            if v:
                tot += c * v
        return tot

    cols = build_columns(F, Smono, mons, restrict=not deep)
    ncols = 0
    badcols = []
    extrabad = []
    degbad = []
    detected = set()
    for label, m, col in cols:
        ncols += 1
        d = pdeg(col)
        if d != 22:
            degbad.append((label, m, d))
        for e in col:
            if e in wmap:
                detected.add(e)
        v = psi(col)
        if v != 0:
            # in DEEP mode the columns outside the character space are not
            # required to be annihilated; they are reported separately
            required = (not deep) or label == "F2" or (
                label.startswith("W") and char_of(m) == numerator_character(
                    int(label[1:])))
            if required:
                badcols.append((label, m, v))
            else:
                extrabad.append((label, m, v))
    if degbad:
        problem(where + "/columns", "%d columns are not homogeneous of degree 22, "
                "e.g. %r" % (len(degbad), degbad[:2]))
    if badcols:
        problem(where + "/columns", "%d columns are NOT annihilated, e.g. %r"
                % (len(badcols), badcols[:3]))
    rhs = pscale(Fraction(-1), pmul(pmul(Smono, Smono), src))
    v = psi(rhs)
    if v == 0:
        problem(where + "/rhs", "psi(-S^2 * sparseSource) = 0: the certificate does not "
                "separate the right-hand side")
    seen_rhs = set(e for e in rhs if e in wmap)
    unseen = [e for e in wmap if e not in detected]
    print("  %s: %d columns checked (%s); all annihilated: %s; "
          "psi(-S^2*sparseSource) = %s"
          % (where, ncols, "all degree-10 monomials" if deep else "character-restricted",
             not badcols, v))
    if extrabad:
        print("      (informational) %d columns OUTSIDE the character space are not "
              "annihilated, e.g. %r -- the character hypothesis on W j is therefore "
              "load-bearing for this certificate" % (len(extrabad), extrabad[:2]))
    print("      certificate rows seen by some column: %d of %d ; of the %d unseen rows, "
          "%d are seen by the right-hand side"
          % (len(detected), len(wmap), len(unseen),
             len([e for e in unseen if e in seen_rhs])))
    return v, ncols, len(badcols)


def check_model_scale(J, lean, mons, nsample=60):
    """The campaign model uses Fint = 2F and src_int = 4 * sparseSource.
    Numerically: the model columns are exactly 4 times the platform columns, and
    the certificate annihilates the model columns as well."""
    where = "J%d/model-scale" % J
    F = platform_F()
    Fint = pscale(Fraction(2), F)
    Smono = mono(lean["defs"]["expS"][0][0])
    wmap = {}
    for e, w in lean["defs"]["rows"]:
        wmap[e] = wmap.get(e, Fraction(0)) + w

    def psi(P):
        tot = Fraction(0)
        for e, c in P.items():
            v = wmap.get(e)
            if v:
                tot += c * v
        return tot

    sample = mons[::max(1, len(mons) // nsample)][:nsample]
    bad = 0
    pre_p = chart_precompute(F, Smono)
    pre_m = chart_precompute(Fint, Smono)
    for j in range(5):
        i = pre_p[j][0]
        _, T1p, T2p, Bp = pre_p[j]
        _, T1m, T2m, Bm = pre_m[j]
        for m in sample:
            cp = {}
            if m[i]:
                cp = padd(cp, pscalar_shift(T1p, ssub(m, sunit(i)), m[i]))
            if m[0]:
                cp = padd(cp, pscalar_shift(T2p, ssub(m, sunit(0)), -m[0]))
            cp = padd(cp, pscalar_shift(Bp, m, 1))
            cm = {}
            if m[i]:
                cm = padd(cm, pscalar_shift(T1m, ssub(m, sunit(i)), m[i]))
            if m[0]:
                cm = padd(cm, pscalar_shift(T2m, ssub(m, sunit(0)), -m[0]))
            cm = padd(cm, pscalar_shift(Bm, m, 1))
            if cm != pscale(Fraction(4), cp):
                bad += 1
            if psi(cm) != 0:
                bad += 1
    if bad:
        problem(where, "%d model-scale checks failed (the model columns are not 4x the "
                "platform columns, or the certificate does not annihilate them)" % bad)
    else:
        print("  %s: on %d sampled columns the model column (Fint = 2F) is exactly 4x the "
              "platform column, and psi annihilates it"
              % (where, 5 * len(sample)))


def check_perturbation(J, lean, mons):
    """Adversarial probe: single-weight perturbation.  Perturbing one weight of
    the certificate must break the annihilation of at least one column, unless
    that row is invisible to the whole system."""
    where = "J%d/perturbation" % J
    F = platform_F()
    src = platform_sparseSource()
    Smono = mono(lean["defs"]["expS"][0][0])
    rows = lean["defs"]["rows"]
    wmap = {}
    for e, w in rows:
        wmap[e] = wmap.get(e, Fraction(0)) + w
    cols = build_columns(F, Smono, mons, restrict=True)
    rhs = pscale(Fraction(-1), pmul(pmul(Smono, Smono), src))
    detected = set()
    for label, m, col in cols:
        for e, c in col.items():
            if e in wmap and c:
                detected.add(e)
    seen_rhs = set(e for e in rhs if e in wmap)
    unseen = [e for e in wmap if e not in detected]
    unseen_rhs = [e for e in unseen if e in seen_rhs]
    # concrete perturbation of the first three rows
    broke = 0
    for e, w in rows[:3]:
        hit = None
        for label, m, col in cols:
            c = col.get(e)
            if c:
                hit = (label, m, c)
                break
        if hit is None:
            problem(where, "perturbing the row at %s changes no column" % (e,))
        else:
            broke += 1
    print("  %s: %d of %d certificate rows are seen by at least one column; "
          "%d rows are seen only by the right-hand side; "
          "the first three rows each break some column when perturbed by 1 (%d/3)"
          % (where, len(detected), len(wmap), len(unseen_rhs), broke))
    return len(detected), len(wmap), unseen


# --------------------------------------------------------------------------
#  CHECK 4 -- the value, and the model scale factor
# --------------------------------------------------------------------------

def check_value(J, lean, cert, scalar, used_rows=None):
    where = "J%d" % J
    Sexp = lean["defs"]["expS"][0][0]
    src = platform_sparseSource()
    src_int = model_src_int()
    jw = {}
    for r in cert["cert_rows"]:
        e = tuple(int(x) for x in r["exp"])
        jw[e] = jw.get(e, Fraction(0)) + Fraction(r["w"])
    lw = {}
    for e, w in lean["defs"]["rows"]:
        lw[e] = lw.get(e, Fraction(0)) + w
    uw = jw
    if used_rows is not None:
        uw = {}
        for e, w in used_rows:
            uw[e] = uw.get(e, Fraction(0)) + w

    def psi_with(wmap, P):
        tot = Fraction(0)
        for e, c in P.items():
            v = wmap.get(e)
            if v:
                tot += c * v
        return tot

    Smono = mono(Sexp)
    rhs_plat = pscale(Fraction(-1), pmul(pmul(Smono, Smono), src))
    rhs_model = pscale(Fraction(-1), pmul(pmul(Smono, Smono), src_int))
    lean_plat = psi_with(lw, rhs_plat)
    json_plat = psi_with(jw, rhs_plat)
    json_model = psi_with(jw, rhs_model)
    used_plat = psi_with(uw, rhs_plat)
    used_model = psi_with(uw, rhs_model)
    filed = Fraction(cert["rhs"]["value"])
    print("  %s: the certificate file records rhs.value = %s" % (where, filed))
    print("       psi_cert(-S^2 * sparseSource)   [platform scale] = %s" % json_plat)
    print("       psi_cert(-S^2 * 4*sparseSource) [model scale]    = %s" % json_model)
    print("       psi_lean (-S^2 * sparseSource)   [platform scale] = %s"
          % lean_plat)
    print("       the Lean file closes with                            = %s" % lean["inh"])
    if json_plat != filed:
        problem(where + "/scale", "the certificate file's recorded value %s is NOT the "
                "platform-scale value %s (model-scale value %s)"
                % (filed, json_plat, json_model))
    if json_model != 4 * json_plat:
        problem(where + "/scale", "the model-scale value is not 4x the platform-scale "
                "value: %s vs %s" % (json_model, json_plat))
    if lean_plat != lean["inh"]:
        problem(where + "/scale", "the Lean closing number %s != psi_lean(-S^2*sparseSource)"
                " %s" % (lean["inh"], lean_plat))
    if used_rows is not None:
        print("       NOTE: this branch uses a DIFFERENT certificate for the same "
              "monomial (the raw table of the older template):")
        print("             psi_raw (-S^2 * sparseSource)  [platform scale] = %s"
              % used_plat)
        print("             psi_raw (-S^2 * 4*sparseSource) [model scale]    = %s"
              % used_model)
        if used_plat != lean_plat:
            problem(where + "/scale", "the Lean rows are not the raw table's rows "
                    "(%s vs %s)" % (lean_plat, used_plat))
    elif scalar is not None:
        if lean_plat != scalar * json_plat:
            problem(where + "/scale", "the Lean rows are not %s x the certificate rows "
                    "as far as the right-hand side is concerned" % scalar)
    if json_plat != 0 and used_rows is None:
        print("       factor Lean-closing / certificate-file-value = %s  (= the "
              "integer scalar that clears the denominators of the certificate)"
              % (lean_plat / filed))
    # the two right-hand-side monomials recorded in the certificate file
    expS2 = tuple(2 * x for x in Sexp)
    m1 = sadd(expS2, (6, 2, 3, 2, 2, 1))
    m2 = sadd(expS2, (1, 2, 6, 3, 2, 2))
    if tuple(cert["rhs"]["m1"]) != m1 or tuple(cert["rhs"]["m2"]) != m2:
        problem(where + "/rhs", "the certificate's rhs monomials %s do not match "
                "S^2 * sparseSource = %s + %s"
                % (cert["rhs"]["m1"], m1, m2))
    return filed, json_plat, json_model, lean_plat


# --------------------------------------------------------------------------
#  CHECK 5 -- file level checks
# --------------------------------------------------------------------------

BANNED = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"^\s*axiom\s", re.M), "axiom declaration"),
]


def check_banned(text):
    hits = []
    for rx, what in BANNED:
        for m in rx.finditer(text):
            ln = text[:m.start()].count("\n") + 1
            hits.append((ln, what, text.splitlines()[ln - 1].strip()[:100]))
    return hits


def card_parts(stmt):
    i = stmt.index("(S = ")
    j = stmt.index(") \u2227", i)
    return stmt[:i], stmt[i + 3:j], stmt[j + 3:]


def branch_parts(stmt):
    i = stmt.index("S = ")
    j = stmt.index("\u2227", i)
    return stmt[:i], stmt[i + 4:j], stmt[j + 2:]




# --------------------------------------------------------------------------
#  CHECK 3b -- the multipliers of the files against the platform's polynomials
#  (this is the link between the activity lemmas and the mathematics: it
#   verifies the files' own hExp_eq / h2Exp_eq / cExp_eq / f2Exp_eq /
#   nExp_eq / chartDivergence_eq lemmas, independently)
# --------------------------------------------------------------------------

def mls_to_poly(mls):
    d = {}
    for e, c in mls:
        d[e] = d.get(e, Fraction(0)) + c
    return {k: v for k, v in d.items() if v}


def check_multiplier_identities(J, lean):
    where = "J%d/multipliers" % J
    F = platform_F()
    Smono = mono(lean["defs"]["expS"][0][0])
    n = pderiv(F, 0)
    expF = lean["defs"]["expF"]
    expS = lean["defs"]["expS"]
    fam = families(expF, expS)
    bad = []
    if mls_to_poly(mlpderivS(expF, 0)) != n:
        bad.append("nExp != pderiv 0 F")
    if mls_to_poly(fam["hExp"]) != pmul(pmul(n, n), Smono):
        bad.append("hExp != (normal F)^2 * S")
    for j in range(5):
        i = j + 1
        if mls_to_poly(fam["h2Exp"][j]) != pmul(pmul(n, Smono), pderiv(F, i)):
            bad.append("h2Exp %d != normal F * S * pderiv %d F" % (j, i))
        want = padd(
            pmul(pderiv(F, i),
                 padd(pmul(Smono, pderiv(n, 0)), pmul(n, pderiv(Smono, 0)))),
            pneg(pmul(n,
                      padd(pmul(Smono, pderiv(n, i)), pmul(n, pderiv(Smono, i))))))
        if mls_to_poly(fam["cExp"][j]) != want:
            bad.append("cExp %d != the chart bracket" % j)
    if mls_to_poly(fam["f2Exp"]) != pmul(F, F):
        bad.append("f2Exp != F^2")
    if bad:
        problem(where, "the multiplier definitions of the file do not match the "
                "platform's polynomials: %s" % "; ".join(bad))
    else:
        print("  %s: nExp, hExp, h2Exp 0..4, cExp 0..4 and f2Exp of the file equal the "
              "platform's normal F, (normal F)^2 S, normal F S d_i F, the chart bracket "
              "and F^2" % where)
    return not bad


def check_chart_expansion(J, lean, mons, nsample=40):
    """The files' chartDivergence_eq lemma: the platform's chartDivergence must
    equal the expansion in terms of the file's multipliers."""
    where = "J%d/chartDivergence_eq" % J
    F = platform_F()
    Smono = mono(lean["defs"]["expS"][0][0])
    expF = lean["defs"]["expF"]
    expS = lean["defs"]["expS"]
    fam = families(expF, expS)
    hExp = mls_to_poly(fam["hExp"])
    h2 = [mls_to_poly(fam["h2Exp"][j]) for j in range(5)]
    cE = [mls_to_poly(fam["cExp"][j]) for j in range(5)]
    pre = chart_precompute(F, Smono)
    bad = 0
    sample = mons[::max(1, len(mons) // nsample)][:nsample]
    for j in range(5):
        i, T1, T2, B = pre[j]
        for m in sample:
            plat = {}
            if m[i]:
                plat = padd(plat, pscalar_shift(T1, ssub(m, sunit(i)), m[i]))
            if m[0]:
                plat = padd(plat, pscalar_shift(T2, ssub(m, sunit(0)), -m[0]))
            plat = padd(plat, pscalar_shift(B, m, 1))
            wk = mono(m)
            file_exp = {}
            di = pderiv(wk, j + 1)
            d0 = pderiv(wk, 0)
            if di:
                file_exp = padd(file_exp, pmul(hExp, di))
            if d0:
                file_exp = padd(file_exp, pneg(pmul(h2[j], d0)))
            file_exp = padd(file_exp, pmul(cE[j], wk))
            if file_exp != plat:
                bad += 1
    if bad:
        problem(where, "%d chart columns disagree with the file's expansion "
                "chartDivergence_eq" % bad)
    else:
        print("  %s: on %d sampled (slot, monomial) pairs the platform's chartDivergence "
              "equals the file's multiplier expansion"
              % (where, 5 * len(sample)))
    return not bad


# --------------------------------------------------------------------------
#  main
# --------------------------------------------------------------------------

def main():
    t0 = time.time()
    deep = "--deep" in sys.argv
    print("independent_check2.py -- independent verification of card 3f8b747a")
    print("root      : %s" % ROOT)
    print("python    : %s" % sys.version.split()[0])
    print("started   : %s" % time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime()))
    print("mode      : %s" % ("DEEP (every degree-10 monomial in every slot)"
                              if deep else "standard (character-restricted W slots)"))

    # ---------------------------------------------------------------- load
    section("0. ARTEFACTS")
    leans, certs = {}, {}
    for J in range(10):
        p = os.path.join(GEN, "Sol_mon_J%d.lean" % J)
        leans[J] = parse_lean(p)
        certs[J], _ = json_rows(os.path.join(CERT, "shadow_J%d.json" % J))
        print("  %-28s %8d bytes   %5d activity lemmas   %4d rows"
              % (os.path.basename(p), os.path.getsize(p),
                 len(leans[J]["activity"]), len(leans[J]["defs"].get("rows", []))))
    combined_path = os.path.join(GEN, "Sol_monomials.lean")
    combined = parse_lean(combined_path)
    comb_defs = defs_by_namespace(combined["text"])
    print("  %-28s %8d bytes   %5d activity lemmas"
          % (os.path.basename(combined_path), os.path.getsize(combined_path),
             len(combined["activity"])))
    template = parse_lean(TEMPLATE)
    print("  %-28s %8d bytes   %5d activity lemmas   %4d rows"
          % (os.path.basename(TEMPLATE), os.path.getsize(TEMPLATE),
             len(template["activity"]), len(template["defs"].get("rows", []))))
    print("  loaded in %.1fs" % (time.time() - t0))

    # ------------------------------------------------------- check 1
    section("1. TRANSCRIPTION CHECK (file rows vs certificate table)")
    t = time.time()
    scalars = {}
    for J in range(10):
        lean = leans[J]
        cert = certs[J]
        jrows = [(tuple(int(x) for x in r["exp"]), Fraction(r["w"]))
                 for r in cert["cert_rows"]]
        if J == 3:
            # the prover used the RAW table of the older template for J = 3
            raw = template["defs"]["rows"]
            scalars[J] = check_transcription(J, lean, raw, note="(vs the raw table of "
                                 "Sol_X2Cubed_template.lean)")
            check_transcription(J, lean, jrows,
                                note="(vs shadow_J3.json, the DIFFERENT certificate of "
                                     "the same monomial)", informational=True)
        else:
            scalars[J] = check_transcription(J, lean, jrows)
        Sexp = tuple(cert["S_exp"])
        fileS = lean["defs"]["expS"]
        if len(fileS) != 1:
            problem("J%d/expS" % J, "expS is not a single monomial")
        else:
            if fileS[0][0] != Sexp:
                problem("J%d/expS" % J, "expS = %s but the certificate says S_exp = %s"
                        % (fileS[0][0], Sexp))
            if lean["s_eq"] != Sexp:
                problem("J%d/S_eq" % J, "the S_eq lemma states the monomial %s, expected %s"
                        % (lean["s_eq"], Sexp))
            if fileS[0][1] != 1:
                problem("J%d/expS" % J, "expS has coefficient %s" % fileS[0][1])
        if not mls_equal(lean["defs"]["expF"], list(platform_F().items())):
            problem("J%d/expF" % J, "expF does not match the platform's F")
        if not mls_equal(lean["defs"]["expSrc"], list(platform_sparseSource().items())):
            problem("J%d/expSrc" % J, "expSrc does not match the platform's sparseSource")
    for J in range(10):
        d = comb_defs.get("Monomial_J%d" % J, {})
        for nm in ("rows", "expF", "expS", "expSrc"):
            if nm not in d:
                problem("combined/Monomial_J%d" % J, "no def %s in the namespace" % nm)
            elif not mls_equal(d[nm], leans[J]["defs"][nm]):
                problem("combined/Monomial_J%d" % J,
                        "the combined file's %s differs from Sol_mon_J%d.lean" % (nm, J))
    CHECK_TIMES["1 transcription"] = time.time() - t
    print("  [%.1fs]" % CHECK_TIMES["1 transcription"])

    # ------------------------------------------------------- check 2
    section("2. ACTIVITY-LEMMA CHECK (every contrib/contrib0 lemma vs my model)")
    t = time.time()
    total_lemmas = total_bad = 0
    for J in range(10):
        lean = leans[J]
        fam = families(lean["defs"]["expF"], lean["defs"]["expS"])
        n, b = check_activity(J, lean, fam, "Sol_mon_J%d" % J)
        total_lemmas += n
        total_bad += b
    comb_fams = {}
    for J in range(10):
        d = comb_defs.get("Monomial_J%d" % J)
        if d and "expF" in d:
            comb_fams[J] = families(d["expF"], d["expS"])
    for a in combined["activity"]:
        ns = a["ns"] or ""
        if not ns.startswith("Monomial_J"):
            problem("combined/%s" % a["name"], "activity lemma outside a Monomial_J namespace")
            continue
        J = int(ns.split("Monomial_J")[1])
        mine, stated = model_contrib(a, comb_fams[J])
        total_lemmas += 1
        if not same_list(mine, stated):
            total_bad += 1
            if total_bad <= 5:
                problem("combined/%s" % a["name"],
                        "activity list mismatch\n    model  : %r\n    file   : %r"
                        % (mine[:6], stated[:6]))
        if a["tail"] != ":= by rfl":
            problem("combined/%s" % a["name"], "not closed by rfl: %r" % a["tail"])
    print("  combined file: %d activity lemmas re-checked inside the ten namespaces"
          % len(combined["activity"]))
    print("  TOTAL %d activity lemmas checked, %d mismatching" % (total_lemmas, total_bad))
    CHECK_TIMES["2 activity lemmas"] = time.time() - t
    print("  [%.1fs]" % CHECK_TIMES["2 activity lemmas"])

    # ------------------------------------------------------- check 3
    section("3. CLOSING CHECK (platform scale, exact rational arithmetic)")
    t = time.time()
    mons = degree10_monomials()
    print("  degree-10 monomials in 6 variables: %d" % len(mons))
    nchar = 0
    for j in range(5):
        c = sum(1 for m in mons if char_of(m) == numerator_character(j))
        nchar += c
        print("    j=%d  numeratorCharacter = %d   %4d monomials"
              % (j, numerator_character(j), c))
    print("  total W columns (character-restricted): %d" % nchar)
    for J in range(10):
        check_closing(J, leans[J], mons, deep=deep)
    CHECK_TIMES["3 closing"] = time.time() - t
    print("  [%.1fs]" % CHECK_TIMES["3 closing"])

    section("3b. THE FILES' MULTIPLIERS AGAINST THE PLATFORM'S POLYNOMIALS")
    t = time.time()
    for J in range(10):
        check_multiplier_identities(J, leans[J])
        check_chart_expansion(J, leans[J], mons)
    CHECK_TIMES["3b multipliers"] = time.time() - t
    print("  [%.1fs]" % CHECK_TIMES["3b multipliers"])
    print("  [%.1fs]" % CHECK_TIMES["3 closing"])

    # ------------------------------------------------------- check 4
    section("4. VALUE CROSS-CHECK (Lean closing number vs certificate file)")
    t = time.time()
    for J in range(10):
        check_value(J, leans[J], certs[J], scalars[J],
                     used_rows=(template["defs"]["rows"] if J == 3 else None))
    CHECK_TIMES["4 value"] = time.time() - t
    print("  [%.1fs]" % CHECK_TIMES["4 value"])

    # ------------------------------------------------------- probes
    section("P. ADVERSARIAL PROBES (model scale, tightness)")
    t = time.time()
    for J in range(10):
        check_model_scale(J, leans[J], mons)
    for J in range(10):
        check_perturbation(J, leans[J], mons)
    CHECK_TIMES["P probes"] = time.time() - t
    print("  [%.1fs]" % CHECK_TIMES["P probes"])

    # ------------------------------------------------------- check 5
    section("5. FILE-LEVEL CHECKS")
    t = time.time()
    files = [("Sol_mon_J%d.lean" % J, leans[J]["text"]) for J in range(10)]
    files.append(("Sol_monomials.lean", combined["text"]))
    for name, txt in files:
        hits = check_banned(txt)
        if hits:
            for ln, what, line in hits[:5]:
                problem(name + ":%d" % ln, "%s found: %s" % (what, line))
        else:
            print("  %-22s no sorry / no admit / no axiom declaration" % name)
    with open(STATEMENT, "r", encoding="utf-8") as fh:
        card_text = fh.read()
    m = re.search(r"^theorem\s+(\S+)\s*:", card_text, re.M)
    card_stmt = theorem_statement(card_text, m.group(1))
    root_stmt = theorem_statement(combined["text"], "solution")
    if card_stmt is None or root_stmt is None:
        problem("statement", "could not extract the statements")
    else:
        a, b = norm_stmt(card_stmt), norm_stmt(root_stmt)
        if a != b:
            i = first_difference(a, b)
            problem("root theorem", "the root theorem's statement is NOT character-for-"
                    "character the card statement; first difference at character %d:\n"
                    "    card : ...%s...\n    root : ...%s..."
                    % (i, a[max(0, i - 40):i + 60], b[max(0, i - 40):i + 60]))
        else:
            print("  root theorem statement == card statement (modulo the name and proof)")
        cdisj = disjunction_of(card_stmt)
        rdisj = disjunction_of(root_stmt)
        if cdisj != rdisj:
            problem("root theorem", "the ten disjuncts differ from the card statement")
        else:
            print("  the ten disjuncts: %s" % ", ".join(
                "X" + "*X".join("%d^%d" % (i, v) for i, v in enumerate(d) if v)
                for d in cdisj))
        cpre, _, ctail = card_parts(card_stmt)
        nbranch = len(re.findall(r"^theorem\s+no_solution\b", combined["text"], re.M))
        print("  branches in the combined file: %d" % nbranch)
        if nbranch != 10:
            problem("combined", "expected 10 branch theorems, found %d" % nbranch)
        for k, mm in enumerate(re.finditer(r"^theorem\s+no_solution\b",
                                           combined["text"], re.M)):
            j = find_proof_sep(combined["text"], mm.start())
            stmt = combined["text"][mm.start():j]
            bpre, bmono_txt, btail = branch_parts(stmt)
            bexp = parse_monomial_expr(bmono_txt)
            if bexp != cdisj[k]:
                problem("branch J%d" % k, "the branch proves the monomial %s, the card's "
                        "disjunct %d is %s" % (bexp, k, cdisj[k]))
            if norm_stmt(bpre) != norm_stmt(cpre):
                problem("branch J%d" % k, "the branch's hypothesis prefix differs from "
                        "the card statement")
            if norm_stmt(btail) != norm_stmt(ctail):
                problem("branch J%d" % k, "the branch's remaining hypotheses differ from "
                        "the card statement")
        for J in range(10):
            st = theorem_statement(leans[J]["text"], "solution")
            if st is None:
                problem("Sol_mon_J%d.lean" % J, "no theorem solution")
                continue
            bpre, bmono_txt, btail = branch_parts(st)
            bexp = parse_monomial_expr(bmono_txt)
            if bexp != cdisj[J]:
                problem("Sol_mon_J%d.lean" % J, "the file proves the monomial %s, expected %s"
                        % (bexp, cdisj[J]))
            if norm_stmt(btail) != norm_stmt(ctail):
                problem("Sol_mon_J%d.lean" % J, "the hypotheses differ from the card statement")
        apps = re.findall("exact Monomial_J(\\d+)\\.no_solution \u27e8([^\u27e9]*)\u27e9",
                          combined["text"])
        if len(apps) != 10:
            problem("root theorem", "found %d branch applications, expected 10" % len(apps))
        for k, (jj, args) in enumerate(apps):
            want = "S, W, Q, hk%d, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq" % k
            got = " ".join(args.split())
            if jj != str(k):
                problem("root theorem", "application %d calls Monomial_J%s" % (k, jj))
            if got != want:
                problem("root theorem", "application %d has hypotheses %r, expected %r"
                        % (k, got, want))
        if apps:
            print("  the ten branches are applied to the ten disjuncts, in order, "
                  "with hk0..hk9 and h1..h9, heq")
    CHECK_TIMES["5 file level"] = time.time() - t
    print("  [%.1fs]" % CHECK_TIMES["5 file level"])

    # ------------------------------------------------------- report
    section("SUMMARY")
    for k, v in CHECK_TIMES.items():
        print("  %-40s %6.1f s" % (k, v))
    print("  %-40s %6.1f s" % ("TOTAL", time.time() - t0))
    if PROBLEMS:
        print()
        print("  %d PROBLEM(S) FOUND:" % len(PROBLEMS))
        for where, msg in PROBLEMS:
            print("   - [%s] %s" % (where, msg))
        print()
        print("VERDICT: FAIL")
        return 1
    print()
    print("  no problem found")
    print()
    print("VERDICT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
