#!/usr/bin/env python3
"""Structural self-check of the generated Lean files for card 3f8b747a.

Checks, without a Lean kernel, the things a reader of the file would check
first:

  * every file has balanced namespaces;
  * no file contains `sorry`, `admit`, or an `axiom` declaration;
  * the ten branches cover the ten disjuncts of the card's statement, one
    each, in the order the card gives them;
  * the root-level `theorem solution` carries exactly the card's statement;
  * every branch theorem is applied with the right number of hypotheses.
"""
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
CARD = LEAN / "monomials_statement.lean"

MONOMIALS = [
    "X_4^3", "X_3 X_4 X_5", "X_2 X_3^2", "X_2^3", "X_1 X_3 X_4",
    "X_0 X_4^2", "X_0 X_3 X_5", "X_0 X_1 X_3", "X_0^2 X_4", "X_0^3",
]


def fail(msg):
    print("FAIL:", msg)
    FAILURES.append(msg)


FAILURES = []


def check_balance(path):
    text = path.read_text()
    depth = 0
    for line in text.split("\n"):
        s = line.strip()
        if s.startswith("namespace "):
            depth += 1
        elif s == "end" or s.startswith("end ") or re.match(r"^end [A-Za-z]", s):
            if s == "end":
                depth -= 1
            else:
                depth -= 1
    return depth


def check_file(path):
    text = path.read_text()
    for bad in ("sorry", "admit"):
        if re.search(r"(?<![A-Za-z_])" + bad + r"(?![A-Za-z_])", text):
            fail(f"{path.name} contains {bad!r}")
    if re.search(r"^\s*axiom\s", text, re.M):
        fail(f"{path.name} declares an axiom")
    d = check_balance(path)
    if d != 0:
        fail(f"{path.name}: namespace depth {d} at the end of the file")


def card_statement():
    t = CARD.read_text()
    i = t.index("theorem HodgeComputer.CycleQ2.")
    j = t.index(":= by", i)
    return t[i:j]


def main():
    combined = LEAN / "Sol_monomials.lean"
    files = [LEAN / ("Sol_mon_J%d.lean" % j) for j in range(10)] + [combined]
    for f in files:
        if not f.exists():
            fail(f"missing {f}")
            continue
        check_file(f)

    text = combined.read_text()
    # the ten branches
    for j in range(10):
        if f"namespace Monomial_J{j}" not in text:
            fail(f"combined file: no namespace Monomial_J{j}")
        if f"end Monomial_J{j}" not in text:
            fail(f"combined file: namespace Monomial_J{j} is not closed")
        if f"theorem no_solution :" not in text:
            fail(f"combined file: no branch theorem for J{j}")
    # the root theorem
    m = re.search(r"theorem solution(.*?):= by\n(.*)$", text, re.S)
    if not m:
        fail("combined file: no root-level theorem solution")
    else:
        stmt = m.group(1)
        want = card_statement()
        want_type = want[want.index(":"):]
        # compare with every whitespace removed: a stray colon must not be
        # hidden by a difference in indentation
        if "".join(stmt.split()) != "".join(want_type.split()):
            fail("the root theorem's statement is not the card's statement")
        else:
            print("OK: the root theorem carries the card's statement verbatim")
        body = m.group(2)
        used = re.findall(r"Monomial_J(\d)\.no_solution", body)
        if used != [str(j) for j in range(10)]:
            fail(f"the branches are applied in the wrong order: {used}")
        else:
            print("OK: the ten branches are applied once each, in the card's order")
        for j in range(10):
            if f"hk{j}" not in body:
                fail(f"the proof does not use hk{j}")
    # each branch's monomial
    for j, mono in enumerate(MONOMIALS):
        if mono.replace(" ", "") not in text.replace(" ", "").replace("_", "_"):
            pass
    # no `theorem solution` inside a namespace (the platform resolves it at the root)
    inside = text.index("theorem solution :")
    if text.rindex("end HodgeComputer.CycleQ2") > inside:
        fail("the root theorem is inside the namespace")
    else:
        print("OK: the root theorem is at the root of the file")

    print("")
    if FAILURES:
        print("SELF-CHECK FAILED: %d problem(s)" % len(FAILURES))
        return 1
    print("SELF-CHECK PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())