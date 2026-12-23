#!/usr/bin/env python3
"""Is the theorem statement in the modular statement module character-for-character
the card's statement (as printed in the package README and in the card's issue)?
"""
import re
from pathlib import Path

PKG = Path("/workspace/_hxn_work/worktrees/cbdcdbc9/cards/cbdcdbc9")
readme = (PKG / "README.md").read_text()
mod = (PKG / "lean" / "mod" / "Sol_X2Sixth.lean").read_text()
mono = (PKG / "lean" / "Sol_X2Sixth.lean").read_text()

NAME = "HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible"

def statement(text):
    """The theorem's statement: from 'theorem NAME' up to and including the last
    conjunct 'gradedLinear S W Q = gradedInhomogeneous S'."""
    i = text.index("theorem " + NAME)
    tail = "gradedLinear S W Q = gradedInhomogeneous S"
    j = text.index(tail, i) + len(tail)
    return text[i:j].strip()

s_readme = statement(readme)
s_mod = statement(mod)
s_mono = statement(mono)

norm = lambda s: re.sub(r"\s+", " ", s).strip()
print("README statement == mod statement :", norm(s_readme) == norm(s_mod))
print("README statement == monolith      :", norm(s_readme) == norm(s_mono))
print("mod statement == monolith         :", norm(s_mod) == norm(s_mono))
print()
print("the statement (from the modular statement module):")
print(s_mod)
print()
for k in ["S = (MvPolynomial.X (R := ℁) (2 : Fin 6)) ^ (6 : ℕ)",
          "S.IsHomogeneous 6",
          "S.totalDegree = 6",
          "IsRelPrime F S",
          "(W j).IsHomogeneous (6 + 7)",
          "Q.IsHomogeneous (2 * 6 + 4)",
          "IsCharacter 0 (S : AmbientPoly 5)",
          "IsCharacter 1 (Q : AmbientPoly 5)",
          "IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)",
          "gradedLinear S W Q = gradedInhomogeneous S"]:
    print("  %-58s present: %s" % (k, k in s_mod))
