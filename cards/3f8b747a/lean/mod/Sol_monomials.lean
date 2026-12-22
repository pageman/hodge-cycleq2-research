import Sol_mon_J0
import Sol_mon_J1
import Sol_mon_J2
import Sol_mon_J3
import Sol_mon_J4
import Sol_mon_J5
import Sol_mon_J6
import Sol_mon_J7
import Sol_mon_J8
import Sol_mon_J9

set_option autoImplicit false

noncomputable section

open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial
open scoped BigOperators

/-! ## Section 8.  The disjunction over the ten monomials. -/

theorem solution
 :
    ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      (S = (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) ∨ S = (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ)) ∧
      S ≠ 0 ∧ S.IsHomogeneous 3 ∧ S.totalDegree = 3 ∧
      IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (3 + 7)) ∧
      Q.IsHomogeneous (2 * 3 + 4) ∧
      IsCharacter 0 (S : AmbientPoly 5) ∧
      IsCharacter 1 (Q : AmbientPoly 5) ∧
      (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) ∧
      gradedLinear S W Q = gradedInhomogeneous S  := by
  rintro ⟨S, W, Q, hS, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq⟩
  rcases hS with hk0 | hk1 | hk2 | hk3 | hk4 | hk5 | hk6 | hk7 | hk8 | hk9
  · exact Monomial_J0.no_solution ⟨S, W, Q, hk0, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq⟩
  · exact Monomial_J1.no_solution ⟨S, W, Q, hk1, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq⟩
  · exact Monomial_J2.no_solution ⟨S, W, Q, hk2, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq⟩
  · exact Monomial_J3.no_solution ⟨S, W, Q, hk3, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq⟩
  · exact Monomial_J4.no_solution ⟨S, W, Q, hk4, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq⟩
  · exact Monomial_J5.no_solution ⟨S, W, Q, hk5, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq⟩
  · exact Monomial_J6.no_solution ⟨S, W, Q, hk6, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq⟩
  · exact Monomial_J7.no_solution ⟨S, W, Q, hk7, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq⟩
  · exact Monomial_J8.no_solution ⟨S, W, Q, hk8, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq⟩
  · exact Monomial_J9.no_solution ⟨S, W, Q, hk9, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq⟩
