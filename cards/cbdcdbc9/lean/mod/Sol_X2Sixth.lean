import Sol_X2Sixth_close

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

noncomputable section

open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial
open scoped BigOperators


/-! ### The theorem. -/

theorem HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible :
    ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S = (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (6 : ℕ) ∧
      S ≠ 0 ∧ S.IsHomogeneous 6 ∧ S.totalDegree = 6 ∧
      IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (6 + 7)) ∧
      Q.IsHomogeneous (2 * 6 + 4) ∧
      IsCharacter 0 (S : AmbientPoly 5) ∧
      IsCharacter 1 (Q : AmbientPoly 5) ∧
      (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) ∧
      gradedLinear S W Q = gradedInhomogeneous S:= by
  rintro ⟨S, W, Q, hS, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq⟩
  have hEq :
      cast5 (gradedLinear ((MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (6 : ℕ)) W Q)
        = cast5 (gradedInhomogeneous ((MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (6 : ℕ))) := by
    rw [← hS]
    exact heq
  have hpsi := congrArg psi hEq
  have hgl :
      cast5 (gradedLinear ((MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (6 : ℕ)) W Q)
        = cast5 (chartDivergence ((MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (6 : ℕ)) W)
          - F5 ^ 2 * (cast5 Q) := by
    simp only [gradedLinear]
    rfl
  rw [hgl] at hpsi
  rw [psi_sub] at hpsi
  have hc :
      psi (cast5 (chartDivergence ((MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (6 : ℕ)) W)) = 0 :=
    psi_chartDivergence W
  have hf : psi (F5 ^ 2 * (cast5 Q)) = 0 := by
    rw [← f2Exp_eq]
    exact psi_F2_mul (cast5 Q)
  rw [hc, hf] at hpsi
  rw [psi_cast5] at hpsi
  rw [psi_inhomogeneous] at hpsi
  have hz : (0 : ℂ) = -9060649230902778803412472624834853305829578527118920612028148953366645546036994465986724434174757462789849864519217315840000 := by
    simpa using hpsi
  exact absurd hz (by norm_num)
#check HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible
#print axioms HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible
