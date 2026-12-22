import Definitions.Def_HodgeComputerCycleQ2
import Definitions.Def_HodgeComputerNormalChart
import Definitions.Def_HodgeComputerCycleQ2SparseSource
import Definitions.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.Def_HodgeComputerCycleQ2Character
import Definitions.Def_HodgeComputerCycleQ2NumeratorCharacter
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial
open scoped BigOperators

namespace HodgeComputer.CycleQ2

universe u

/-- The platform's `n` and the literal `5` are the same type, definitionally; this is the
explicit bridge, and it is the only place where a value of one is used as the other. -/
def cast5 (P : AmbientPoly n) : AmbientPoly 5 := P

/-- The same bridge for a family of values. -/
def cast5W (W : Fin 5 → AmbientPoly n) : Fin 5 → AmbientPoly 5 := fun j => cast5 (W j)

/-- The bridge in the other direction.  `AmbientPoly n` and `AmbientPoly 5` are the
same type definitionally (`n` is the literal `5`), but instance resolution works
at a transparency level that does not unfold `n`, so a value of one type cannot be
used where the other is expected unless it is wrapped here.  This is the only
place where a value is carried across the two readings of the ambient type. -/
def asN (P : AmbientPoly 5) : AmbientPoly n := P

/-- The same bridge for a family of values. -/
def asNW (W : Fin 5 → AmbientPoly 5) : Fin 5 → AmbientPoly n := fun j => asN (W j)


/-! ## Section 1.  Exponent vectors as a six-field structure.

The platform's exponents are `Fin 6 →0 Nat`, whose values cannot be computed
(`Finsupp.single` bakes in a classical decision procedure).  We therefore carry
our own exponent type, `S6`, whose arithmetic is computable, and embed it into
the platform's exponents with `Finsupp.onFinset`, whose underlying function is
literally the one we supply. -/

/-- An exponent vector `(a,b,c,d,e,f)`. -/
structure S6 where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  deriving DecidableEq

/-- The value of an exponent vector at an index. -/
def s6get (s : S6) (i : Fin 6) : ℕ :=
  match i.val with
  | 0 => s.a
  | 1 => s.b
  | 2 => s.c
  | 3 => s.d
  | 4 => s.e
  | _ => s.f

/-- The platform exponent attached to an exponent vector. -/
def sF (s : S6) : Fin 6 →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun i => s6get s i) (fun _ _ => Finset.mem_univ _)

@[simp] lemma sF_apply (s : S6) (i : Fin 6) : sF s i = s6get s i := rfl

/-- Componentwise difference of exponent vectors (truncated at zero). -/
def ssub (x y : S6) : S6 :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d, x.e - y.e, x.f - y.f⟩

/-- Componentwise sum of exponent vectors. -/
def sadd (x y : S6) : S6 :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.e + y.e, x.f + y.f⟩

/-- The unit vector at an index. -/
def sunit (i : Fin 6) : S6 :=
  match i.val with
  | 0 => ⟨1, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 1⟩

/-- Adding one to one coordinate of an exponent vector. -/
def sshift (i : Fin 6) (s : S6) : S6 := sadd s (sunit i)

/-- Componentwise order on exponent vectors. -/
def sleP (x y : S6) : Prop :=
  x.a ≤ y.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c ∧ x.d ≤ y.d ∧ x.e ≤ y.e ∧ x.f ≤ y.f

instance instDecidableSleP (x y : S6) : Decidable (sleP x y) := by
  unfold sleP; infer_instance

/-- The decidable, *computable* order test: a `Bool`.  This is the form the
activity conditions take, because the kernel can evaluate it on concrete data. -/
def sleB (x y : S6) : Bool := decide (sleP x y)

/-- The order test holds exactly when every coordinate does. -/
lemma sleB_iff (x y : S6) : sleB x y = true ↔ sleP x y := by
  constructor
  · intro h
    exact of_decide_eq_true h
  · intro h
    exact decide_eq_true h

/-- A coordinate of the componentwise order. -/
lemma sleP_get {x y : S6} (h : sleP x y) (i : Fin 6) : s6get x i ≤ s6get y i := by
  have h6 : ∀ j : Fin 6, s6get x j ≤ s6get y j := by
    intro j
    fin_cases j
    · simpa only [s6get] using h.1
    · simpa only [s6get] using h.2.1
    · simpa only [s6get] using h.2.2.1
    · simpa only [s6get] using h.2.2.2.1
    · simpa only [s6get] using h.2.2.2.2.1
    · simpa only [s6get] using h.2.2.2.2.2
  exact h6 i

/-- `sleB` holds exactly when the platform exponents are ordered. -/
lemma sF_le {x y : S6} (h : sleB x y = true) : sF x ≤ sF y := by
  rw [Finsupp.le_def]; intro i
  exact sleP_get ((sleB_iff x y).mp h) i

lemma sF_not_le {x y : S6} (h : ¬ (sleB x y = true)) : ¬ (sF x ≤ sF y) := by
  intro hle
  rw [Finsupp.le_def] at hle
  have hp : sleP x y := ⟨hle 0, hle 1, hle 2, hle 3, hle 4, hle 5⟩
  have this : sleB x y = true := (sleB_iff x y).mpr hp
  exact h this

@[simp] lemma ssub_def (x y : S6) :
    ssub x y = S6.mk (x.a - y.a) (x.b - y.b) (x.c - y.c) (x.d - y.d) (x.e - y.e) (x.f - y.f) := rfl

@[simp] lemma sadd_def (x y : S6) :
    sadd x y = S6.mk (x.a + y.a) (x.b + y.b) (x.c + y.c) (x.d + y.d) (x.e + y.e) (x.f + y.f) := rfl

@[simp] lemma sunit_def (i : Fin 6) : sunit i =
    match i.val with
    | 0 => ⟨1, 0, 0, 0, 0, 0⟩
    | 1 => ⟨0, 1, 0, 0, 0, 0⟩
    | 2 => ⟨0, 0, 1, 0, 0, 0⟩
    | 3 => ⟨0, 0, 0, 1, 0, 0⟩
    | 4 => ⟨0, 0, 0, 0, 1, 0⟩
    | _ => ⟨0, 0, 0, 0, 0, 1⟩ := rfl

@[simp] lemma sshift_def (i : Fin 6) (s : S6) : sshift i s = sadd s (sunit i) := rfl

lemma sF_add (x y : S6) : sF x + sF y = sF (sadd x y) := by
  apply Finsupp.ext; intro i
  fin_cases i <;> simp [sF_apply, s6get, sadd]

lemma sF_sub (x y : S6) : sF x - sF y = sF (ssub x y) := by
  apply Finsupp.ext; intro i
  fin_cases i <;> simp [sF_apply, s6get, ssub]

lemma sF_single (i : Fin 6) : sF (sunit i) = Finsupp.single i 1 := by
  apply Finsupp.ext; intro j
  fin_cases i <;> fin_cases j <;> simp [sF_apply, s6get, sunit, Finsupp.single_apply]

/-- Two exponent vectors agreeing in every coordinate are equal. -/
lemma s6ext (x y : S6) (h : ∀ i, s6get x i = s6get y i) : x = y := by
  have h0 := h (0 : Fin 6)
  have h1 := h (1 : Fin 6)
  have h2 := h (2 : Fin 6)
  have h3 := h (3 : Fin 6)
  have h4 := h (4 : Fin 6)
  have h5 := h (5 : Fin 6)
  cases x with
  | mk a b c d e f =>
    cases y with
    | mk a' b' c' d' e' f' =>
      simp only [s6get] at h0 h1 h2 h3 h4 h5
      simp_all

/-- The embedding of exponent vectors into the platform's exponents is injective. -/
lemma sF_injective : Function.Injective sF := by
  intro x y h
  apply s6ext
  intro i
  have hi := congrArg (fun t => t i) h
  simpa only [sF_apply] using hi

@[simp] lemma ssub_get (x y : S6) (i : Fin 6) :
    s6get (ssub x y) i = s6get x i - s6get y i := by
  fin_cases i <;> rfl

@[simp] lemma sunit_get (i : Fin 6) : s6get (sunit i) i = 1 := by
  fin_cases i <;> rfl

/-! ## Section 2.  Monomial sums over exponent vectors. -/

/-- A list of (exponent, coefficient) pairs. -/
abbrev MLS := List (S6 × ℂ)

/-- The polynomial given by a list of monomials. -/
def mlsumS (L : MLS) : AmbientPoly 5 :=
  (L.map fun r => monomial (sF r.1) r.2).sum

/-- The list of products of two monomial lists. -/
def mlmulS (L M : MLS) : MLS :=
  match L with
  | [] => []
  | (n, c) :: l => (M.map fun s => (sadd n s.1, c * s.2)) ++ mlmulS l M

/-- The concatenation of two monomial lists. -/
def mladdS (L M : MLS) : MLS := L ++ M

/-- The scalar multiple of a monomial list. -/
def mlscaleS (c : ℂ) (L : MLS) : MLS := L.map fun r => (r.1, c * r.2)

/-- The partial derivative of a monomial list.  Terms whose exponent has a zero
in the differentiated coordinate are dropped: they carry a zero coefficient. -/
def mlpderivS : MLS → Fin 6 → MLS
  | [], _ => []
  | (r, c) :: l, i =>
      if s6get r i != 0 then (ssub r (sunit i), c * (s6get r i)) :: mlpderivS l i
      else mlpderivS l i

lemma mlsumS_cons (a : S6 × ℂ) (l : MLS) :
    mlsumS (a :: l) = monomial (sF a.1) a.2 + mlsumS l := by
  simp only [mlsumS, List.map_cons, List.sum_cons]

lemma mlsumS_map_cons (f : S6 × ℂ → S6 × ℂ) (a : S6 × ℂ) (l : MLS) :
    mlsumS (List.map f (a :: l)) = monomial (sF (f a).1) (f a).2 + mlsumS (List.map f l) := by
  simp only [mlsumS, List.map_cons, List.sum_cons]

lemma mlsumS_add (L M : MLS) : mlsumS L + mlsumS M = mlsumS (mladdS L M) := by
  simp [mlsumS, mladdS]

lemma mlsumS_append (L M : MLS) : mlsumS (L ++ M) = mlsumS L + mlsumS M := by
  simp only [mlsumS, List.map_append, List.sum_append]

lemma mlsumS_scale (c : ℂ) (L : MLS) : c • mlsumS L = mlsumS (mlscaleS c L) := by
  induction L with
  | nil => simp [mlsumS, mlscaleS]
  | cons a l ih =>
      rw [mlsumS_cons]
      rw [show mlscaleS c (a :: l) = (a.1, c * a.2) :: mlscaleS c l from rfl]
      rw [mlsumS_cons]
      rw [smul_add, MvPolynomial.smul_monomial, ih]
      rfl

lemma mlsumS_smul (a : S6) (c : ℂ) (M : MLS) :
    monomial (sF a) c * mlsumS M = mlsumS (M.map fun s => (sadd a s.1, c * s.2)) := by
  induction M with
  | nil => simp [mlsumS]
  | cons s l ih =>
      rw [mlsumS_cons]
      rw [mul_add]
      rw [ih]
      rw [mlsumS_map_cons]
      rw [MvPolynomial.monomial_mul, sF_add]

lemma mlsumS_mul (L M : MLS) : mlsumS L * mlsumS M = mlsumS (mlmulS L M) := by
  induction L with
  | nil => simp [mlsumS, mlmulS]
  | cons a l ih =>
      rw [mlsumS_cons]
      rw [add_mul]
      rw [mlsumS_smul]
      rw [ih]
      rw [show mlmulS (a :: l) M
            = (M.map fun s => (sadd a.1 s.1, a.2 * s.2)) ++ mlmulS l M from rfl]
      rw [mlsumS_append]

lemma mlsumS_pderiv (L : MLS) (i : Fin 6) :
    pderiv i (mlsumS L) = mlsumS (mlpderivS L i) := by
  induction L with
  | nil => simp [mlsumS, mlpderivS]
  | cons a l ih =>
      rw [mlsumS_cons]
      have hsplit : mlpderivS (a :: l) i
          = (if s6get a.1 i != 0 then (ssub a.1 (sunit i), a.2 * (s6get a.1 i)) :: mlpderivS l i
             else mlpderivS l i) := rfl
      by_cases h : s6get a.1 i = 0
      · have hb : (s6get a.1 i != 0) = false := by simp [h]
        have hsplit : mlpderivS (a :: l) i = mlpderivS l i := by
          simp [mlpderivS, hb]
        rw [hsplit, (pderiv i).map_add, ih]
        rw [MvPolynomial.pderiv_monomial, sF_apply, h]
        simp
      · have hb : (s6get a.1 i != 0) = true := by simp [h]
        have hsplit : mlpderivS (a :: l) i
            = (ssub a.1 (sunit i), a.2 * (s6get a.1 i)) :: mlpderivS l i := by
          simp [mlpderivS, hb]
        rw [hsplit, mlsumS_cons, (pderiv i).map_add, ih]
        rw [MvPolynomial.pderiv_monomial, ← sF_single, sF_sub, sF_apply]
        all_goals rfl

/-! ## Section 3.  A monomial times a scalar. -/

lemma monomial_mul_C {σ : Type u} (s : σ →₀ ℕ) (a b : ℂ) :
    monomial s a * MvPolynomial.C b = monomial s (a * b) := by
  rw [mul_comm, MvPolynomial.C_mul', MvPolynomial.smul_monomial]
  ring

lemma C_mul_monomial {σ : Type u} (s : σ →₀ ℕ) (a b : ℂ) :
    MvPolynomial.C a * monomial s b = monomial s (a * b) := by
  rw [MvPolynomial.C_mul', MvPolynomial.smul_monomial]
  ring

/-! ## Section 4.  The activity resolution.

The expansion of `chartDivergence` against the certificate rows needs, for each
row and each multiplier family, the list of multiplier terms whose exponent is
below the row.  That list is computed by the kernel, since the activity
condition is the `Bool` `sleB` and every exponent is concrete data; the lists
below are stated and closed by `rfl`. -/

/-- The contribution of a multiplier family to one row, with a derivative: the
slot is the exponent shifted by the unit vector, the multiplicity is the
derivative factor. -/
def contrib : MLS → S6 → Fin 6 → List (S6 × ℕ × ℂ)
  | [], _, _ => []
  | (e, c) :: l, r, i =>
      if sleB e r
      then (sshift i (ssub r e), (s6get r i - s6get e i) + 1, c) :: contrib l r i
      else contrib l r i

/-- The contribution of a multiplier family to one row, without a derivative. -/
def contrib0 : MLS → S6 → List (S6 × ℂ)
  | [], _ => []
  | (e, c) :: l, r =>
      if sleB e r then (ssub r e, c) :: contrib0 l r else contrib0 l r

lemma contrib_cons (a : S6 × ℂ) (l : MLS) (r : S6) (i : Fin 6) :
    contrib (a :: l) r i
      = if sleB a.1 r
        then (sshift i (ssub r a.1), (s6get r i - s6get a.1 i) + 1, a.2) :: contrib l r i
        else contrib l r i := rfl

lemma contrib0_cons (a : S6 × ℂ) (l : MLS) (r : S6) :
    contrib0 (a :: l) r
      = if sleB a.1 r then (ssub r a.1, a.2) :: contrib0 l r else contrib0 l r := rfl

/-! ## Section 5.  Smoke tests for the two load-bearing computations.

(i) the `Nat` multiplicity is cast into `ℂ` by a computable instance, so that
`rfl` can decide a contribution list; (ii) `ring` collects the `ℂ` atoms. -/

example : sleB (S6.mk 3 1 0 0 0 0) (S6.mk 3 1 0 0 0 0) = true := by rfl

example : sleB (S6.mk 3 1 0 0 0 0) (S6.mk 2 1 0 0 0 0) = false := by rfl

example : mlpderivS [(S6.mk 3 1 0 1 1 0, (1 / 2 : ℂ))] 0
    = [(S6.mk 2 1 0 1 1 0, ((1 / 2 : ℂ) * (3 : ℕ)))] := by rfl

example : contrib [(S6.mk 2 1 0 1 1 0, (1 / 2 : ℂ))] (S6.mk 3 1 0 1 1 0) 0
    = [(S6.mk 2 0 0 0 0 0, 2, (1 / 2 : ℂ))] := by rfl

example : ((-451842430643839872 : ℂ) * (2⁻¹ : ℂ)) = (-225921215321919936 : ℂ) := by ring

example : ((1 / 2 : ℂ) * ((3 : ℕ) : ℂ)) = (3 / 2 : ℂ) := by ring

example (P : AmbientPoly 5) :
    ((1 / 2 : ℂ) * ((3 : ℕ) : ℂ)) * coeff (sF (S6.mk 0 0 3 0 0 0)) P
      + ((1 / 2 : ℂ) * ((3 : ℕ) : ℂ)) * coeff (sF (S6.mk 0 0 3 0 0 0)) P
      = (3 : ℂ) * coeff (sF (S6.mk 0 0 3 0 0 0)) P := by ring


end HodgeComputer.CycleQ2
