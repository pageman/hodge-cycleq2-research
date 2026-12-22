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

-- Generated by _gen_s6.py : the certificate rows and the three base monomial sums.
set_option maxHeartbeats 1000000

/-- The 97 certificate rows: a degree-22 exponent and its weight. -/
def rows : List (S6 × ℂ) := [
  (S6.mk 0 0 1 2 0 19, (518806552214016 : ℂ)),
  (S6.mk 0 0 1 2 6 13, (15928271339904 : ℂ)),
  (S6.mk 0 0 1 8 0 13, (24271651565568 : ℂ)),
  (S6.mk 0 0 5 2 4 11, (-10892905920 : ℂ)),
  (S6.mk 0 0 5 2 10 5, (-43571623680 : ℂ)),
  (S6.mk 0 0 5 8 4 5, (32678717760 : ℂ)),
  (S6.mk 0 0 7 2 0 13, (-74331932919552 : ℂ)),
  (S6.mk 0 0 7 2 6 7, (-7964135669952 : ℂ)),
  (S6.mk 0 0 7 8 0 7, (-15928271339904 : ℂ)),
  (S6.mk 0 0 11 2 4 5, (54464529600 : ℂ)),
  (S6.mk 0 1 0 0 3 18, (1083299674116096 : ℂ)),
  (S6.mk 0 1 0 6 3 12, (-1083299674116096 : ℂ)),
  (S6.mk 0 1 2 0 5 14, (2438233670280 : ℂ)),
  (S6.mk 0 1 4 0 1 16, (-20061105076224 : ℂ)),
  (S6.mk 0 1 4 6 1 10, (10030552538112 : ℂ)),
  (S6.mk 0 1 4 6 7 4, (10030552538112 : ℂ)),
  (S6.mk 0 1 4 12 1 4, (5015276269056 : ℂ)),
  (S6.mk 0 1 6 6 3 6, (541649837058048 : ℂ)),
  (S6.mk 0 1 8 6 5 2, (243041700168 : ℂ)),
  (S6.mk 0 2 1 4 2 13, (-2786220923904 : ℂ)),
  (S6.mk 0 2 3 4 4 9, (-1671839377920 : ℂ)),
  (S6.mk 0 2 3 4 10 3, (5015195647488 : ℂ)),
  (S6.mk 0 2 5 4 6 5, (-3869835264 : ℂ)),
  (S6.mk 0 2 7 4 2 7, (-278628139008 : ℂ)),
  (S6.mk 0 2 9 4 4 3, (-6269155802496 : ℂ)),
  (S6.mk 0 3 0 2 5 12, (130714871040 : ℂ)),
  (S6.mk 0 3 6 2 5 6, (-65357435520 : ℂ)),
  (S6.mk 0 4 3 6 6 3, (-2925577823616 : ℂ)),
  (S6.mk 0 4 5 6 2 5, (-120366630457344 : ℂ)),
  (S6.mk 0 4 9 6 0 3, (7522914403584 : ℂ)),
  (S6.mk 0 5 0 4 1 12, (-661738680864 : ℂ)),
  (S6.mk 0 5 4 4 5 4, (967458816 : ℂ)),
  (S6.mk 0 5 6 4 1 6, (69657034752 : ℂ)),
  (S6.mk 0 5 8 4 3 2, (2089718600832 : ℂ)),
  (S6.mk 0 6 1 2 0 13, (3792445557120 : ℂ)),
  (S6.mk 0 7 4 6 1 4, (35106933883392 : ℂ)),
  (S6.mk 0 8 3 4 4 3, (5015034404352 : ℂ)),
  (S6.mk 1 0 0 3 2 16, (-11609505792 : ℂ)),
  (S6.mk 1 0 2 3 4 12, (-1160630723160 : ℂ)),
  (S6.mk 1 0 4 3 0 14, (-623478049590528 : ℂ)),
  (S6.mk 1 0 4 3 6 8, (13652804005632 : ℂ)),
  (S6.mk 1 0 4 3 12 2, (-22754673342720 : ℂ)),
  (S6.mk 1 0 4 9 6 2, (9101869337088 : ℂ)),
  (S6.mk 1 0 8 3 4 6, (-196072306560 : ℂ)),
  (S6.mk 1 0 10 3 0 8, (95569628039424 : ℂ)),
  (S6.mk 1 0 10 3 6 2, (31856542679808 : ℂ)),
  (S6.mk 1 1 1 1 1 17, (-59740863247008 : ℂ)),
  (S6.mk 1 1 1 7 7 5, (-221225990832 : ℂ)),
  (S6.mk 1 1 5 7 5 3, (1512903600 : ℂ)),
  (S6.mk 1 1 7 7 1 5, (30091657614336 : ℂ)),
  (S6.mk 1 2 0 5 4 10, (-10030552538112 : ℂ)),
  (S6.mk 1 2 0 5 10 4, (-10030552538112 : ℂ)),
  (S6.mk 1 2 0 11 4 4, (-15045828807168 : ℂ)),
  (S6.mk 1 2 2 5 6 6, (6751158338 : ℂ)),
  (S6.mk 1 2 4 5 2 8, (417939689088 : ℂ)),
  (S6.mk 1 2 4 5 8 2, (417939689088 : ℂ)),
  (S6.mk 1 2 6 5 4 4, (20061105076224 : ℂ)),
  (S6.mk 1 2 8 5 0 6, (-23219011584 : ℂ)),
  (S6.mk 1 2 10 5 2 2, (417939689088 : ℂ)),
  (S6.mk 1 3 1 3 3 11, (15479341056 : ℂ)),
  (S6.mk 1 3 1 3 9 5, (7739670528 : ℂ)),
  (S6.mk 1 3 3 3 5 7, (263149077888 : ℂ)),
  (S6.mk 1 3 3 3 11 1, (495340033536 : ℂ)),
  (S6.mk 1 3 3 9 5 1, (-58047738912 : ℂ)),
  (S6.mk 1 3 9 3 5 1, (147053600064 : ℂ)),
  (S6.mk 1 4 0 1 0 16, (3630968640 : ℂ)),
  (S6.mk 1 4 0 7 6 4, (-1815484320 : ℂ)),
  (S6.mk 1 5 1 5 5 5, (-60183315228672 : ℂ)),
  (S6.mk 1 5 3 5 1 7, (-104484922272 : ℂ)),
  (S6.mk 1 5 5 5 3 3, (-5015276269056 : ℂ)),
  (S6.mk 1 6 0 3 2 10, (-3869835264 : ℂ)),
  (S6.mk 1 6 0 3 8 4, (-1934917632 : ℂ)),
  (S6.mk 1 6 2 3 4 6, (-46438023168 : ℂ)),
  (S6.mk 1 6 4 3 6 2, (-4550934668544 : ℂ)),
  (S6.mk 1 8 4 5 2 2, (1253819067264 : ℂ)),
  (S6.mk 1 9 1 3 3 5, (23219011584 : ℂ)),
  (S6.mk 1 9 3 3 5 1, (1253829144960 : ℂ)),
  (S6.mk 1 12 0 3 2 4, (-11609505792 : ℂ)),
  (S6.mk 2 0 1 4 0 15, (-655334592270336 : ℂ)),
  (S6.mk 2 0 5 4 4 7, (464381911296 : ℂ)),
  (S6.mk 2 0 7 4 0 9, (436889728180224 : ℂ)),
  (S6.mk 2 0 7 4 6 3, (-109222432045056 : ℂ)),
  (S6.mk 2 3 6 4 5 2, (696572866944 : ℂ)),
  (S6.mk 12 0 1 2 0 7, (-5309423779968 : ℂ)),
  (S6.mk 12 0 1 8 0 1, (-1516978222848 : ℂ)),
  (S6.mk 12 0 7 2 0 1, (-5309423779968 : ℂ)),
  (S6.mk 12 1 2 0 5 2, (-252150600 : ℂ)),
  (S6.mk 12 1 4 0 1 4, (-5015276269056 : ℂ)),
  (S6.mk 12 1 6 0 3 0, (-1083299674116096 : ℂ)),
  (S6.mk 12 4 3 0 0 3, (-44301607043328 : ℂ)),
  (S6.mk 12 6 1 2 0 1, (758489111424 : ℂ)),
  (S6.mk 13 0 2 3 4 0, (-130607412552 : ℂ)),
  (S6.mk 13 0 4 3 0 2, (27305608011264 : ℂ)),
  (S6.mk 13 2 2 5 0 0, (-176034138052 : ℂ)),
  (S6.mk 17 0 4 1 0 0, (5309423779968 : ℂ)),
  (S6.mk 18 0 1 2 0 1, (-4550934668544 : ℂ)),
  (S6.mk 18 1 0 0 3 0, (2166599348232192 : ℂ))]

/-- The sextic F, as a monomial sum with rational coefficients. -/
def expF : List (S6 × ℂ) := [
  (S6.mk 6 0 0 0 0 0, (1 : ℂ)),
  (S6.mk 3 1 0 1 1 0, (1 / 2 : ℂ)),
  (S6.mk 1 0 3 1 0 1, (1 / 2 : ℂ)),
  (S6.mk 0 6 0 0 0 0, (1 : ℂ)),
  (S6.mk 0 3 1 0 1 1, (1 / 2 : ℂ)),
  (S6.mk 0 0 6 0 0 0, (1 : ℂ)),
  (S6.mk 0 0 0 6 0 0, (1 : ℂ)),
  (S6.mk 0 0 0 0 6 0, (1 : ℂ)),
  (S6.mk 0 0 0 0 0 6, (1 : ℂ)),
]

/-- The denominator S = X_3 X_4 X_5. -/
def expS : List (S6 × ℂ) := [
  (S6.mk 0 0 0 1 1 1, (1 : ℂ))]

/-- The two-monomial sparse source. -/
def expSrc : List (S6 × ℂ) := [
  (S6.mk 6 2 3 2 2 1, (-9 : ℂ)),
  (S6.mk 1 2 6 3 2 2, (2⁻¹ : ℂ))]


/-! ## Section 4.  The base polynomials as monomial sums. -/

/-- The platform's `F`, at the ambient type the computation runs in. -/
def F5 : AmbientPoly 5 := F

lemma F_eq : F5 = mlsumS expF := by
  have h1 : Finsupp.single 0 6 = sF (S6.mk 6 0 0 0 0 0) := by
    apply Finsupp.ext; intro j
    fin_cases j <;> simp [sF_apply, s6get]
  have h2 : (Finsupp.single 0 3 + Finsupp.single 1 1) + Finsupp.single 3 1 + Finsupp.single 4 1
      = sF (S6.mk 3 1 0 1 1 0) := by
    apply Finsupp.ext; intro j
    fin_cases j <;> simp [Finsupp.add_apply, sF_apply, s6get]
  have h3 : (Finsupp.single 0 1 + Finsupp.single 2 3) + Finsupp.single 3 1 + Finsupp.single 5 1
      = sF (S6.mk 1 0 3 1 0 1) := by
    apply Finsupp.ext; intro j
    fin_cases j <;> simp [Finsupp.add_apply, sF_apply, s6get]
  have h4 : Finsupp.single 1 6 = sF (S6.mk 0 6 0 0 0 0) := by
    apply Finsupp.ext; intro j
    fin_cases j <;> simp [sF_apply, s6get]
  have h5 : (Finsupp.single 1 3 + Finsupp.single 2 1) + Finsupp.single 4 1 + Finsupp.single 5 1
      = sF (S6.mk 0 3 1 0 1 1) := by
    apply Finsupp.ext; intro j
    fin_cases j <;> simp [Finsupp.add_apply, sF_apply, s6get]
  have h6 : Finsupp.single 2 6 = sF (S6.mk 0 0 6 0 0 0) := by
    apply Finsupp.ext; intro j
    fin_cases j <;> simp [sF_apply, s6get]
  have h7 : Finsupp.single 3 6 = sF (S6.mk 0 0 0 6 0 0) := by
    apply Finsupp.ext; intro j
    fin_cases j <;> simp [sF_apply, s6get]
  have h8 : Finsupp.single 4 6 = sF (S6.mk 0 0 0 0 6 0) := by
    apply Finsupp.ext; intro j
    fin_cases j <;> simp [sF_apply, s6get]
  have h9 : Finsupp.single 5 6 = sF (S6.mk 0 0 0 0 0 6) := by
    apply Finsupp.ext; intro j
    fin_cases j <;> simp [sF_apply, s6get]
  simp only [F5, F, MvPolynomial.X_pow_eq_monomial]
  simp only [MvPolynomial.X]
  simp only [MvPolynomial.monomial_mul, monomial_mul_C, mul_one, one_mul]
  simp only [mlsumS, expF, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  simp only [add_assoc] <;> rfl

lemma src_eq : sparseSource = mlsumS expSrc := by
  have h1 : Finsupp.single 0 6 + Finsupp.single 1 2 + Finsupp.single 2 3
      + Finsupp.single 3 2 + Finsupp.single 4 2 + Finsupp.single 5 1
      = sF (S6.mk 6 2 3 2 2 1) := by
    apply Finsupp.ext; intro j
    fin_cases j <;> simp [Finsupp.add_apply, sF_apply, s6get]
  have h2 : Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 6
      + Finsupp.single 3 3 + Finsupp.single 4 2 + Finsupp.single 5 2
      = sF (S6.mk 1 2 6 3 2 2) := by
    apply Finsupp.ext; intro j
    fin_cases j <;> simp [Finsupp.add_apply, sF_apply, s6get]
  simp only [sparseSource]
  simp only [MvPolynomial.X_pow_eq_monomial]
  simp only [MvPolynomial.X]
  simp only [MvPolynomial.monomial_mul, C_mul_monomial, monomial_mul_C, mul_one, one_mul]
  simp only [mlsumS, expSrc, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  rw [h1, h2]

lemma S_eq : ((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))) = mlsumS expS := by
  have h1 : Finsupp.single 3 1 + Finsupp.single 4 1 + Finsupp.single 5 1 = sF (S6.mk 0 0 0 1 1 1) := by
    apply Finsupp.ext; intro j
    fin_cases j <;> simp [Finsupp.add_apply, sF_apply, s6get]
  simp only [MvPolynomial.X]
  simp only [MvPolynomial.monomial_mul, mul_one, one_mul]
  simp only [mlsumS, expS, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  rw [h1]
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-! ## Section 5.  The separating functional and the adjoint expansion.

The functional `psi` is a weighted sum of 97 monomial coefficients in degree 22.
All exponent bookkeeping is carried by the computable type `S6`, so every
comparison that has to be decided is a `Nat` comparison, taken in the `Bool`
form `sleB`. -/

/-- The separating functional: a weighted sum of monomial coefficients. -/
def psi (P : AmbientPoly 5) : ℂ :=
  (rows.map fun r => r.2 * coeff (sF r.1) P).sum

lemma psi_add_rows (rs : List (S6 × ℂ)) (P Q : AmbientPoly 5) :
    (rs.map fun r => r.2 * coeff (sF r.1) (P + Q)).sum
      = (rs.map fun r => r.2 * coeff (sF r.1) P).sum
        + (rs.map fun r => r.2 * coeff (sF r.1) Q).sum := by
  induction rs with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, MvPolynomial.coeff_add]
      ring

lemma psi_add (P Q : AmbientPoly 5) : psi (P + Q) = psi P + psi Q := by
  simp only [psi]
  exact psi_add_rows rows P Q

lemma psi_neg_rows (rs : List (S6 × ℂ)) (P : AmbientPoly 5) :
    (rs.map fun r => r.2 * coeff (sF r.1) (-P)).sum
      = -(rs.map fun r => r.2 * coeff (sF r.1) P).sum := by
  induction rs with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, MvPolynomial.coeff_neg]
      ring

lemma psi_neg (P : AmbientPoly 5) : psi (-P) = -psi P := by
  simp only [psi]
  exact psi_neg_rows rows P

lemma psi_sub_rows (rs : List (S6 × ℂ)) (P Q : AmbientPoly 5) :
    (rs.map fun r => r.2 * coeff (sF r.1) (P - Q)).sum
      = (rs.map fun r => r.2 * coeff (sF r.1) P).sum
        - (rs.map fun r => r.2 * coeff (sF r.1) Q).sum := by
  induction rs with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, MvPolynomial.coeff_sub]
      ring

lemma psi_sub (P Q : AmbientPoly 5) : psi (P - Q) = psi P - psi Q := by
  simp only [psi]
  exact psi_sub_rows rows P Q

/-! ### The multiplication by a natural number, in cast form. -/

lemma coeff_pderiv_cast (p : AmbientPoly 5) (m : Fin 6 →₀ ℕ) (i : Fin 6) :
    coeff m (pderiv i p) = coeff (m + Finsupp.single i 1) p * ((m i + 1 : ℕ) : ℂ) := by
  rw [MvPolynomial.coeff_pderiv]
  rw [Nat.cast_succ]

/-! ### The adjoint expansion of a monomial sum.

`contrib` lists, for a row, the multiplier terms that are active there, together
with the slot and the multiplicity; `contrib0` is the same without a derivative. -/

lemma coeff_mlsumS_mul (L : MLS) (Q : AmbientPoly 5) (m : S6) :
    coeff (sF m) (mlsumS L * Q)
      = ((contrib0 L m).map (fun t => t.2 * coeff (sF t.1) Q)).sum := by
  induction L with
  | nil => simp [mlsumS, contrib0]
  | cons a l ih =>
      rw [mlsumS_cons, add_mul, MvPolynomial.coeff_add]
      rw [ih, contrib0_cons]
      rw [MvPolynomial.coeff_monomial_mul']
      by_cases h : sleB a.1 m = true
      · rw [if_pos (sF_le h), if_pos h]
        rw [List.map_cons, List.sum_cons, sF_sub]
      · rw [if_neg (sF_not_le h), if_neg h]
        ring

lemma coeff_mlsumS_mul_pderiv (L : MLS) (Q : AmbientPoly 5) (m : S6) (i : Fin 6) :
    coeff (sF m) (mlsumS L * pderiv i Q)
      = ((contrib L m i).map (fun t => t.2.2 * (t.2.1 : ℂ) * coeff (sF t.1) Q)).sum := by
  induction L with
  | nil => simp [mlsumS, contrib]
  | cons a l ih =>
      rw [mlsumS_cons, add_mul, MvPolynomial.coeff_add]
      rw [ih, contrib_cons]
      rw [MvPolynomial.coeff_monomial_mul']
      by_cases h : sleB a.1 m = true
      · rw [if_pos (sF_le h), if_pos h]
        rw [List.map_cons, List.sum_cons]
        rw [coeff_pderiv_cast]
        rw [← sF_single, sF_sub, sF_add, sshift_def]
        rw [sF_apply, ssub_get]
        ring
      · rw [if_neg (sF_not_le h), if_neg h]
        ring

/-! ### The functional against a multiplier list. -/

lemma psi_mul0_rows (rs : List (S6 × ℂ)) (L : MLS) (Q : AmbientPoly 5) :
    (rs.map fun r => r.2 * coeff (sF r.1) (mlsumS L * Q)).sum
      = (rs.map fun r => r.2 * ((contrib0 L r.1).map (fun t => t.2 * coeff (sF t.1) Q)).sum).sum := by
  induction rs with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, coeff_mlsumS_mul]

lemma psi_mul0 (L : MLS) (Q : AmbientPoly 5) :
    psi (mlsumS L * Q)
      = (rows.map fun r => r.2 * ((contrib0 L r.1).map (fun t => t.2 * coeff (sF t.1) Q)).sum).sum := by
  simp only [psi]
  exact psi_mul0_rows rows L Q

lemma psi_mul_pderiv_rows (rs : List (S6 × ℂ)) (L : MLS) (Q : AmbientPoly 5) (i : Fin 6) :
    (rs.map fun r => r.2 * coeff (sF r.1) (mlsumS L * pderiv i Q)).sum
      = (rs.map fun r => r.2 * ((contrib L r.1 i).map
          (fun t => t.2.2 * (t.2.1 : ℂ) * coeff (sF t.1) Q)).sum).sum := by
  induction rs with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, coeff_mlsumS_mul_pderiv]

lemma psi_mul_pderiv (L : MLS) (Q : AmbientPoly 5) (i : Fin 6) :
    psi (mlsumS L * pderiv i Q)
      = (rows.map fun r => r.2 * ((contrib L r.1 i).map
          (fun t => t.2.2 * (t.2.1 : ℂ) * coeff (sF t.1) Q)).sum).sum := by
  simp only [psi]
  exact psi_mul_pderiv_rows rows L Q i
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-! ## Section 5b.  Coefficient lookup in the computable exponent world.

The platform's exponents are `Fin 6 →₀ ℕ`, whose equality is not decidable by
computation, so a coefficient of a monomial cannot be decided by evaluating an
`if` on platform exponents.  The exponent vector `S6`, however, has a
computable decidable equality, and the embedding `sF` is injective; the
bridge below is what lets the inhomogeneous term be evaluated. -/

/-- The coefficient of a monomial, in terms of exponent-vector equality. -/
lemma coeff_monomial_s6 (m e : S6) (c : ℂ) :
    coeff (sF m) (monomial (sF e) c) = if e = m then c else 0 := by
  by_cases h : e = m
  · rw [MvPolynomial.coeff_monomial]
    have hrw : sF e = sF m := congrArg sF h
    rw [if_pos hrw]
    rw [if_pos h]
  · rw [MvPolynomial.coeff_monomial]
    have hne : sF e ≠ sF m := fun hh => h (sF_injective hh)
    rw [if_neg hne]
    rw [if_neg h]

/-- The total weight of the certificate rows whose exponent equals `m`. -/
def rowSum : List (S6 × ℂ) → S6 → ℂ
  | [], _ => 0
  | a :: l, m => if a.1 = m then a.2 + rowSum l m else rowSum l m

@[simp] lemma rowSum_nil (m : S6) : rowSum [] m = 0 := rfl

@[simp] lemma rowSum_cons (a : S6 × ℂ) (l : List (S6 × ℂ)) (m : S6) :
    rowSum (a :: l) m = if a.1 = m then a.2 + rowSum l m else rowSum l m := rfl

/-- The functional on a single monomial. -/
lemma psi_monomial_rows (rs : List (S6 × ℂ)) (m : S6) (c : ℂ) :
    (rs.map fun r => r.2 * coeff (sF r.1) (monomial (sF m) c)).sum
      = c * rowSum rs m := by
  induction rs with
  | nil => simp [rowSum]
  | cons a l ih =>
      rw [List.map_cons, List.sum_cons]
      have hhead : coeff (sF a.1) (monomial (sF m) c) = if m = a.1 then c else 0 :=
        coeff_monomial_s6 a.1 m c
      rw [hhead]
      rw [rowSum_cons]
      by_cases h : m = a.1
      · rw [if_pos h, if_pos h.symm]
        rw [ih]
        ring
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
        rw [ih]
        ring

lemma psi_monomial (m : S6) (c : ℂ) : psi (monomial (sF m) c) = c * rowSum rows m := by
  simp only [psi]
  exact psi_monomial_rows rows m c

lemma psi_zero : psi 0 = 0 := by
  simp only [psi]
  simp

/-! ### The two rows that see the inhomogeneous term. -/

lemma rowSum_A : rowSum rows (S6.mk 6 2 3 4 4 3) = 0 := by
  simp [rows]

lemma rowSum_B : rowSum rows (S6.mk 1 2 6 5 4 4) = (20061105076224 : ℂ) := by
  simp [rows]

/-! ### The inhomogeneous term as a two-monomial sum. -/

/-- The two monomials of `S^2 * sparseSource` for `S = X_3 X_4 X_5`, with the
coefficients written exactly as the monomial-sum algebra computes them. -/
def inhList : MLS := [
  (S6.mk 6 2 3 4 4 3, (((1 : ℂ) * (1 : ℂ)) * (-9 : ℂ))),
  (S6.mk 1 2 6 5 4 4, (((1 : ℂ) * (1 : ℂ)) * (2⁻¹ : ℂ)))]

lemma inhList_eq : mlsumS (mlmulS (mlmulS expS expS) expSrc) = mlsumS inhList := by
  rw [show mlmulS expS expS = [(S6.mk 0 0 0 2 2 2, (1 : ℂ) * (1 : ℂ))] from rfl]
  rw [show mlmulS [(S6.mk 0 0 0 2 2 2, (1 : ℂ) * (1 : ℂ))] expSrc = inhList from rfl]

lemma inhomogeneous_eq :
    gradedInhomogeneous (((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))))
      = asN (-(mlsumS (mlmulS (mlmulS expS expS) expSrc))) := by
  show (let S5 : AmbientPoly 5 := ((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))
        let src : AmbientPoly 5 := sparseSource
        (-1 : AmbientPoly 5) * (S5 ^ 2 * src))
      = asN (-(mlsumS (mlmulS (mlmulS expS expS) expSrc)))
  simp only [asN]
  rw [neg_one_mul]
  simp only [← mlsumS_mul]
  simp only [← S_eq]
  simp only [← pow_two]
  simp only [← src_eq]

/-- The functional does not see the reading of the ambient type. -/
lemma psi_asN (P : AmbientPoly 5) : psi (asN P) = psi P := by
  rfl

/-- The functional does not see the reading of the ambient type, in the other
direction: the platform's own `n`-typed values are read at the ambient type the
computation runs in. -/
lemma psi_cast5 (P : AmbientPoly n) : psi (cast5 P) = psi P := by
  rfl

lemma psi_inhomogeneous :
    psi (gradedInhomogeneous (((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))))
      = -10030552538112 := by
  rw [inhomogeneous_eq]
  rw [psi_asN]
  rw [psi_neg]
  rw [inhList_eq]
  simp only [mlsumS, inhList, List.map_cons, List.sum_cons, List.sum_nil, List.map_nil]
  simp only [psi_add]
  simp only [psi_zero]
  simp only [psi_monomial]
  simp only [rowSum_A, rowSum_B]
  ring
set_option maxHeartbeats 20000000
set_option maxRecDepth 200000

/-! ## Section 6.  The multiplier polynomials, as monomial sums. -/

/-- `normal F5`, as a monomial sum. -/
def nExp : MLS := mlpderivS expF 0

/-- `(normal F5)^2 * S`. -/
def hExp : MLS := mlmulS (mlmulS nExp nExp) expS

/-- `normal F5 * S * pderiv (j+1) F5`. -/
def h2Exp (j : Fin 5) : MLS := mlmulS (mlmulS nExp expS) (mlpderivS expF j.succ)

/-- `S * pderiv 0 (normal F5) + normal F5 * pderiv 0 S`. -/
def brA (j : Fin 5) : MLS :=
  mladdS (mlmulS expS (mlpderivS nExp 0)) (mlmulS nExp (mlpderivS expS 0))

/-- `S * pderiv (j+1) (normal F5) + normal F5 * pderiv (j+1) S`. -/
def brB (j : Fin 5) : MLS :=
  mladdS (mlmulS expS (mlpderivS nExp j.succ)) (mlmulS nExp (mlpderivS expS j.succ))

/-- The bracket coefficient `C_j` of the chart divergence. -/
def cExp (j : Fin 5) : MLS :=
  mladdS
    (mlmulS (mlpderivS expF j.succ) (brA j))
    (mlmulS (mlscaleS (-1) nExp) (brB j))

/-- `F5^2`. -/
def f2Exp : MLS := mlmulS expF expF

/-! ### The monomial-sum algebra, in the orientation we need. -/

lemma mlsumS_mlmulS (A B : MLS) : mlsumS (mlmulS A B) = mlsumS A * mlsumS B :=
  mlsumS_mul A B |>.symm

lemma mlsumS_mladdS (A B : MLS) : mlsumS (mladdS A B) = mlsumS A + mlsumS B :=
  mlsumS_add A B |>.symm

lemma mlsumS_mlscaleS (c : ℂ) (L : MLS) : mlsumS (mlscaleS c L) = c • mlsumS L :=
  mlsumS_scale c L |>.symm

/-! ### The multipliers, against the platform's own polynomials. -/

/-- The platform's `normal` is the zeroth partial derivative. -/
lemma normalF_eq : HodgeComputer.NormalChart.normal F5 = pderiv (0 : Fin 6) F5 := by
  unfold HodgeComputer.NormalChart.normal
  rfl

/-- The monomial sum for `normal F5`. -/
lemma nExp_eq : mlsumS nExp = pderiv (0 : Fin 6) F5 := by
  rw [nExp]
  rw [← mlsumS_pderiv]
  rw [← F_eq]

lemma hExp_eq :
    mlsumS hExp
      = (HodgeComputer.NormalChart.normal F5) ^ 2
          * ((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))) := by
  rw [hExp]
  simp only [mlsumS_mlmulS]
  simp only [nExp_eq, ← normalF_eq]
  simp only [← S_eq]
  simp only [pow_two]

lemma h2Exp_eq (j : Fin 5) :
    mlsumS (h2Exp j)
      = HodgeComputer.NormalChart.normal F5
          * ((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))
          * pderiv j.succ F5 := by
  rw [h2Exp]
  simp only [mlsumS_mlmulS]
  simp only [← mlsumS_pderiv]
  simp only [nExp_eq, ← normalF_eq]
  simp only [← S_eq]
  simp only [← F_eq]

lemma brA_eq (j : Fin 5) :
    mlsumS (brA j)
      = ((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))
          * pderiv 0 (HodgeComputer.NormalChart.normal F5)
        + HodgeComputer.NormalChart.normal F5
          * pderiv 0 (((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))) := by
  rw [brA]
  simp only [mlsumS_mladdS, mlsumS_mlmulS]
  simp only [← mlsumS_pderiv]
  simp only [nExp_eq, ← normalF_eq]
  simp only [← S_eq]

lemma brB_eq (j : Fin 5) :
    mlsumS (brB j)
      = ((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))
          * pderiv j.succ (HodgeComputer.NormalChart.normal F5)
        + HodgeComputer.NormalChart.normal F5
          * pderiv j.succ (((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))) := by
  rw [brB]
  simp only [mlsumS_mladdS, mlsumS_mlmulS]
  simp only [← mlsumS_pderiv]
  simp only [nExp_eq, ← normalF_eq]
  simp only [← S_eq]

lemma cExp_eq (j : Fin 5) :
    mlsumS (cExp j)
      = pderiv j.succ F5
          * (((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))
                * pderiv 0 (HodgeComputer.NormalChart.normal F5)
              + HodgeComputer.NormalChart.normal F5
                * pderiv 0 (((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))))
        - HodgeComputer.NormalChart.normal F5
          * (((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))
                * pderiv j.succ (HodgeComputer.NormalChart.normal F5)
              + HodgeComputer.NormalChart.normal F5
                * pderiv j.succ (((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))))) := by
  rw [cExp]
  simp only [mlsumS_mladdS, mlsumS_mlmulS]
  rw [brA_eq, brB_eq]
  simp only [mlsumS_mlscaleS, neg_smul, one_smul]
  simp only [nExp_eq, ← normalF_eq]
  simp only [← mlsumS_pderiv]
  simp only [← F_eq]
  ring

lemma f2Exp_eq : mlsumS f2Exp = F5 ^ 2 := by
  rw [f2Exp]
  simp only [mlsumS_mlmulS]
  simp only [F_eq]
  simp only [pow_two]

/-- The platform's `F`, read as the value the computation uses. -/
lemma F_to_F5 : F = F5 := rfl

/-! ### The chart divergence, against the multipliers. -/

lemma chartDivergence_eq (W : Fin 5 → AmbientPoly n) :
    chartDivergence (((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))) W
      = asN (∑ j ∈ (Finset.univ : Finset (Fin 5)),
        (mlsumS hExp * pderiv j.succ (cast5 (W j))
          - mlsumS (h2Exp j) * pderiv (0 : Fin 6) (cast5 (W j))
          + mlsumS (cExp j) * (cast5 (W j)))) := by
  show (let S5 : AmbientPoly 5 := ((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))
        let W5 : Fin 5 → AmbientPoly 5 := fun j => W j
        let F5 : AmbientPoly 5 := F
        ∑ j : Fin 5,
          (HodgeComputer.NormalChart.normal F5 ^ 2 * S5 * pderiv j.succ (W5 j)
            - HodgeComputer.NormalChart.normal F5 * S5 * pderiv j.succ F5 * pderiv (0 : Fin 6) (W5 j)
            + (pderiv j.succ F5
                  * (S5 * pderiv (0 : Fin 6) (HodgeComputer.NormalChart.normal F5)
                      + HodgeComputer.NormalChart.normal F5 * pderiv (0 : Fin 6) S5)
                - HodgeComputer.NormalChart.normal F5
                    * (S5 * pderiv j.succ (HodgeComputer.NormalChart.normal F5)
                        + HodgeComputer.NormalChart.normal F5 * pderiv j.succ S5))
              * W5 j))
      = asN (∑ j ∈ (Finset.univ : Finset (Fin 5)),
        (mlsumS hExp * pderiv j.succ (cast5 (W j))
          - mlsumS (h2Exp j) * pderiv (0 : Fin 6) (cast5 (W j))
          + mlsumS (cExp j) * (cast5 (W j))))
  simp only [asN, cast5, F_to_F5]
  simp only [hExp_eq, h2Exp_eq, cExp_eq]
set_option maxHeartbeats 40000000
set_option maxRecDepth 200000
/-! Generated by _gen_pkg4.py -- the activity-resolution lemmas.
Each lemma is closed by rfl: the kernel evaluates the contribution list
over the concrete multiplier family and compares it with the concrete answer.
-/

lemma contrib_hExp_1_0 : contrib hExp (S6.mk 0 0 1 2 0 19) 1 = [] := by rfl
lemma contrib_hExp_1_1 : contrib hExp (S6.mk 0 0 1 2 6 13) 1 = [] := by rfl
lemma contrib_hExp_1_2 : contrib hExp (S6.mk 0 0 1 8 0 13) 1 = [] := by rfl
lemma contrib_hExp_1_3 : contrib hExp (S6.mk 0 0 5 2 4 11) 1 = [] := by rfl
lemma contrib_hExp_1_4 : contrib hExp (S6.mk 0 0 5 2 10 5) 1 = [] := by rfl
lemma contrib_hExp_1_5 : contrib hExp (S6.mk 0 0 5 8 4 5) 1 = [] := by rfl
lemma contrib_hExp_1_6 : contrib hExp (S6.mk 0 0 7 2 0 13) 1 = [] := by rfl
lemma contrib_hExp_1_7 : contrib hExp (S6.mk 0 0 7 2 6 7) 1 = [] := by rfl
lemma contrib_hExp_1_8 : contrib hExp (S6.mk 0 0 7 8 0 7) 1 = [] := by rfl
lemma contrib_hExp_1_9 : contrib hExp (S6.mk 0 0 11 2 4 5) 1 = [] := by rfl
lemma contrib_hExp_1_10 : contrib hExp (S6.mk 0 1 0 0 3 18) 1 = [] := by rfl
lemma contrib_hExp_1_11 : contrib hExp (S6.mk 0 1 0 6 3 12) 1 = [] := by rfl
lemma contrib_hExp_1_12 : contrib hExp (S6.mk 0 1 2 0 5 14) 1 = [] := by rfl
lemma contrib_hExp_1_13 : contrib hExp (S6.mk 0 1 4 0 1 16) 1 = [] := by rfl
lemma contrib_hExp_1_14 : contrib hExp (S6.mk 0 1 4 6 1 10) 1 = [] := by rfl
lemma contrib_hExp_1_15 : contrib hExp (S6.mk 0 1 4 6 7 4) 1 = [] := by rfl
lemma contrib_hExp_1_16 : contrib hExp (S6.mk 0 1 4 12 1 4) 1 = [] := by rfl
lemma contrib_hExp_1_17 : contrib hExp (S6.mk 0 1 6 6 3 6) 1 = [(S6.mk 0 2 0 3 2 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_18 : contrib hExp (S6.mk 0 1 8 6 5 2) 1 = [] := by rfl
lemma contrib_hExp_1_19 : contrib hExp (S6.mk 0 2 1 4 2 13) 1 = [] := by rfl
lemma contrib_hExp_1_20 : contrib hExp (S6.mk 0 2 3 4 4 9) 1 = [] := by rfl
lemma contrib_hExp_1_21 : contrib hExp (S6.mk 0 2 3 4 10 3) 1 = [] := by rfl
lemma contrib_hExp_1_22 : contrib hExp (S6.mk 0 2 5 4 6 5) 1 = [] := by rfl
lemma contrib_hExp_1_23 : contrib hExp (S6.mk 0 2 7 4 2 7) 1 = [(S6.mk 0 3 1 1 1 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_24 : contrib hExp (S6.mk 0 2 9 4 4 3) 1 = [(S6.mk 0 3 3 1 3 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_25 : contrib hExp (S6.mk 0 3 0 2 5 12) 1 = [] := by rfl
lemma contrib_hExp_1_26 : contrib hExp (S6.mk 0 3 6 2 5 6) 1 = [] := by rfl
lemma contrib_hExp_1_27 : contrib hExp (S6.mk 0 4 3 6 6 3) 1 = [] := by rfl
lemma contrib_hExp_1_28 : contrib hExp (S6.mk 0 4 5 6 2 5) 1 = [] := by rfl
lemma contrib_hExp_1_29 : contrib hExp (S6.mk 0 4 9 6 0 3) 1 = [] := by rfl
lemma contrib_hExp_1_30 : contrib hExp (S6.mk 0 5 0 4 1 12) 1 = [] := by rfl
lemma contrib_hExp_1_31 : contrib hExp (S6.mk 0 5 4 4 5 4) 1 = [] := by rfl
lemma contrib_hExp_1_32 : contrib hExp (S6.mk 0 5 6 4 1 6) 1 = [(S6.mk 0 6 0 1 0 3, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_33 : contrib hExp (S6.mk 0 5 8 4 3 2) 1 = [] := by rfl
lemma contrib_hExp_1_34 : contrib hExp (S6.mk 0 6 1 2 0 13) 1 = [] := by rfl
lemma contrib_hExp_1_35 : contrib hExp (S6.mk 0 7 4 6 1 4) 1 = [] := by rfl
lemma contrib_hExp_1_36 : contrib hExp (S6.mk 0 8 3 4 4 3) 1 = [] := by rfl
lemma contrib_hExp_1_37 : contrib hExp (S6.mk 1 0 0 3 2 16) 1 = [] := by rfl
lemma contrib_hExp_1_38 : contrib hExp (S6.mk 1 0 2 3 4 12) 1 = [] := by rfl
lemma contrib_hExp_1_39 : contrib hExp (S6.mk 1 0 4 3 0 14) 1 = [] := by rfl
lemma contrib_hExp_1_40 : contrib hExp (S6.mk 1 0 4 3 6 8) 1 = [] := by rfl
lemma contrib_hExp_1_41 : contrib hExp (S6.mk 1 0 4 3 12 2) 1 = [] := by rfl
lemma contrib_hExp_1_42 : contrib hExp (S6.mk 1 0 4 9 6 2) 1 = [] := by rfl
lemma contrib_hExp_1_43 : contrib hExp (S6.mk 1 0 8 3 4 6) 1 = [(S6.mk 1 1 2 0 3 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_44 : contrib hExp (S6.mk 1 0 10 3 0 8) 1 = [] := by rfl
lemma contrib_hExp_1_45 : contrib hExp (S6.mk 1 0 10 3 6 2) 1 = [] := by rfl
lemma contrib_hExp_1_46 : contrib hExp (S6.mk 1 1 1 1 1 17) 1 = [] := by rfl
lemma contrib_hExp_1_47 : contrib hExp (S6.mk 1 1 1 7 7 5) 1 = [] := by rfl
lemma contrib_hExp_1_48 : contrib hExp (S6.mk 1 1 5 7 5 3) 1 = [] := by rfl
lemma contrib_hExp_1_49 : contrib hExp (S6.mk 1 1 7 7 1 5) 1 = [(S6.mk 1 2 1 4 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_50 : contrib hExp (S6.mk 1 2 0 5 4 10) 1 = [] := by rfl
lemma contrib_hExp_1_51 : contrib hExp (S6.mk 1 2 0 5 10 4) 1 = [] := by rfl
lemma contrib_hExp_1_52 : contrib hExp (S6.mk 1 2 0 11 4 4) 1 = [] := by rfl
lemma contrib_hExp_1_53 : contrib hExp (S6.mk 1 2 2 5 6 6) 1 = [] := by rfl
lemma contrib_hExp_1_54 : contrib hExp (S6.mk 1 2 4 5 2 8) 1 = [] := by rfl
lemma contrib_hExp_1_55 : contrib hExp (S6.mk 1 2 4 5 8 2) 1 = [] := by rfl
lemma contrib_hExp_1_56 : contrib hExp (S6.mk 1 2 6 5 4 4) 1 = [(S6.mk 1 3 0 2 3 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_57 : contrib hExp (S6.mk 1 2 8 5 0 6) 1 = [] := by rfl
lemma contrib_hExp_1_58 : contrib hExp (S6.mk 1 2 10 5 2 2) 1 = [] := by rfl
lemma contrib_hExp_1_59 : contrib hExp (S6.mk 1 3 1 3 3 11) 1 = [] := by rfl
lemma contrib_hExp_1_60 : contrib hExp (S6.mk 1 3 1 3 9 5) 1 = [] := by rfl
lemma contrib_hExp_1_61 : contrib hExp (S6.mk 1 3 3 3 5 7) 1 = [] := by rfl
lemma contrib_hExp_1_62 : contrib hExp (S6.mk 1 3 3 3 11 1) 1 = [] := by rfl
lemma contrib_hExp_1_63 : contrib hExp (S6.mk 1 3 3 9 5 1) 1 = [] := by rfl
lemma contrib_hExp_1_64 : contrib hExp (S6.mk 1 3 9 3 5 1) 1 = [] := by rfl
lemma contrib_hExp_1_65 : contrib hExp (S6.mk 1 4 0 1 0 16) 1 = [] := by rfl
lemma contrib_hExp_1_66 : contrib hExp (S6.mk 1 4 0 7 6 4) 1 = [] := by rfl
lemma contrib_hExp_1_67 : contrib hExp (S6.mk 1 5 1 5 5 5) 1 = [] := by rfl
lemma contrib_hExp_1_68 : contrib hExp (S6.mk 1 5 3 5 1 7) 1 = [] := by rfl
lemma contrib_hExp_1_69 : contrib hExp (S6.mk 1 5 5 5 3 3) 1 = [] := by rfl
lemma contrib_hExp_1_70 : contrib hExp (S6.mk 1 6 0 3 2 10) 1 = [] := by rfl
lemma contrib_hExp_1_71 : contrib hExp (S6.mk 1 6 0 3 8 4) 1 = [] := by rfl
lemma contrib_hExp_1_72 : contrib hExp (S6.mk 1 6 2 3 4 6) 1 = [] := by rfl
lemma contrib_hExp_1_73 : contrib hExp (S6.mk 1 6 4 3 6 2) 1 = [] := by rfl
lemma contrib_hExp_1_74 : contrib hExp (S6.mk 1 8 4 5 2 2) 1 = [] := by rfl
lemma contrib_hExp_1_75 : contrib hExp (S6.mk 1 9 1 3 3 5) 1 = [] := by rfl
lemma contrib_hExp_1_76 : contrib hExp (S6.mk 1 9 3 3 5 1) 1 = [] := by rfl
lemma contrib_hExp_1_77 : contrib hExp (S6.mk 1 12 0 3 2 4) 1 = [] := by rfl
lemma contrib_hExp_1_78 : contrib hExp (S6.mk 2 0 1 4 0 15) 1 = [] := by rfl
lemma contrib_hExp_1_79 : contrib hExp (S6.mk 2 0 5 4 4 7) 1 = [] := by rfl
lemma contrib_hExp_1_80 : contrib hExp (S6.mk 2 0 7 4 0 9) 1 = [] := by rfl
lemma contrib_hExp_1_81 : contrib hExp (S6.mk 2 0 7 4 6 3) 1 = [(S6.mk 2 1 1 1 5 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_82 : contrib hExp (S6.mk 2 3 6 4 5 2) 1 = [(S6.mk 0 3 3 1 3 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 3 1 3 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_83 : contrib hExp (S6.mk 12 0 1 2 0 7) 1 = [] := by rfl
lemma contrib_hExp_1_84 : contrib hExp (S6.mk 12 0 1 8 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_85 : contrib hExp (S6.mk 12 0 7 2 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_86 : contrib hExp (S6.mk 12 1 2 0 5 2) 1 = [] := by rfl
lemma contrib_hExp_1_87 : contrib hExp (S6.mk 12 1 4 0 1 4) 1 = [] := by rfl
lemma contrib_hExp_1_88 : contrib hExp (S6.mk 12 1 6 0 3 0) 1 = [] := by rfl
lemma contrib_hExp_1_89 : contrib hExp (S6.mk 12 4 3 0 0 3) 1 = [] := by rfl
lemma contrib_hExp_1_90 : contrib hExp (S6.mk 12 6 1 2 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_91 : contrib hExp (S6.mk 13 0 2 3 4 0) 1 = [] := by rfl
lemma contrib_hExp_1_92 : contrib hExp (S6.mk 13 0 4 3 0 2) 1 = [] := by rfl
lemma contrib_hExp_1_93 : contrib hExp (S6.mk 13 2 2 5 0 0) 1 = [] := by rfl
lemma contrib_hExp_1_94 : contrib hExp (S6.mk 17 0 4 1 0 0) 1 = [] := by rfl
lemma contrib_hExp_1_95 : contrib hExp (S6.mk 18 0 1 2 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_96 : contrib hExp (S6.mk 18 1 0 0 3 0) 1 = [] := by rfl

lemma contrib_hExp_2_0 : contrib hExp (S6.mk 0 0 1 2 0 19) 2 = [] := by rfl
lemma contrib_hExp_2_1 : contrib hExp (S6.mk 0 0 1 2 6 13) 2 = [] := by rfl
lemma contrib_hExp_2_2 : contrib hExp (S6.mk 0 0 1 8 0 13) 2 = [] := by rfl
lemma contrib_hExp_2_3 : contrib hExp (S6.mk 0 0 5 2 4 11) 2 = [] := by rfl
lemma contrib_hExp_2_4 : contrib hExp (S6.mk 0 0 5 2 10 5) 2 = [] := by rfl
lemma contrib_hExp_2_5 : contrib hExp (S6.mk 0 0 5 8 4 5) 2 = [] := by rfl
lemma contrib_hExp_2_6 : contrib hExp (S6.mk 0 0 7 2 0 13) 2 = [] := by rfl
lemma contrib_hExp_2_7 : contrib hExp (S6.mk 0 0 7 2 6 7) 2 = [] := by rfl
lemma contrib_hExp_2_8 : contrib hExp (S6.mk 0 0 7 8 0 7) 2 = [] := by rfl
lemma contrib_hExp_2_9 : contrib hExp (S6.mk 0 0 11 2 4 5) 2 = [] := by rfl
lemma contrib_hExp_2_10 : contrib hExp (S6.mk 0 1 0 0 3 18) 2 = [] := by rfl
lemma contrib_hExp_2_11 : contrib hExp (S6.mk 0 1 0 6 3 12) 2 = [] := by rfl
lemma contrib_hExp_2_12 : contrib hExp (S6.mk 0 1 2 0 5 14) 2 = [] := by rfl
lemma contrib_hExp_2_13 : contrib hExp (S6.mk 0 1 4 0 1 16) 2 = [] := by rfl
lemma contrib_hExp_2_14 : contrib hExp (S6.mk 0 1 4 6 1 10) 2 = [] := by rfl
lemma contrib_hExp_2_15 : contrib hExp (S6.mk 0 1 4 6 7 4) 2 = [] := by rfl
lemma contrib_hExp_2_16 : contrib hExp (S6.mk 0 1 4 12 1 4) 2 = [] := by rfl
lemma contrib_hExp_2_17 : contrib hExp (S6.mk 0 1 6 6 3 6) 2 = [(S6.mk 0 1 1 3 2 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_18 : contrib hExp (S6.mk 0 1 8 6 5 2) 2 = [] := by rfl
lemma contrib_hExp_2_19 : contrib hExp (S6.mk 0 2 1 4 2 13) 2 = [] := by rfl
lemma contrib_hExp_2_20 : contrib hExp (S6.mk 0 2 3 4 4 9) 2 = [] := by rfl
lemma contrib_hExp_2_21 : contrib hExp (S6.mk 0 2 3 4 10 3) 2 = [] := by rfl
lemma contrib_hExp_2_22 : contrib hExp (S6.mk 0 2 5 4 6 5) 2 = [] := by rfl
lemma contrib_hExp_2_23 : contrib hExp (S6.mk 0 2 7 4 2 7) 2 = [(S6.mk 0 2 2 1 1 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_24 : contrib hExp (S6.mk 0 2 9 4 4 3) 2 = [(S6.mk 0 2 4 1 3 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_25 : contrib hExp (S6.mk 0 3 0 2 5 12) 2 = [] := by rfl
lemma contrib_hExp_2_26 : contrib hExp (S6.mk 0 3 6 2 5 6) 2 = [] := by rfl
lemma contrib_hExp_2_27 : contrib hExp (S6.mk 0 4 3 6 6 3) 2 = [] := by rfl
lemma contrib_hExp_2_28 : contrib hExp (S6.mk 0 4 5 6 2 5) 2 = [] := by rfl
lemma contrib_hExp_2_29 : contrib hExp (S6.mk 0 4 9 6 0 3) 2 = [] := by rfl
lemma contrib_hExp_2_30 : contrib hExp (S6.mk 0 5 0 4 1 12) 2 = [] := by rfl
lemma contrib_hExp_2_31 : contrib hExp (S6.mk 0 5 4 4 5 4) 2 = [] := by rfl
lemma contrib_hExp_2_32 : contrib hExp (S6.mk 0 5 6 4 1 6) 2 = [(S6.mk 0 5 1 1 0 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_33 : contrib hExp (S6.mk 0 5 8 4 3 2) 2 = [] := by rfl
lemma contrib_hExp_2_34 : contrib hExp (S6.mk 0 6 1 2 0 13) 2 = [] := by rfl
lemma contrib_hExp_2_35 : contrib hExp (S6.mk 0 7 4 6 1 4) 2 = [] := by rfl
lemma contrib_hExp_2_36 : contrib hExp (S6.mk 0 8 3 4 4 3) 2 = [] := by rfl
lemma contrib_hExp_2_37 : contrib hExp (S6.mk 1 0 0 3 2 16) 2 = [] := by rfl
lemma contrib_hExp_2_38 : contrib hExp (S6.mk 1 0 2 3 4 12) 2 = [] := by rfl
lemma contrib_hExp_2_39 : contrib hExp (S6.mk 1 0 4 3 0 14) 2 = [] := by rfl
lemma contrib_hExp_2_40 : contrib hExp (S6.mk 1 0 4 3 6 8) 2 = [] := by rfl
lemma contrib_hExp_2_41 : contrib hExp (S6.mk 1 0 4 3 12 2) 2 = [] := by rfl
lemma contrib_hExp_2_42 : contrib hExp (S6.mk 1 0 4 9 6 2) 2 = [] := by rfl
lemma contrib_hExp_2_43 : contrib hExp (S6.mk 1 0 8 3 4 6) 2 = [(S6.mk 1 0 3 0 3 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_44 : contrib hExp (S6.mk 1 0 10 3 0 8) 2 = [] := by rfl
lemma contrib_hExp_2_45 : contrib hExp (S6.mk 1 0 10 3 6 2) 2 = [] := by rfl
lemma contrib_hExp_2_46 : contrib hExp (S6.mk 1 1 1 1 1 17) 2 = [] := by rfl
lemma contrib_hExp_2_47 : contrib hExp (S6.mk 1 1 1 7 7 5) 2 = [] := by rfl
lemma contrib_hExp_2_48 : contrib hExp (S6.mk 1 1 5 7 5 3) 2 = [] := by rfl
lemma contrib_hExp_2_49 : contrib hExp (S6.mk 1 1 7 7 1 5) 2 = [(S6.mk 1 1 2 4 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_50 : contrib hExp (S6.mk 1 2 0 5 4 10) 2 = [] := by rfl
lemma contrib_hExp_2_51 : contrib hExp (S6.mk 1 2 0 5 10 4) 2 = [] := by rfl
lemma contrib_hExp_2_52 : contrib hExp (S6.mk 1 2 0 11 4 4) 2 = [] := by rfl
lemma contrib_hExp_2_53 : contrib hExp (S6.mk 1 2 2 5 6 6) 2 = [] := by rfl
lemma contrib_hExp_2_54 : contrib hExp (S6.mk 1 2 4 5 2 8) 2 = [] := by rfl
lemma contrib_hExp_2_55 : contrib hExp (S6.mk 1 2 4 5 8 2) 2 = [] := by rfl
lemma contrib_hExp_2_56 : contrib hExp (S6.mk 1 2 6 5 4 4) 2 = [(S6.mk 1 2 1 2 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_57 : contrib hExp (S6.mk 1 2 8 5 0 6) 2 = [] := by rfl
lemma contrib_hExp_2_58 : contrib hExp (S6.mk 1 2 10 5 2 2) 2 = [] := by rfl
lemma contrib_hExp_2_59 : contrib hExp (S6.mk 1 3 1 3 3 11) 2 = [] := by rfl
lemma contrib_hExp_2_60 : contrib hExp (S6.mk 1 3 1 3 9 5) 2 = [] := by rfl
lemma contrib_hExp_2_61 : contrib hExp (S6.mk 1 3 3 3 5 7) 2 = [] := by rfl
lemma contrib_hExp_2_62 : contrib hExp (S6.mk 1 3 3 3 11 1) 2 = [] := by rfl
lemma contrib_hExp_2_63 : contrib hExp (S6.mk 1 3 3 9 5 1) 2 = [] := by rfl
lemma contrib_hExp_2_64 : contrib hExp (S6.mk 1 3 9 3 5 1) 2 = [] := by rfl
lemma contrib_hExp_2_65 : contrib hExp (S6.mk 1 4 0 1 0 16) 2 = [] := by rfl
lemma contrib_hExp_2_66 : contrib hExp (S6.mk 1 4 0 7 6 4) 2 = [] := by rfl
lemma contrib_hExp_2_67 : contrib hExp (S6.mk 1 5 1 5 5 5) 2 = [] := by rfl
lemma contrib_hExp_2_68 : contrib hExp (S6.mk 1 5 3 5 1 7) 2 = [] := by rfl
lemma contrib_hExp_2_69 : contrib hExp (S6.mk 1 5 5 5 3 3) 2 = [] := by rfl
lemma contrib_hExp_2_70 : contrib hExp (S6.mk 1 6 0 3 2 10) 2 = [] := by rfl
lemma contrib_hExp_2_71 : contrib hExp (S6.mk 1 6 0 3 8 4) 2 = [] := by rfl
lemma contrib_hExp_2_72 : contrib hExp (S6.mk 1 6 2 3 4 6) 2 = [] := by rfl
lemma contrib_hExp_2_73 : contrib hExp (S6.mk 1 6 4 3 6 2) 2 = [] := by rfl
lemma contrib_hExp_2_74 : contrib hExp (S6.mk 1 8 4 5 2 2) 2 = [] := by rfl
lemma contrib_hExp_2_75 : contrib hExp (S6.mk 1 9 1 3 3 5) 2 = [] := by rfl
lemma contrib_hExp_2_76 : contrib hExp (S6.mk 1 9 3 3 5 1) 2 = [] := by rfl
lemma contrib_hExp_2_77 : contrib hExp (S6.mk 1 12 0 3 2 4) 2 = [] := by rfl
lemma contrib_hExp_2_78 : contrib hExp (S6.mk 2 0 1 4 0 15) 2 = [] := by rfl
lemma contrib_hExp_2_79 : contrib hExp (S6.mk 2 0 5 4 4 7) 2 = [] := by rfl
lemma contrib_hExp_2_80 : contrib hExp (S6.mk 2 0 7 4 0 9) 2 = [] := by rfl
lemma contrib_hExp_2_81 : contrib hExp (S6.mk 2 0 7 4 6 3) 2 = [(S6.mk 2 0 2 1 5 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_82 : contrib hExp (S6.mk 2 3 6 4 5 2) 2 = [(S6.mk 0 2 4 1 3 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 4 1 3 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_83 : contrib hExp (S6.mk 12 0 1 2 0 7) 2 = [] := by rfl
lemma contrib_hExp_2_84 : contrib hExp (S6.mk 12 0 1 8 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_85 : contrib hExp (S6.mk 12 0 7 2 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_86 : contrib hExp (S6.mk 12 1 2 0 5 2) 2 = [] := by rfl
lemma contrib_hExp_2_87 : contrib hExp (S6.mk 12 1 4 0 1 4) 2 = [] := by rfl
lemma contrib_hExp_2_88 : contrib hExp (S6.mk 12 1 6 0 3 0) 2 = [] := by rfl
lemma contrib_hExp_2_89 : contrib hExp (S6.mk 12 4 3 0 0 3) 2 = [] := by rfl
lemma contrib_hExp_2_90 : contrib hExp (S6.mk 12 6 1 2 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_91 : contrib hExp (S6.mk 13 0 2 3 4 0) 2 = [] := by rfl
lemma contrib_hExp_2_92 : contrib hExp (S6.mk 13 0 4 3 0 2) 2 = [] := by rfl
lemma contrib_hExp_2_93 : contrib hExp (S6.mk 13 2 2 5 0 0) 2 = [] := by rfl
lemma contrib_hExp_2_94 : contrib hExp (S6.mk 17 0 4 1 0 0) 2 = [] := by rfl
lemma contrib_hExp_2_95 : contrib hExp (S6.mk 18 0 1 2 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_96 : contrib hExp (S6.mk 18 1 0 0 3 0) 2 = [] := by rfl

lemma contrib_hExp_3_0 : contrib hExp (S6.mk 0 0 1 2 0 19) 3 = [] := by rfl
lemma contrib_hExp_3_1 : contrib hExp (S6.mk 0 0 1 2 6 13) 3 = [] := by rfl
lemma contrib_hExp_3_2 : contrib hExp (S6.mk 0 0 1 8 0 13) 3 = [] := by rfl
lemma contrib_hExp_3_3 : contrib hExp (S6.mk 0 0 5 2 4 11) 3 = [] := by rfl
lemma contrib_hExp_3_4 : contrib hExp (S6.mk 0 0 5 2 10 5) 3 = [] := by rfl
lemma contrib_hExp_3_5 : contrib hExp (S6.mk 0 0 5 8 4 5) 3 = [] := by rfl
lemma contrib_hExp_3_6 : contrib hExp (S6.mk 0 0 7 2 0 13) 3 = [] := by rfl
lemma contrib_hExp_3_7 : contrib hExp (S6.mk 0 0 7 2 6 7) 3 = [] := by rfl
lemma contrib_hExp_3_8 : contrib hExp (S6.mk 0 0 7 8 0 7) 3 = [] := by rfl
lemma contrib_hExp_3_9 : contrib hExp (S6.mk 0 0 11 2 4 5) 3 = [] := by rfl
lemma contrib_hExp_3_10 : contrib hExp (S6.mk 0 1 0 0 3 18) 3 = [] := by rfl
lemma contrib_hExp_3_11 : contrib hExp (S6.mk 0 1 0 6 3 12) 3 = [] := by rfl
lemma contrib_hExp_3_12 : contrib hExp (S6.mk 0 1 2 0 5 14) 3 = [] := by rfl
lemma contrib_hExp_3_13 : contrib hExp (S6.mk 0 1 4 0 1 16) 3 = [] := by rfl
lemma contrib_hExp_3_14 : contrib hExp (S6.mk 0 1 4 6 1 10) 3 = [] := by rfl
lemma contrib_hExp_3_15 : contrib hExp (S6.mk 0 1 4 6 7 4) 3 = [] := by rfl
lemma contrib_hExp_3_16 : contrib hExp (S6.mk 0 1 4 12 1 4) 3 = [] := by rfl
lemma contrib_hExp_3_17 : contrib hExp (S6.mk 0 1 6 6 3 6) 3 = [(S6.mk 0 1 0 4 2 3, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_18 : contrib hExp (S6.mk 0 1 8 6 5 2) 3 = [] := by rfl
lemma contrib_hExp_3_19 : contrib hExp (S6.mk 0 2 1 4 2 13) 3 = [] := by rfl
lemma contrib_hExp_3_20 : contrib hExp (S6.mk 0 2 3 4 4 9) 3 = [] := by rfl
lemma contrib_hExp_3_21 : contrib hExp (S6.mk 0 2 3 4 10 3) 3 = [] := by rfl
lemma contrib_hExp_3_22 : contrib hExp (S6.mk 0 2 5 4 6 5) 3 = [] := by rfl
lemma contrib_hExp_3_23 : contrib hExp (S6.mk 0 2 7 4 2 7) 3 = [(S6.mk 0 2 1 2 1 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_24 : contrib hExp (S6.mk 0 2 9 4 4 3) 3 = [(S6.mk 0 2 3 2 3 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_25 : contrib hExp (S6.mk 0 3 0 2 5 12) 3 = [] := by rfl
lemma contrib_hExp_3_26 : contrib hExp (S6.mk 0 3 6 2 5 6) 3 = [] := by rfl
lemma contrib_hExp_3_27 : contrib hExp (S6.mk 0 4 3 6 6 3) 3 = [] := by rfl
lemma contrib_hExp_3_28 : contrib hExp (S6.mk 0 4 5 6 2 5) 3 = [] := by rfl
lemma contrib_hExp_3_29 : contrib hExp (S6.mk 0 4 9 6 0 3) 3 = [] := by rfl
lemma contrib_hExp_3_30 : contrib hExp (S6.mk 0 5 0 4 1 12) 3 = [] := by rfl
lemma contrib_hExp_3_31 : contrib hExp (S6.mk 0 5 4 4 5 4) 3 = [] := by rfl
lemma contrib_hExp_3_32 : contrib hExp (S6.mk 0 5 6 4 1 6) 3 = [(S6.mk 0 5 0 2 0 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_33 : contrib hExp (S6.mk 0 5 8 4 3 2) 3 = [] := by rfl
lemma contrib_hExp_3_34 : contrib hExp (S6.mk 0 6 1 2 0 13) 3 = [] := by rfl
lemma contrib_hExp_3_35 : contrib hExp (S6.mk 0 7 4 6 1 4) 3 = [] := by rfl
lemma contrib_hExp_3_36 : contrib hExp (S6.mk 0 8 3 4 4 3) 3 = [] := by rfl
lemma contrib_hExp_3_37 : contrib hExp (S6.mk 1 0 0 3 2 16) 3 = [] := by rfl
lemma contrib_hExp_3_38 : contrib hExp (S6.mk 1 0 2 3 4 12) 3 = [] := by rfl
lemma contrib_hExp_3_39 : contrib hExp (S6.mk 1 0 4 3 0 14) 3 = [] := by rfl
lemma contrib_hExp_3_40 : contrib hExp (S6.mk 1 0 4 3 6 8) 3 = [] := by rfl
lemma contrib_hExp_3_41 : contrib hExp (S6.mk 1 0 4 3 12 2) 3 = [] := by rfl
lemma contrib_hExp_3_42 : contrib hExp (S6.mk 1 0 4 9 6 2) 3 = [] := by rfl
lemma contrib_hExp_3_43 : contrib hExp (S6.mk 1 0 8 3 4 6) 3 = [(S6.mk 1 0 2 1 3 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_44 : contrib hExp (S6.mk 1 0 10 3 0 8) 3 = [] := by rfl
lemma contrib_hExp_3_45 : contrib hExp (S6.mk 1 0 10 3 6 2) 3 = [] := by rfl
lemma contrib_hExp_3_46 : contrib hExp (S6.mk 1 1 1 1 1 17) 3 = [] := by rfl
lemma contrib_hExp_3_47 : contrib hExp (S6.mk 1 1 1 7 7 5) 3 = [] := by rfl
lemma contrib_hExp_3_48 : contrib hExp (S6.mk 1 1 5 7 5 3) 3 = [] := by rfl
lemma contrib_hExp_3_49 : contrib hExp (S6.mk 1 1 7 7 1 5) 3 = [(S6.mk 1 1 1 5 0 2, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_50 : contrib hExp (S6.mk 1 2 0 5 4 10) 3 = [] := by rfl
lemma contrib_hExp_3_51 : contrib hExp (S6.mk 1 2 0 5 10 4) 3 = [] := by rfl
lemma contrib_hExp_3_52 : contrib hExp (S6.mk 1 2 0 11 4 4) 3 = [] := by rfl
lemma contrib_hExp_3_53 : contrib hExp (S6.mk 1 2 2 5 6 6) 3 = [] := by rfl
lemma contrib_hExp_3_54 : contrib hExp (S6.mk 1 2 4 5 2 8) 3 = [] := by rfl
lemma contrib_hExp_3_55 : contrib hExp (S6.mk 1 2 4 5 8 2) 3 = [] := by rfl
lemma contrib_hExp_3_56 : contrib hExp (S6.mk 1 2 6 5 4 4) 3 = [(S6.mk 1 2 0 3 3 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_57 : contrib hExp (S6.mk 1 2 8 5 0 6) 3 = [] := by rfl
lemma contrib_hExp_3_58 : contrib hExp (S6.mk 1 2 10 5 2 2) 3 = [] := by rfl
lemma contrib_hExp_3_59 : contrib hExp (S6.mk 1 3 1 3 3 11) 3 = [] := by rfl
lemma contrib_hExp_3_60 : contrib hExp (S6.mk 1 3 1 3 9 5) 3 = [] := by rfl
lemma contrib_hExp_3_61 : contrib hExp (S6.mk 1 3 3 3 5 7) 3 = [] := by rfl
lemma contrib_hExp_3_62 : contrib hExp (S6.mk 1 3 3 3 11 1) 3 = [] := by rfl
lemma contrib_hExp_3_63 : contrib hExp (S6.mk 1 3 3 9 5 1) 3 = [] := by rfl
lemma contrib_hExp_3_64 : contrib hExp (S6.mk 1 3 9 3 5 1) 3 = [] := by rfl
lemma contrib_hExp_3_65 : contrib hExp (S6.mk 1 4 0 1 0 16) 3 = [] := by rfl
lemma contrib_hExp_3_66 : contrib hExp (S6.mk 1 4 0 7 6 4) 3 = [] := by rfl
lemma contrib_hExp_3_67 : contrib hExp (S6.mk 1 5 1 5 5 5) 3 = [] := by rfl
lemma contrib_hExp_3_68 : contrib hExp (S6.mk 1 5 3 5 1 7) 3 = [] := by rfl
lemma contrib_hExp_3_69 : contrib hExp (S6.mk 1 5 5 5 3 3) 3 = [] := by rfl
lemma contrib_hExp_3_70 : contrib hExp (S6.mk 1 6 0 3 2 10) 3 = [] := by rfl
lemma contrib_hExp_3_71 : contrib hExp (S6.mk 1 6 0 3 8 4) 3 = [] := by rfl
lemma contrib_hExp_3_72 : contrib hExp (S6.mk 1 6 2 3 4 6) 3 = [] := by rfl
lemma contrib_hExp_3_73 : contrib hExp (S6.mk 1 6 4 3 6 2) 3 = [] := by rfl
lemma contrib_hExp_3_74 : contrib hExp (S6.mk 1 8 4 5 2 2) 3 = [] := by rfl
lemma contrib_hExp_3_75 : contrib hExp (S6.mk 1 9 1 3 3 5) 3 = [] := by rfl
lemma contrib_hExp_3_76 : contrib hExp (S6.mk 1 9 3 3 5 1) 3 = [] := by rfl
lemma contrib_hExp_3_77 : contrib hExp (S6.mk 1 12 0 3 2 4) 3 = [] := by rfl
lemma contrib_hExp_3_78 : contrib hExp (S6.mk 2 0 1 4 0 15) 3 = [] := by rfl
lemma contrib_hExp_3_79 : contrib hExp (S6.mk 2 0 5 4 4 7) 3 = [] := by rfl
lemma contrib_hExp_3_80 : contrib hExp (S6.mk 2 0 7 4 0 9) 3 = [] := by rfl
lemma contrib_hExp_3_81 : contrib hExp (S6.mk 2 0 7 4 6 3) 3 = [(S6.mk 2 0 1 2 5 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_82 : contrib hExp (S6.mk 2 3 6 4 5 2) 3 = [(S6.mk 0 2 3 2 3 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 3 2 3 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_83 : contrib hExp (S6.mk 12 0 1 2 0 7) 3 = [] := by rfl
lemma contrib_hExp_3_84 : contrib hExp (S6.mk 12 0 1 8 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_85 : contrib hExp (S6.mk 12 0 7 2 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_86 : contrib hExp (S6.mk 12 1 2 0 5 2) 3 = [] := by rfl
lemma contrib_hExp_3_87 : contrib hExp (S6.mk 12 1 4 0 1 4) 3 = [] := by rfl
lemma contrib_hExp_3_88 : contrib hExp (S6.mk 12 1 6 0 3 0) 3 = [] := by rfl
lemma contrib_hExp_3_89 : contrib hExp (S6.mk 12 4 3 0 0 3) 3 = [] := by rfl
lemma contrib_hExp_3_90 : contrib hExp (S6.mk 12 6 1 2 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_91 : contrib hExp (S6.mk 13 0 2 3 4 0) 3 = [] := by rfl
lemma contrib_hExp_3_92 : contrib hExp (S6.mk 13 0 4 3 0 2) 3 = [] := by rfl
lemma contrib_hExp_3_93 : contrib hExp (S6.mk 13 2 2 5 0 0) 3 = [] := by rfl
lemma contrib_hExp_3_94 : contrib hExp (S6.mk 17 0 4 1 0 0) 3 = [] := by rfl
lemma contrib_hExp_3_95 : contrib hExp (S6.mk 18 0 1 2 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_96 : contrib hExp (S6.mk 18 1 0 0 3 0) 3 = [] := by rfl

lemma contrib_hExp_4_0 : contrib hExp (S6.mk 0 0 1 2 0 19) 4 = [] := by rfl
lemma contrib_hExp_4_1 : contrib hExp (S6.mk 0 0 1 2 6 13) 4 = [] := by rfl
lemma contrib_hExp_4_2 : contrib hExp (S6.mk 0 0 1 8 0 13) 4 = [] := by rfl
lemma contrib_hExp_4_3 : contrib hExp (S6.mk 0 0 5 2 4 11) 4 = [] := by rfl
lemma contrib_hExp_4_4 : contrib hExp (S6.mk 0 0 5 2 10 5) 4 = [] := by rfl
lemma contrib_hExp_4_5 : contrib hExp (S6.mk 0 0 5 8 4 5) 4 = [] := by rfl
lemma contrib_hExp_4_6 : contrib hExp (S6.mk 0 0 7 2 0 13) 4 = [] := by rfl
lemma contrib_hExp_4_7 : contrib hExp (S6.mk 0 0 7 2 6 7) 4 = [] := by rfl
lemma contrib_hExp_4_8 : contrib hExp (S6.mk 0 0 7 8 0 7) 4 = [] := by rfl
lemma contrib_hExp_4_9 : contrib hExp (S6.mk 0 0 11 2 4 5) 4 = [] := by rfl
lemma contrib_hExp_4_10 : contrib hExp (S6.mk 0 1 0 0 3 18) 4 = [] := by rfl
lemma contrib_hExp_4_11 : contrib hExp (S6.mk 0 1 0 6 3 12) 4 = [] := by rfl
lemma contrib_hExp_4_12 : contrib hExp (S6.mk 0 1 2 0 5 14) 4 = [] := by rfl
lemma contrib_hExp_4_13 : contrib hExp (S6.mk 0 1 4 0 1 16) 4 = [] := by rfl
lemma contrib_hExp_4_14 : contrib hExp (S6.mk 0 1 4 6 1 10) 4 = [] := by rfl
lemma contrib_hExp_4_15 : contrib hExp (S6.mk 0 1 4 6 7 4) 4 = [] := by rfl
lemma contrib_hExp_4_16 : contrib hExp (S6.mk 0 1 4 12 1 4) 4 = [] := by rfl
lemma contrib_hExp_4_17 : contrib hExp (S6.mk 0 1 6 6 3 6) 4 = [(S6.mk 0 1 0 3 3 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_4_18 : contrib hExp (S6.mk 0 1 8 6 5 2) 4 = [] := by rfl
lemma contrib_hExp_4_19 : contrib hExp (S6.mk 0 2 1 4 2 13) 4 = [] := by rfl
lemma contrib_hExp_4_20 : contrib hExp (S6.mk 0 2 3 4 4 9) 4 = [] := by rfl
lemma contrib_hExp_4_21 : contrib hExp (S6.mk 0 2 3 4 10 3) 4 = [] := by rfl
lemma contrib_hExp_4_22 : contrib hExp (S6.mk 0 2 5 4 6 5) 4 = [] := by rfl
lemma contrib_hExp_4_23 : contrib hExp (S6.mk 0 2 7 4 2 7) 4 = [(S6.mk 0 2 1 1 2 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_4_24 : contrib hExp (S6.mk 0 2 9 4 4 3) 4 = [(S6.mk 0 2 3 1 4 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_4_25 : contrib hExp (S6.mk 0 3 0 2 5 12) 4 = [] := by rfl
lemma contrib_hExp_4_26 : contrib hExp (S6.mk 0 3 6 2 5 6) 4 = [] := by rfl
lemma contrib_hExp_4_27 : contrib hExp (S6.mk 0 4 3 6 6 3) 4 = [] := by rfl
lemma contrib_hExp_4_28 : contrib hExp (S6.mk 0 4 5 6 2 5) 4 = [] := by rfl
lemma contrib_hExp_4_29 : contrib hExp (S6.mk 0 4 9 6 0 3) 4 = [] := by rfl
lemma contrib_hExp_4_30 : contrib hExp (S6.mk 0 5 0 4 1 12) 4 = [] := by rfl
lemma contrib_hExp_4_31 : contrib hExp (S6.mk 0 5 4 4 5 4) 4 = [] := by rfl
lemma contrib_hExp_4_32 : contrib hExp (S6.mk 0 5 6 4 1 6) 4 = [(S6.mk 0 5 0 1 1 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_4_33 : contrib hExp (S6.mk 0 5 8 4 3 2) 4 = [] := by rfl
lemma contrib_hExp_4_34 : contrib hExp (S6.mk 0 6 1 2 0 13) 4 = [] := by rfl
lemma contrib_hExp_4_35 : contrib hExp (S6.mk 0 7 4 6 1 4) 4 = [] := by rfl
lemma contrib_hExp_4_36 : contrib hExp (S6.mk 0 8 3 4 4 3) 4 = [] := by rfl
lemma contrib_hExp_4_37 : contrib hExp (S6.mk 1 0 0 3 2 16) 4 = [] := by rfl
lemma contrib_hExp_4_38 : contrib hExp (S6.mk 1 0 2 3 4 12) 4 = [] := by rfl
lemma contrib_hExp_4_39 : contrib hExp (S6.mk 1 0 4 3 0 14) 4 = [] := by rfl
lemma contrib_hExp_4_40 : contrib hExp (S6.mk 1 0 4 3 6 8) 4 = [] := by rfl
lemma contrib_hExp_4_41 : contrib hExp (S6.mk 1 0 4 3 12 2) 4 = [] := by rfl
lemma contrib_hExp_4_42 : contrib hExp (S6.mk 1 0 4 9 6 2) 4 = [] := by rfl
lemma contrib_hExp_4_43 : contrib hExp (S6.mk 1 0 8 3 4 6) 4 = [(S6.mk 1 0 2 0 4 3, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_4_44 : contrib hExp (S6.mk 1 0 10 3 0 8) 4 = [] := by rfl
lemma contrib_hExp_4_45 : contrib hExp (S6.mk 1 0 10 3 6 2) 4 = [] := by rfl
lemma contrib_hExp_4_46 : contrib hExp (S6.mk 1 1 1 1 1 17) 4 = [] := by rfl
lemma contrib_hExp_4_47 : contrib hExp (S6.mk 1 1 1 7 7 5) 4 = [] := by rfl
lemma contrib_hExp_4_48 : contrib hExp (S6.mk 1 1 5 7 5 3) 4 = [] := by rfl
lemma contrib_hExp_4_49 : contrib hExp (S6.mk 1 1 7 7 1 5) 4 = [(S6.mk 1 1 1 4 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_4_50 : contrib hExp (S6.mk 1 2 0 5 4 10) 4 = [] := by rfl
lemma contrib_hExp_4_51 : contrib hExp (S6.mk 1 2 0 5 10 4) 4 = [] := by rfl
lemma contrib_hExp_4_52 : contrib hExp (S6.mk 1 2 0 11 4 4) 4 = [] := by rfl
lemma contrib_hExp_4_53 : contrib hExp (S6.mk 1 2 2 5 6 6) 4 = [] := by rfl
lemma contrib_hExp_4_54 : contrib hExp (S6.mk 1 2 4 5 2 8) 4 = [] := by rfl
lemma contrib_hExp_4_55 : contrib hExp (S6.mk 1 2 4 5 8 2) 4 = [] := by rfl
lemma contrib_hExp_4_56 : contrib hExp (S6.mk 1 2 6 5 4 4) 4 = [(S6.mk 1 2 0 2 4 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_4_57 : contrib hExp (S6.mk 1 2 8 5 0 6) 4 = [] := by rfl
lemma contrib_hExp_4_58 : contrib hExp (S6.mk 1 2 10 5 2 2) 4 = [] := by rfl
lemma contrib_hExp_4_59 : contrib hExp (S6.mk 1 3 1 3 3 11) 4 = [] := by rfl
lemma contrib_hExp_4_60 : contrib hExp (S6.mk 1 3 1 3 9 5) 4 = [] := by rfl
lemma contrib_hExp_4_61 : contrib hExp (S6.mk 1 3 3 3 5 7) 4 = [] := by rfl
lemma contrib_hExp_4_62 : contrib hExp (S6.mk 1 3 3 3 11 1) 4 = [] := by rfl
lemma contrib_hExp_4_63 : contrib hExp (S6.mk 1 3 3 9 5 1) 4 = [] := by rfl
lemma contrib_hExp_4_64 : contrib hExp (S6.mk 1 3 9 3 5 1) 4 = [] := by rfl
lemma contrib_hExp_4_65 : contrib hExp (S6.mk 1 4 0 1 0 16) 4 = [] := by rfl
lemma contrib_hExp_4_66 : contrib hExp (S6.mk 1 4 0 7 6 4) 4 = [] := by rfl
lemma contrib_hExp_4_67 : contrib hExp (S6.mk 1 5 1 5 5 5) 4 = [] := by rfl
lemma contrib_hExp_4_68 : contrib hExp (S6.mk 1 5 3 5 1 7) 4 = [] := by rfl
lemma contrib_hExp_4_69 : contrib hExp (S6.mk 1 5 5 5 3 3) 4 = [] := by rfl
lemma contrib_hExp_4_70 : contrib hExp (S6.mk 1 6 0 3 2 10) 4 = [] := by rfl
lemma contrib_hExp_4_71 : contrib hExp (S6.mk 1 6 0 3 8 4) 4 = [] := by rfl
lemma contrib_hExp_4_72 : contrib hExp (S6.mk 1 6 2 3 4 6) 4 = [] := by rfl
lemma contrib_hExp_4_73 : contrib hExp (S6.mk 1 6 4 3 6 2) 4 = [] := by rfl
lemma contrib_hExp_4_74 : contrib hExp (S6.mk 1 8 4 5 2 2) 4 = [] := by rfl
lemma contrib_hExp_4_75 : contrib hExp (S6.mk 1 9 1 3 3 5) 4 = [] := by rfl
lemma contrib_hExp_4_76 : contrib hExp (S6.mk 1 9 3 3 5 1) 4 = [] := by rfl
lemma contrib_hExp_4_77 : contrib hExp (S6.mk 1 12 0 3 2 4) 4 = [] := by rfl
lemma contrib_hExp_4_78 : contrib hExp (S6.mk 2 0 1 4 0 15) 4 = [] := by rfl
lemma contrib_hExp_4_79 : contrib hExp (S6.mk 2 0 5 4 4 7) 4 = [] := by rfl
lemma contrib_hExp_4_80 : contrib hExp (S6.mk 2 0 7 4 0 9) 4 = [] := by rfl
lemma contrib_hExp_4_81 : contrib hExp (S6.mk 2 0 7 4 6 3) 4 = [(S6.mk 2 0 1 1 6 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_4_82 : contrib hExp (S6.mk 2 3 6 4 5 2) 4 = [(S6.mk 0 2 3 1 4 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 3 1 4 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_4_83 : contrib hExp (S6.mk 12 0 1 2 0 7) 4 = [] := by rfl
lemma contrib_hExp_4_84 : contrib hExp (S6.mk 12 0 1 8 0 1) 4 = [] := by rfl
lemma contrib_hExp_4_85 : contrib hExp (S6.mk 12 0 7 2 0 1) 4 = [] := by rfl
lemma contrib_hExp_4_86 : contrib hExp (S6.mk 12 1 2 0 5 2) 4 = [] := by rfl
lemma contrib_hExp_4_87 : contrib hExp (S6.mk 12 1 4 0 1 4) 4 = [] := by rfl
lemma contrib_hExp_4_88 : contrib hExp (S6.mk 12 1 6 0 3 0) 4 = [] := by rfl
lemma contrib_hExp_4_89 : contrib hExp (S6.mk 12 4 3 0 0 3) 4 = [] := by rfl
lemma contrib_hExp_4_90 : contrib hExp (S6.mk 12 6 1 2 0 1) 4 = [] := by rfl
lemma contrib_hExp_4_91 : contrib hExp (S6.mk 13 0 2 3 4 0) 4 = [] := by rfl
lemma contrib_hExp_4_92 : contrib hExp (S6.mk 13 0 4 3 0 2) 4 = [] := by rfl
lemma contrib_hExp_4_93 : contrib hExp (S6.mk 13 2 2 5 0 0) 4 = [] := by rfl
lemma contrib_hExp_4_94 : contrib hExp (S6.mk 17 0 4 1 0 0) 4 = [] := by rfl
lemma contrib_hExp_4_95 : contrib hExp (S6.mk 18 0 1 2 0 1) 4 = [] := by rfl
lemma contrib_hExp_4_96 : contrib hExp (S6.mk 18 1 0 0 3 0) 4 = [] := by rfl

lemma contrib_hExp_5_0 : contrib hExp (S6.mk 0 0 1 2 0 19) 5 = [] := by rfl
lemma contrib_hExp_5_1 : contrib hExp (S6.mk 0 0 1 2 6 13) 5 = [] := by rfl
lemma contrib_hExp_5_2 : contrib hExp (S6.mk 0 0 1 8 0 13) 5 = [] := by rfl
lemma contrib_hExp_5_3 : contrib hExp (S6.mk 0 0 5 2 4 11) 5 = [] := by rfl
lemma contrib_hExp_5_4 : contrib hExp (S6.mk 0 0 5 2 10 5) 5 = [] := by rfl
lemma contrib_hExp_5_5 : contrib hExp (S6.mk 0 0 5 8 4 5) 5 = [] := by rfl
lemma contrib_hExp_5_6 : contrib hExp (S6.mk 0 0 7 2 0 13) 5 = [] := by rfl
lemma contrib_hExp_5_7 : contrib hExp (S6.mk 0 0 7 2 6 7) 5 = [] := by rfl
lemma contrib_hExp_5_8 : contrib hExp (S6.mk 0 0 7 8 0 7) 5 = [] := by rfl
lemma contrib_hExp_5_9 : contrib hExp (S6.mk 0 0 11 2 4 5) 5 = [] := by rfl
lemma contrib_hExp_5_10 : contrib hExp (S6.mk 0 1 0 0 3 18) 5 = [] := by rfl
lemma contrib_hExp_5_11 : contrib hExp (S6.mk 0 1 0 6 3 12) 5 = [] := by rfl
lemma contrib_hExp_5_12 : contrib hExp (S6.mk 0 1 2 0 5 14) 5 = [] := by rfl
lemma contrib_hExp_5_13 : contrib hExp (S6.mk 0 1 4 0 1 16) 5 = [] := by rfl
lemma contrib_hExp_5_14 : contrib hExp (S6.mk 0 1 4 6 1 10) 5 = [] := by rfl
lemma contrib_hExp_5_15 : contrib hExp (S6.mk 0 1 4 6 7 4) 5 = [] := by rfl
lemma contrib_hExp_5_16 : contrib hExp (S6.mk 0 1 4 12 1 4) 5 = [] := by rfl
lemma contrib_hExp_5_17 : contrib hExp (S6.mk 0 1 6 6 3 6) 5 = [(S6.mk 0 1 0 3 2 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_18 : contrib hExp (S6.mk 0 1 8 6 5 2) 5 = [] := by rfl
lemma contrib_hExp_5_19 : contrib hExp (S6.mk 0 2 1 4 2 13) 5 = [] := by rfl
lemma contrib_hExp_5_20 : contrib hExp (S6.mk 0 2 3 4 4 9) 5 = [] := by rfl
lemma contrib_hExp_5_21 : contrib hExp (S6.mk 0 2 3 4 10 3) 5 = [] := by rfl
lemma contrib_hExp_5_22 : contrib hExp (S6.mk 0 2 5 4 6 5) 5 = [] := by rfl
lemma contrib_hExp_5_23 : contrib hExp (S6.mk 0 2 7 4 2 7) 5 = [(S6.mk 0 2 1 1 1 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_24 : contrib hExp (S6.mk 0 2 9 4 4 3) 5 = [(S6.mk 0 2 3 1 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_25 : contrib hExp (S6.mk 0 3 0 2 5 12) 5 = [] := by rfl
lemma contrib_hExp_5_26 : contrib hExp (S6.mk 0 3 6 2 5 6) 5 = [] := by rfl
lemma contrib_hExp_5_27 : contrib hExp (S6.mk 0 4 3 6 6 3) 5 = [] := by rfl
lemma contrib_hExp_5_28 : contrib hExp (S6.mk 0 4 5 6 2 5) 5 = [] := by rfl
lemma contrib_hExp_5_29 : contrib hExp (S6.mk 0 4 9 6 0 3) 5 = [] := by rfl
lemma contrib_hExp_5_30 : contrib hExp (S6.mk 0 5 0 4 1 12) 5 = [] := by rfl
lemma contrib_hExp_5_31 : contrib hExp (S6.mk 0 5 4 4 5 4) 5 = [] := by rfl
lemma contrib_hExp_5_32 : contrib hExp (S6.mk 0 5 6 4 1 6) 5 = [(S6.mk 0 5 0 1 0 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_33 : contrib hExp (S6.mk 0 5 8 4 3 2) 5 = [] := by rfl
lemma contrib_hExp_5_34 : contrib hExp (S6.mk 0 6 1 2 0 13) 5 = [] := by rfl
lemma contrib_hExp_5_35 : contrib hExp (S6.mk 0 7 4 6 1 4) 5 = [] := by rfl
lemma contrib_hExp_5_36 : contrib hExp (S6.mk 0 8 3 4 4 3) 5 = [] := by rfl
lemma contrib_hExp_5_37 : contrib hExp (S6.mk 1 0 0 3 2 16) 5 = [] := by rfl
lemma contrib_hExp_5_38 : contrib hExp (S6.mk 1 0 2 3 4 12) 5 = [] := by rfl
lemma contrib_hExp_5_39 : contrib hExp (S6.mk 1 0 4 3 0 14) 5 = [] := by rfl
lemma contrib_hExp_5_40 : contrib hExp (S6.mk 1 0 4 3 6 8) 5 = [] := by rfl
lemma contrib_hExp_5_41 : contrib hExp (S6.mk 1 0 4 3 12 2) 5 = [] := by rfl
lemma contrib_hExp_5_42 : contrib hExp (S6.mk 1 0 4 9 6 2) 5 = [] := by rfl
lemma contrib_hExp_5_43 : contrib hExp (S6.mk 1 0 8 3 4 6) 5 = [(S6.mk 1 0 2 0 3 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_44 : contrib hExp (S6.mk 1 0 10 3 0 8) 5 = [] := by rfl
lemma contrib_hExp_5_45 : contrib hExp (S6.mk 1 0 10 3 6 2) 5 = [] := by rfl
lemma contrib_hExp_5_46 : contrib hExp (S6.mk 1 1 1 1 1 17) 5 = [] := by rfl
lemma contrib_hExp_5_47 : contrib hExp (S6.mk 1 1 1 7 7 5) 5 = [] := by rfl
lemma contrib_hExp_5_48 : contrib hExp (S6.mk 1 1 5 7 5 3) 5 = [] := by rfl
lemma contrib_hExp_5_49 : contrib hExp (S6.mk 1 1 7 7 1 5) 5 = [(S6.mk 1 1 1 4 0 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_50 : contrib hExp (S6.mk 1 2 0 5 4 10) 5 = [] := by rfl
lemma contrib_hExp_5_51 : contrib hExp (S6.mk 1 2 0 5 10 4) 5 = [] := by rfl
lemma contrib_hExp_5_52 : contrib hExp (S6.mk 1 2 0 11 4 4) 5 = [] := by rfl
lemma contrib_hExp_5_53 : contrib hExp (S6.mk 1 2 2 5 6 6) 5 = [] := by rfl
lemma contrib_hExp_5_54 : contrib hExp (S6.mk 1 2 4 5 2 8) 5 = [] := by rfl
lemma contrib_hExp_5_55 : contrib hExp (S6.mk 1 2 4 5 8 2) 5 = [] := by rfl
lemma contrib_hExp_5_56 : contrib hExp (S6.mk 1 2 6 5 4 4) 5 = [(S6.mk 1 2 0 2 3 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_57 : contrib hExp (S6.mk 1 2 8 5 0 6) 5 = [] := by rfl
lemma contrib_hExp_5_58 : contrib hExp (S6.mk 1 2 10 5 2 2) 5 = [] := by rfl
lemma contrib_hExp_5_59 : contrib hExp (S6.mk 1 3 1 3 3 11) 5 = [] := by rfl
lemma contrib_hExp_5_60 : contrib hExp (S6.mk 1 3 1 3 9 5) 5 = [] := by rfl
lemma contrib_hExp_5_61 : contrib hExp (S6.mk 1 3 3 3 5 7) 5 = [] := by rfl
lemma contrib_hExp_5_62 : contrib hExp (S6.mk 1 3 3 3 11 1) 5 = [] := by rfl
lemma contrib_hExp_5_63 : contrib hExp (S6.mk 1 3 3 9 5 1) 5 = [] := by rfl
lemma contrib_hExp_5_64 : contrib hExp (S6.mk 1 3 9 3 5 1) 5 = [] := by rfl
lemma contrib_hExp_5_65 : contrib hExp (S6.mk 1 4 0 1 0 16) 5 = [] := by rfl
lemma contrib_hExp_5_66 : contrib hExp (S6.mk 1 4 0 7 6 4) 5 = [] := by rfl
lemma contrib_hExp_5_67 : contrib hExp (S6.mk 1 5 1 5 5 5) 5 = [] := by rfl
lemma contrib_hExp_5_68 : contrib hExp (S6.mk 1 5 3 5 1 7) 5 = [] := by rfl
lemma contrib_hExp_5_69 : contrib hExp (S6.mk 1 5 5 5 3 3) 5 = [] := by rfl
lemma contrib_hExp_5_70 : contrib hExp (S6.mk 1 6 0 3 2 10) 5 = [] := by rfl
lemma contrib_hExp_5_71 : contrib hExp (S6.mk 1 6 0 3 8 4) 5 = [] := by rfl
lemma contrib_hExp_5_72 : contrib hExp (S6.mk 1 6 2 3 4 6) 5 = [] := by rfl
lemma contrib_hExp_5_73 : contrib hExp (S6.mk 1 6 4 3 6 2) 5 = [] := by rfl
lemma contrib_hExp_5_74 : contrib hExp (S6.mk 1 8 4 5 2 2) 5 = [] := by rfl
lemma contrib_hExp_5_75 : contrib hExp (S6.mk 1 9 1 3 3 5) 5 = [] := by rfl
lemma contrib_hExp_5_76 : contrib hExp (S6.mk 1 9 3 3 5 1) 5 = [] := by rfl
lemma contrib_hExp_5_77 : contrib hExp (S6.mk 1 12 0 3 2 4) 5 = [] := by rfl
lemma contrib_hExp_5_78 : contrib hExp (S6.mk 2 0 1 4 0 15) 5 = [] := by rfl
lemma contrib_hExp_5_79 : contrib hExp (S6.mk 2 0 5 4 4 7) 5 = [] := by rfl
lemma contrib_hExp_5_80 : contrib hExp (S6.mk 2 0 7 4 0 9) 5 = [] := by rfl
lemma contrib_hExp_5_81 : contrib hExp (S6.mk 2 0 7 4 6 3) 5 = [(S6.mk 2 0 1 1 5 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_82 : contrib hExp (S6.mk 2 3 6 4 5 2) 5 = [(S6.mk 0 2 3 1 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 3 1 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_83 : contrib hExp (S6.mk 12 0 1 2 0 7) 5 = [] := by rfl
lemma contrib_hExp_5_84 : contrib hExp (S6.mk 12 0 1 8 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_85 : contrib hExp (S6.mk 12 0 7 2 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_86 : contrib hExp (S6.mk 12 1 2 0 5 2) 5 = [] := by rfl
lemma contrib_hExp_5_87 : contrib hExp (S6.mk 12 1 4 0 1 4) 5 = [] := by rfl
lemma contrib_hExp_5_88 : contrib hExp (S6.mk 12 1 6 0 3 0) 5 = [] := by rfl
lemma contrib_hExp_5_89 : contrib hExp (S6.mk 12 4 3 0 0 3) 5 = [] := by rfl
lemma contrib_hExp_5_90 : contrib hExp (S6.mk 12 6 1 2 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_91 : contrib hExp (S6.mk 13 0 2 3 4 0) 5 = [] := by rfl
lemma contrib_hExp_5_92 : contrib hExp (S6.mk 13 0 4 3 0 2) 5 = [] := by rfl
lemma contrib_hExp_5_93 : contrib hExp (S6.mk 13 2 2 5 0 0) 5 = [] := by rfl
lemma contrib_hExp_5_94 : contrib hExp (S6.mk 17 0 4 1 0 0) 5 = [] := by rfl
lemma contrib_hExp_5_95 : contrib hExp (S6.mk 18 0 1 2 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_96 : contrib hExp (S6.mk 18 1 0 0 3 0) 5 = [] := by rfl

lemma contrib_h2Exp0_0_0 : contrib (h2Exp 0) (S6.mk 0 0 1 2 0 19) 0 = [] := by rfl
lemma contrib_h2Exp0_0_1 : contrib (h2Exp 0) (S6.mk 0 0 1 2 6 13) 0 = [] := by rfl
lemma contrib_h2Exp0_0_2 : contrib (h2Exp 0) (S6.mk 0 0 1 8 0 13) 0 = [] := by rfl
lemma contrib_h2Exp0_0_3 : contrib (h2Exp 0) (S6.mk 0 0 5 2 4 11) 0 = [] := by rfl
lemma contrib_h2Exp0_0_4 : contrib (h2Exp 0) (S6.mk 0 0 5 2 10 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_5 : contrib (h2Exp 0) (S6.mk 0 0 5 8 4 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_6 : contrib (h2Exp 0) (S6.mk 0 0 7 2 0 13) 0 = [] := by rfl
lemma contrib_h2Exp0_0_7 : contrib (h2Exp 0) (S6.mk 0 0 7 2 6 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_8 : contrib (h2Exp 0) (S6.mk 0 0 7 8 0 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_9 : contrib (h2Exp 0) (S6.mk 0 0 11 2 4 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_10 : contrib (h2Exp 0) (S6.mk 0 1 0 0 3 18) 0 = [] := by rfl
lemma contrib_h2Exp0_0_11 : contrib (h2Exp 0) (S6.mk 0 1 0 6 3 12) 0 = [] := by rfl
lemma contrib_h2Exp0_0_12 : contrib (h2Exp 0) (S6.mk 0 1 2 0 5 14) 0 = [] := by rfl
lemma contrib_h2Exp0_0_13 : contrib (h2Exp 0) (S6.mk 0 1 4 0 1 16) 0 = [] := by rfl
lemma contrib_h2Exp0_0_14 : contrib (h2Exp 0) (S6.mk 0 1 4 6 1 10) 0 = [] := by rfl
lemma contrib_h2Exp0_0_15 : contrib (h2Exp 0) (S6.mk 0 1 4 6 7 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_16 : contrib (h2Exp 0) (S6.mk 0 1 4 12 1 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_17 : contrib (h2Exp 0) (S6.mk 0 1 6 6 3 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_18 : contrib (h2Exp 0) (S6.mk 0 1 8 6 5 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_19 : contrib (h2Exp 0) (S6.mk 0 2 1 4 2 13) 0 = [] := by rfl
lemma contrib_h2Exp0_0_20 : contrib (h2Exp 0) (S6.mk 0 2 3 4 4 9) 0 = [] := by rfl
lemma contrib_h2Exp0_0_21 : contrib (h2Exp 0) (S6.mk 0 2 3 4 10 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_22 : contrib (h2Exp 0) (S6.mk 0 2 5 4 6 5) 0 = [(S6.mk 1 0 1 2 4 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_23 : contrib (h2Exp 0) (S6.mk 0 2 7 4 2 7) 0 = [(S6.mk 1 0 3 2 0 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_24 : contrib (h2Exp 0) (S6.mk 0 2 9 4 4 3) 0 = [(S6.mk 1 0 5 2 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_25 : contrib (h2Exp 0) (S6.mk 0 3 0 2 5 12) 0 = [] := by rfl
lemma contrib_h2Exp0_0_26 : contrib (h2Exp 0) (S6.mk 0 3 6 2 5 6) 0 = [(S6.mk 1 1 2 0 3 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_27 : contrib (h2Exp 0) (S6.mk 0 4 3 6 6 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_28 : contrib (h2Exp 0) (S6.mk 0 4 5 6 2 5) 0 = [(S6.mk 1 2 1 4 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_29 : contrib (h2Exp 0) (S6.mk 0 4 9 6 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_30 : contrib (h2Exp 0) (S6.mk 0 5 0 4 1 12) 0 = [] := by rfl
lemma contrib_h2Exp0_0_31 : contrib (h2Exp 0) (S6.mk 0 5 4 4 5 4) 0 = [(S6.mk 1 0 1 2 4 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 3 0 2 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_32 : contrib (h2Exp 0) (S6.mk 0 5 6 4 1 6) 0 = [(S6.mk 1 0 3 2 0 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_33 : contrib (h2Exp 0) (S6.mk 0 5 8 4 3 2) 0 = [(S6.mk 1 0 5 2 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_34 : contrib (h2Exp 0) (S6.mk 0 6 1 2 0 13) 0 = [] := by rfl
lemma contrib_h2Exp0_0_35 : contrib (h2Exp 0) (S6.mk 0 7 4 6 1 4) 0 = [(S6.mk 1 2 1 4 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_36 : contrib (h2Exp 0) (S6.mk 0 8 3 4 4 3) 0 = [(S6.mk 1 3 0 2 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_37 : contrib (h2Exp 0) (S6.mk 1 0 0 3 2 16) 0 = [] := by rfl
lemma contrib_h2Exp0_0_38 : contrib (h2Exp 0) (S6.mk 1 0 2 3 4 12) 0 = [] := by rfl
lemma contrib_h2Exp0_0_39 : contrib (h2Exp 0) (S6.mk 1 0 4 3 0 14) 0 = [] := by rfl
lemma contrib_h2Exp0_0_40 : contrib (h2Exp 0) (S6.mk 1 0 4 3 6 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_41 : contrib (h2Exp 0) (S6.mk 1 0 4 3 12 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_42 : contrib (h2Exp 0) (S6.mk 1 0 4 9 6 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_43 : contrib (h2Exp 0) (S6.mk 1 0 8 3 4 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_44 : contrib (h2Exp 0) (S6.mk 1 0 10 3 0 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_45 : contrib (h2Exp 0) (S6.mk 1 0 10 3 6 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_46 : contrib (h2Exp 0) (S6.mk 1 1 1 1 1 17) 0 = [] := by rfl
lemma contrib_h2Exp0_0_47 : contrib (h2Exp 0) (S6.mk 1 1 1 7 7 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_48 : contrib (h2Exp 0) (S6.mk 1 1 5 7 5 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_49 : contrib (h2Exp 0) (S6.mk 1 1 7 7 1 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_50 : contrib (h2Exp 0) (S6.mk 1 2 0 5 4 10) 0 = [] := by rfl
lemma contrib_h2Exp0_0_51 : contrib (h2Exp 0) (S6.mk 1 2 0 5 10 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_52 : contrib (h2Exp 0) (S6.mk 1 2 0 11 4 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_53 : contrib (h2Exp 0) (S6.mk 1 2 2 5 6 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_54 : contrib (h2Exp 0) (S6.mk 1 2 4 5 2 8) 0 = [(S6.mk 2 0 0 3 0 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_55 : contrib (h2Exp 0) (S6.mk 1 2 4 5 8 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_56 : contrib (h2Exp 0) (S6.mk 1 2 6 5 4 4) 0 = [(S6.mk 2 0 2 3 2 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_57 : contrib (h2Exp 0) (S6.mk 1 2 8 5 0 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_58 : contrib (h2Exp 0) (S6.mk 1 2 10 5 2 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_59 : contrib (h2Exp 0) (S6.mk 1 3 1 3 3 11) 0 = [] := by rfl
lemma contrib_h2Exp0_0_60 : contrib (h2Exp 0) (S6.mk 1 3 1 3 9 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_61 : contrib (h2Exp 0) (S6.mk 1 3 3 3 5 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_62 : contrib (h2Exp 0) (S6.mk 1 3 3 3 11 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_63 : contrib (h2Exp 0) (S6.mk 1 3 3 9 5 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_64 : contrib (h2Exp 0) (S6.mk 1 3 9 3 5 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_65 : contrib (h2Exp 0) (S6.mk 1 4 0 1 0 16) 0 = [] := by rfl
lemma contrib_h2Exp0_0_66 : contrib (h2Exp 0) (S6.mk 1 4 0 7 6 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_67 : contrib (h2Exp 0) (S6.mk 1 5 1 5 5 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_68 : contrib (h2Exp 0) (S6.mk 1 5 3 5 1 7) 0 = [(S6.mk 2 0 0 3 0 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_69 : contrib (h2Exp 0) (S6.mk 1 5 5 5 3 3) 0 = [(S6.mk 2 0 2 3 2 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 3 1 3 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_70 : contrib (h2Exp 0) (S6.mk 1 6 0 3 2 10) 0 = [] := by rfl
lemma contrib_h2Exp0_0_71 : contrib (h2Exp 0) (S6.mk 1 6 0 3 8 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_72 : contrib (h2Exp 0) (S6.mk 1 6 2 3 4 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_73 : contrib (h2Exp 0) (S6.mk 1 6 4 3 6 2) 0 = [(S6.mk 2 1 1 1 5 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_74 : contrib (h2Exp 0) (S6.mk 1 8 4 5 2 2) 0 = [(S6.mk 2 3 1 3 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_75 : contrib (h2Exp 0) (S6.mk 1 9 1 3 3 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_76 : contrib (h2Exp 0) (S6.mk 1 9 3 3 5 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_77 : contrib (h2Exp 0) (S6.mk 1 12 0 3 2 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_78 : contrib (h2Exp 0) (S6.mk 2 0 1 4 0 15) 0 = [] := by rfl
lemma contrib_h2Exp0_0_79 : contrib (h2Exp 0) (S6.mk 2 0 5 4 4 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_80 : contrib (h2Exp 0) (S6.mk 2 0 7 4 0 9) 0 = [] := by rfl
lemma contrib_h2Exp0_0_81 : contrib (h2Exp 0) (S6.mk 2 0 7 4 6 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_82 : contrib (h2Exp 0) (S6.mk 2 3 6 4 5 2) 0 = [(S6.mk 1 0 5 2 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_83 : contrib (h2Exp 0) (S6.mk 12 0 1 2 0 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_84 : contrib (h2Exp 0) (S6.mk 12 0 1 8 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_85 : contrib (h2Exp 0) (S6.mk 12 0 7 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_86 : contrib (h2Exp 0) (S6.mk 12 1 2 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_87 : contrib (h2Exp 0) (S6.mk 12 1 4 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_88 : contrib (h2Exp 0) (S6.mk 12 1 6 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_89 : contrib (h2Exp 0) (S6.mk 12 4 3 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_90 : contrib (h2Exp 0) (S6.mk 12 6 1 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_91 : contrib (h2Exp 0) (S6.mk 13 0 2 3 4 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_92 : contrib (h2Exp 0) (S6.mk 13 0 4 3 0 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_93 : contrib (h2Exp 0) (S6.mk 13 2 2 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_94 : contrib (h2Exp 0) (S6.mk 17 0 4 1 0 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_95 : contrib (h2Exp 0) (S6.mk 18 0 1 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_96 : contrib (h2Exp 0) (S6.mk 18 1 0 0 3 0) 0 = [] := by rfl

lemma contrib_h2Exp1_0_0 : contrib (h2Exp 1) (S6.mk 0 0 1 2 0 19) 0 = [] := by rfl
lemma contrib_h2Exp1_0_1 : contrib (h2Exp 1) (S6.mk 0 0 1 2 6 13) 0 = [] := by rfl
lemma contrib_h2Exp1_0_2 : contrib (h2Exp 1) (S6.mk 0 0 1 8 0 13) 0 = [] := by rfl
lemma contrib_h2Exp1_0_3 : contrib (h2Exp 1) (S6.mk 0 0 5 2 4 11) 0 = [] := by rfl
lemma contrib_h2Exp1_0_4 : contrib (h2Exp 1) (S6.mk 0 0 5 2 10 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_5 : contrib (h2Exp 1) (S6.mk 0 0 5 8 4 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_6 : contrib (h2Exp 1) (S6.mk 0 0 7 2 0 13) 0 = [] := by rfl
lemma contrib_h2Exp1_0_7 : contrib (h2Exp 1) (S6.mk 0 0 7 2 6 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_8 : contrib (h2Exp 1) (S6.mk 0 0 7 8 0 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_9 : contrib (h2Exp 1) (S6.mk 0 0 11 2 4 5) 0 = [(S6.mk 1 0 3 0 3 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_10 : contrib (h2Exp 1) (S6.mk 0 1 0 0 3 18) 0 = [] := by rfl
lemma contrib_h2Exp1_0_11 : contrib (h2Exp 1) (S6.mk 0 1 0 6 3 12) 0 = [] := by rfl
lemma contrib_h2Exp1_0_12 : contrib (h2Exp 1) (S6.mk 0 1 2 0 5 14) 0 = [] := by rfl
lemma contrib_h2Exp1_0_13 : contrib (h2Exp 1) (S6.mk 0 1 4 0 1 16) 0 = [] := by rfl
lemma contrib_h2Exp1_0_14 : contrib (h2Exp 1) (S6.mk 0 1 4 6 1 10) 0 = [] := by rfl
lemma contrib_h2Exp1_0_15 : contrib (h2Exp 1) (S6.mk 0 1 4 6 7 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_16 : contrib (h2Exp 1) (S6.mk 0 1 4 12 1 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_17 : contrib (h2Exp 1) (S6.mk 0 1 6 6 3 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_18 : contrib (h2Exp 1) (S6.mk 0 1 8 6 5 2) 0 = [(S6.mk 1 1 0 4 4 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_19 : contrib (h2Exp 1) (S6.mk 0 2 1 4 2 13) 0 = [] := by rfl
lemma contrib_h2Exp1_0_20 : contrib (h2Exp 1) (S6.mk 0 2 3 4 4 9) 0 = [] := by rfl
lemma contrib_h2Exp1_0_21 : contrib (h2Exp 1) (S6.mk 0 2 3 4 10 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_22 : contrib (h2Exp 1) (S6.mk 0 2 5 4 6 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_23 : contrib (h2Exp 1) (S6.mk 0 2 7 4 2 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_24 : contrib (h2Exp 1) (S6.mk 0 2 9 4 4 3) 0 = [(S6.mk 1 2 1 2 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_25 : contrib (h2Exp 1) (S6.mk 0 3 0 2 5 12) 0 = [] := by rfl
lemma contrib_h2Exp1_0_26 : contrib (h2Exp 1) (S6.mk 0 3 6 2 5 6) 0 = [(S6.mk 1 0 3 0 3 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_27 : contrib (h2Exp 1) (S6.mk 0 4 3 6 6 3) 0 = [(S6.mk 1 1 0 4 4 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_28 : contrib (h2Exp 1) (S6.mk 0 4 5 6 2 5) 0 = [(S6.mk 1 1 2 4 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_29 : contrib (h2Exp 1) (S6.mk 0 4 9 6 0 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_30 : contrib (h2Exp 1) (S6.mk 0 5 0 4 1 12) 0 = [] := by rfl
lemma contrib_h2Exp1_0_31 : contrib (h2Exp 1) (S6.mk 0 5 4 4 5 4) 0 = [(S6.mk 1 2 1 2 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_32 : contrib (h2Exp 1) (S6.mk 0 5 6 4 1 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_33 : contrib (h2Exp 1) (S6.mk 0 5 8 4 3 2) 0 = [(S6.mk 1 5 0 2 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_34 : contrib (h2Exp 1) (S6.mk 0 6 1 2 0 13) 0 = [] := by rfl
lemma contrib_h2Exp1_0_35 : contrib (h2Exp 1) (S6.mk 0 7 4 6 1 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_36 : contrib (h2Exp 1) (S6.mk 0 8 3 4 4 3) 0 = [(S6.mk 1 5 0 2 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_37 : contrib (h2Exp 1) (S6.mk 1 0 0 3 2 16) 0 = [] := by rfl
lemma contrib_h2Exp1_0_38 : contrib (h2Exp 1) (S6.mk 1 0 2 3 4 12) 0 = [] := by rfl
lemma contrib_h2Exp1_0_39 : contrib (h2Exp 1) (S6.mk 1 0 4 3 0 14) 0 = [] := by rfl
lemma contrib_h2Exp1_0_40 : contrib (h2Exp 1) (S6.mk 1 0 4 3 6 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_41 : contrib (h2Exp 1) (S6.mk 1 0 4 3 12 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_42 : contrib (h2Exp 1) (S6.mk 1 0 4 9 6 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_43 : contrib (h2Exp 1) (S6.mk 1 0 8 3 4 6) 0 = [(S6.mk 1 0 3 0 3 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 0 0 1 3 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_44 : contrib (h2Exp 1) (S6.mk 1 0 10 3 0 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_45 : contrib (h2Exp 1) (S6.mk 1 0 10 3 6 2) 0 = [(S6.mk 2 0 2 1 5 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_46 : contrib (h2Exp 1) (S6.mk 1 1 1 1 1 17) 0 = [] := by rfl
lemma contrib_h2Exp1_0_47 : contrib (h2Exp 1) (S6.mk 1 1 1 7 7 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_48 : contrib (h2Exp 1) (S6.mk 1 1 5 7 5 3) 0 = [(S6.mk 1 1 0 4 4 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_49 : contrib (h2Exp 1) (S6.mk 1 1 7 7 1 5) 0 = [(S6.mk 1 1 2 4 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_50 : contrib (h2Exp 1) (S6.mk 1 2 0 5 4 10) 0 = [] := by rfl
lemma contrib_h2Exp1_0_51 : contrib (h2Exp 1) (S6.mk 1 2 0 5 10 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_52 : contrib (h2Exp 1) (S6.mk 1 2 0 11 4 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_53 : contrib (h2Exp 1) (S6.mk 1 2 2 5 6 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_54 : contrib (h2Exp 1) (S6.mk 1 2 4 5 2 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_55 : contrib (h2Exp 1) (S6.mk 1 2 4 5 8 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_56 : contrib (h2Exp 1) (S6.mk 1 2 6 5 4 4) 0 = [(S6.mk 1 2 1 2 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_57 : contrib (h2Exp 1) (S6.mk 1 2 8 5 0 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_58 : contrib (h2Exp 1) (S6.mk 1 2 10 5 2 2) 0 = [(S6.mk 2 2 2 3 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_59 : contrib (h2Exp 1) (S6.mk 1 3 1 3 3 11) 0 = [] := by rfl
lemma contrib_h2Exp1_0_60 : contrib (h2Exp 1) (S6.mk 1 3 1 3 9 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_61 : contrib (h2Exp 1) (S6.mk 1 3 3 3 5 7) 0 = [(S6.mk 2 0 0 1 3 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_62 : contrib (h2Exp 1) (S6.mk 1 3 3 3 11 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_63 : contrib (h2Exp 1) (S6.mk 1 3 3 9 5 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_64 : contrib (h2Exp 1) (S6.mk 1 3 9 3 5 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_65 : contrib (h2Exp 1) (S6.mk 1 4 0 1 0 16) 0 = [] := by rfl
lemma contrib_h2Exp1_0_66 : contrib (h2Exp 1) (S6.mk 1 4 0 7 6 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_67 : contrib (h2Exp 1) (S6.mk 1 5 1 5 5 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_68 : contrib (h2Exp 1) (S6.mk 1 5 3 5 1 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_69 : contrib (h2Exp 1) (S6.mk 1 5 5 5 3 3) 0 = [(S6.mk 1 5 0 2 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 2 2 3 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_70 : contrib (h2Exp 1) (S6.mk 1 6 0 3 2 10) 0 = [] := by rfl
lemma contrib_h2Exp1_0_71 : contrib (h2Exp 1) (S6.mk 1 6 0 3 8 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_72 : contrib (h2Exp 1) (S6.mk 1 6 2 3 4 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_73 : contrib (h2Exp 1) (S6.mk 1 6 4 3 6 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_74 : contrib (h2Exp 1) (S6.mk 1 8 4 5 2 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_75 : contrib (h2Exp 1) (S6.mk 1 9 1 3 3 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_76 : contrib (h2Exp 1) (S6.mk 1 9 3 3 5 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_77 : contrib (h2Exp 1) (S6.mk 1 12 0 3 2 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_78 : contrib (h2Exp 1) (S6.mk 2 0 1 4 0 15) 0 = [] := by rfl
lemma contrib_h2Exp1_0_79 : contrib (h2Exp 1) (S6.mk 2 0 5 4 4 7) 0 = [(S6.mk 2 0 0 1 3 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_80 : contrib (h2Exp 1) (S6.mk 2 0 7 4 0 9) 0 = [] := by rfl
lemma contrib_h2Exp1_0_81 : contrib (h2Exp 1) (S6.mk 2 0 7 4 6 3) 0 = [(S6.mk 2 0 2 1 5 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_82 : contrib (h2Exp 1) (S6.mk 2 3 6 4 5 2) 0 = [(S6.mk 1 2 1 2 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_83 : contrib (h2Exp 1) (S6.mk 12 0 1 2 0 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_84 : contrib (h2Exp 1) (S6.mk 12 0 1 8 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_85 : contrib (h2Exp 1) (S6.mk 12 0 7 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_86 : contrib (h2Exp 1) (S6.mk 12 1 2 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_87 : contrib (h2Exp 1) (S6.mk 12 1 4 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_88 : contrib (h2Exp 1) (S6.mk 12 1 6 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_89 : contrib (h2Exp 1) (S6.mk 12 4 3 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_90 : contrib (h2Exp 1) (S6.mk 12 6 1 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_91 : contrib (h2Exp 1) (S6.mk 13 0 2 3 4 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_92 : contrib (h2Exp 1) (S6.mk 13 0 4 3 0 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_93 : contrib (h2Exp 1) (S6.mk 13 2 2 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_94 : contrib (h2Exp 1) (S6.mk 17 0 4 1 0 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_95 : contrib (h2Exp 1) (S6.mk 18 0 1 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_96 : contrib (h2Exp 1) (S6.mk 18 1 0 0 3 0) 0 = [] := by rfl

lemma contrib_h2Exp2_0_0 : contrib (h2Exp 2) (S6.mk 0 0 1 2 0 19) 0 = [] := by rfl
lemma contrib_h2Exp2_0_1 : contrib (h2Exp 2) (S6.mk 0 0 1 2 6 13) 0 = [] := by rfl
lemma contrib_h2Exp2_0_2 : contrib (h2Exp 2) (S6.mk 0 0 1 8 0 13) 0 = [] := by rfl
lemma contrib_h2Exp2_0_3 : contrib (h2Exp 2) (S6.mk 0 0 5 2 4 11) 0 = [] := by rfl
lemma contrib_h2Exp2_0_4 : contrib (h2Exp 2) (S6.mk 0 0 5 2 10 5) 0 = [] := by rfl
lemma contrib_h2Exp2_0_5 : contrib (h2Exp 2) (S6.mk 0 0 5 8 4 5) 0 = [(S6.mk 1 0 2 1 3 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp2_0_6 : contrib (h2Exp 2) (S6.mk 0 0 7 2 0 13) 0 = [] := by rfl
lemma contrib_h2Exp2_0_7 : contrib (h2Exp 2) (S6.mk 0 0 7 2 6 7) 0 = [] := by rfl
lemma contrib_h2Exp2_0_8 : contrib (h2Exp 2) (S6.mk 0 0 7 8 0 7) 0 = [] := by rfl
lemma contrib_h2Exp2_0_9 : contrib (h2Exp 2) (S6.mk 0 0 11 2 4 5) 0 = [] := by rfl
lemma contrib_h2Exp2_0_10 : contrib (h2Exp 2) (S6.mk 0 1 0 0 3 18) 0 = [] := by rfl
lemma contrib_h2Exp2_0_11 : contrib (h2Exp 2) (S6.mk 0 1 0 6 3 12) 0 = [] := by rfl
lemma contrib_h2Exp2_0_12 : contrib (h2Exp 2) (S6.mk 0 1 2 0 5 14) 0 = [] := by rfl
lemma contrib_h2Exp2_0_13 : contrib (h2Exp 2) (S6.mk 0 1 4 0 1 16) 0 = [] := by rfl
lemma contrib_h2Exp2_0_14 : contrib (h2Exp 2) (S6.mk 0 1 4 6 1 10) 0 = [] := by rfl
lemma contrib_h2Exp2_0_15 : contrib (h2Exp 2) (S6.mk 0 1 4 6 7 4) 0 = [] := by rfl
lemma contrib_h2Exp2_0_16 : contrib (h2Exp 2) (S6.mk 0 1 4 12 1 4) 0 = [(S6.mk 1 1 1 5 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp2_0_17 : contrib (h2Exp 2) (S6.mk 0 1 6 6 3 6) 0 = [] := by rfl
lemma contrib_h2Exp2_0_18 : contrib (h2Exp 2) (S6.mk 0 1 8 6 5 2) 0 = [] := by rfl
lemma contrib_h2Exp2_0_19 : contrib (h2Exp 2) (S6.mk 0 2 1 4 2 13) 0 = [] := by rfl
lemma contrib_h2Exp2_0_20 : contrib (h2Exp 2) (S6.mk 0 2 3 4 4 9) 0 = [] := by rfl
lemma contrib_h2Exp2_0_21 : contrib (h2Exp 2) (S6.mk 0 2 3 4 10 3) 0 = [] := by rfl
lemma contrib_h2Exp2_0_22 : contrib (h2Exp 2) (S6.mk 0 2 5 4 6 5) 0 = [] := by rfl
lemma contrib_h2Exp2_0_23 : contrib (h2Exp 2) (S6.mk 0 2 7 4 2 7) 0 = [] := by rfl
lemma contrib_h2Exp2_0_24 : contrib (h2Exp 2) (S6.mk 0 2 9 4 4 3) 0 = [] := by rfl
lemma contrib_h2Exp2_0_25 : contrib (h2Exp 2) (S6.mk 0 3 0 2 5 12) 0 = [] := by rfl
lemma contrib_h2Exp2_0_26 : contrib (h2Exp 2) (S6.mk 0 3 6 2 5 6) 0 = [] := by rfl
lemma contrib_h2Exp2_0_27 : contrib (h2Exp 2) (S6.mk 0 4 3 6 6 3) 0 = [] := by rfl
lemma contrib_h2Exp2_0_28 : contrib (h2Exp 2) (S6.mk 0 4 5 6 2 5) 0 = [] := by rfl
lemma contrib_h2Exp2_0_29 : contrib (h2Exp 2) (S6.mk 0 4 9 6 0 3) 0 = [] := by rfl
lemma contrib_h2Exp2_0_30 : contrib (h2Exp 2) (S6.mk 0 5 0 4 1 12) 0 = [] := by rfl
lemma contrib_h2Exp2_0_31 : contrib (h2Exp 2) (S6.mk 0 5 4 4 5 4) 0 = [] := by rfl
lemma contrib_h2Exp2_0_32 : contrib (h2Exp 2) (S6.mk 0 5 6 4 1 6) 0 = [] := by rfl
lemma contrib_h2Exp2_0_33 : contrib (h2Exp 2) (S6.mk 0 5 8 4 3 2) 0 = [] := by rfl
lemma contrib_h2Exp2_0_34 : contrib (h2Exp 2) (S6.mk 0 6 1 2 0 13) 0 = [] := by rfl
lemma contrib_h2Exp2_0_35 : contrib (h2Exp 2) (S6.mk 0 7 4 6 1 4) 0 = [] := by rfl
lemma contrib_h2Exp2_0_36 : contrib (h2Exp 2) (S6.mk 0 8 3 4 4 3) 0 = [] := by rfl
lemma contrib_h2Exp2_0_37 : contrib (h2Exp 2) (S6.mk 1 0 0 3 2 16) 0 = [] := by rfl
lemma contrib_h2Exp2_0_38 : contrib (h2Exp 2) (S6.mk 1 0 2 3 4 12) 0 = [] := by rfl
lemma contrib_h2Exp2_0_39 : contrib (h2Exp 2) (S6.mk 1 0 4 3 0 14) 0 = [] := by rfl
lemma contrib_h2Exp2_0_40 : contrib (h2Exp 2) (S6.mk 1 0 4 3 6 8) 0 = [] := by rfl
lemma contrib_h2Exp2_0_41 : contrib (h2Exp 2) (S6.mk 1 0 4 3 12 2) 0 = [] := by rfl
lemma contrib_h2Exp2_0_42 : contrib (h2Exp 2) (S6.mk 1 0 4 9 6 2) 0 = [(S6.mk 2 0 1 2 5 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp2_0_43 : contrib (h2Exp 2) (S6.mk 1 0 8 3 4 6) 0 = [(S6.mk 1 0 2 1 3 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp2_0_44 : contrib (h2Exp 2) (S6.mk 1 0 10 3 0 8) 0 = [] := by rfl
lemma contrib_h2Exp2_0_45 : contrib (h2Exp 2) (S6.mk 1 0 10 3 6 2) 0 = [] := by rfl
lemma contrib_h2Exp2_0_46 : contrib (h2Exp 2) (S6.mk 1 1 1 1 1 17) 0 = [] := by rfl
lemma contrib_h2Exp2_0_47 : contrib (h2Exp 2) (S6.mk 1 1 1 7 7 5) 0 = [] := by rfl
lemma contrib_h2Exp2_0_48 : contrib (h2Exp 2) (S6.mk 1 1 5 7 5 3) 0 = [(S6.mk 2 1 2 0 4 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp2_0_49 : contrib (h2Exp 2) (S6.mk 1 1 7 7 1 5) 0 = [(S6.mk 1 1 1 5 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 1 4 0 0 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp2_0_50 : contrib (h2Exp 2) (S6.mk 1 2 0 5 4 10) 0 = [] := by rfl
lemma contrib_h2Exp2_0_51 : contrib (h2Exp 2) (S6.mk 1 2 0 5 10 4) 0 = [] := by rfl
lemma contrib_h2Exp2_0_52 : contrib (h2Exp 2) (S6.mk 1 2 0 11 4 4) 0 = [] := by rfl
lemma contrib_h2Exp2_0_53 : contrib (h2Exp 2) (S6.mk 1 2 2 5 6 6) 0 = [] := by rfl
lemma contrib_h2Exp2_0_54 : contrib (h2Exp 2) (S6.mk 1 2 4 5 2 8) 0 = [] := by rfl
lemma contrib_h2Exp2_0_55 : contrib (h2Exp 2) (S6.mk 1 2 4 5 8 2) 0 = [] := by rfl
lemma contrib_h2Exp2_0_56 : contrib (h2Exp 2) (S6.mk 1 2 6 5 4 4) 0 = [(S6.mk 1 2 0 3 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp2_0_57 : contrib (h2Exp 2) (S6.mk 1 2 8 5 0 6) 0 = [] := by rfl
lemma contrib_h2Exp2_0_58 : contrib (h2Exp 2) (S6.mk 1 2 10 5 2 2) 0 = [] := by rfl
lemma contrib_h2Exp2_0_59 : contrib (h2Exp 2) (S6.mk 1 3 1 3 3 11) 0 = [] := by rfl
lemma contrib_h2Exp2_0_60 : contrib (h2Exp 2) (S6.mk 1 3 1 3 9 5) 0 = [] := by rfl
lemma contrib_h2Exp2_0_61 : contrib (h2Exp 2) (S6.mk 1 3 3 3 5 7) 0 = [] := by rfl
lemma contrib_h2Exp2_0_62 : contrib (h2Exp 2) (S6.mk 1 3 3 3 11 1) 0 = [] := by rfl
lemma contrib_h2Exp2_0_63 : contrib (h2Exp 2) (S6.mk 1 3 3 9 5 1) 0 = [] := by rfl
lemma contrib_h2Exp2_0_64 : contrib (h2Exp 2) (S6.mk 1 3 9 3 5 1) 0 = [] := by rfl
lemma contrib_h2Exp2_0_65 : contrib (h2Exp 2) (S6.mk 1 4 0 1 0 16) 0 = [] := by rfl
lemma contrib_h2Exp2_0_66 : contrib (h2Exp 2) (S6.mk 1 4 0 7 6 4) 0 = [] := by rfl
lemma contrib_h2Exp2_0_67 : contrib (h2Exp 2) (S6.mk 1 5 1 5 5 5) 0 = [] := by rfl
lemma contrib_h2Exp2_0_68 : contrib (h2Exp 2) (S6.mk 1 5 3 5 1 7) 0 = [] := by rfl
lemma contrib_h2Exp2_0_69 : contrib (h2Exp 2) (S6.mk 1 5 5 5 3 3) 0 = [] := by rfl
lemma contrib_h2Exp2_0_70 : contrib (h2Exp 2) (S6.mk 1 6 0 3 2 10) 0 = [] := by rfl
lemma contrib_h2Exp2_0_71 : contrib (h2Exp 2) (S6.mk 1 6 0 3 8 4) 0 = [] := by rfl
lemma contrib_h2Exp2_0_72 : contrib (h2Exp 2) (S6.mk 1 6 2 3 4 6) 0 = [] := by rfl
lemma contrib_h2Exp2_0_73 : contrib (h2Exp 2) (S6.mk 1 6 4 3 6 2) 0 = [] := by rfl
lemma contrib_h2Exp2_0_74 : contrib (h2Exp 2) (S6.mk 1 8 4 5 2 2) 0 = [] := by rfl
lemma contrib_h2Exp2_0_75 : contrib (h2Exp 2) (S6.mk 1 9 1 3 3 5) 0 = [] := by rfl
lemma contrib_h2Exp2_0_76 : contrib (h2Exp 2) (S6.mk 1 9 3 3 5 1) 0 = [] := by rfl
lemma contrib_h2Exp2_0_77 : contrib (h2Exp 2) (S6.mk 1 12 0 3 2 4) 0 = [] := by rfl
lemma contrib_h2Exp2_0_78 : contrib (h2Exp 2) (S6.mk 2 0 1 4 0 15) 0 = [] := by rfl
lemma contrib_h2Exp2_0_79 : contrib (h2Exp 2) (S6.mk 2 0 5 4 4 7) 0 = [] := by rfl
lemma contrib_h2Exp2_0_80 : contrib (h2Exp 2) (S6.mk 2 0 7 4 0 9) 0 = [] := by rfl
lemma contrib_h2Exp2_0_81 : contrib (h2Exp 2) (S6.mk 2 0 7 4 6 3) 0 = [(S6.mk 2 0 1 2 5 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp2_0_82 : contrib (h2Exp 2) (S6.mk 2 3 6 4 5 2) 0 = [] := by rfl
lemma contrib_h2Exp2_0_83 : contrib (h2Exp 2) (S6.mk 12 0 1 2 0 7) 0 = [] := by rfl
lemma contrib_h2Exp2_0_84 : contrib (h2Exp 2) (S6.mk 12 0 1 8 0 1) 0 = [] := by rfl
lemma contrib_h2Exp2_0_85 : contrib (h2Exp 2) (S6.mk 12 0 7 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp2_0_86 : contrib (h2Exp 2) (S6.mk 12 1 2 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp2_0_87 : contrib (h2Exp 2) (S6.mk 12 1 4 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp2_0_88 : contrib (h2Exp 2) (S6.mk 12 1 6 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp2_0_89 : contrib (h2Exp 2) (S6.mk 12 4 3 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp2_0_90 : contrib (h2Exp 2) (S6.mk 12 6 1 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp2_0_91 : contrib (h2Exp 2) (S6.mk 13 0 2 3 4 0) 0 = [] := by rfl
lemma contrib_h2Exp2_0_92 : contrib (h2Exp 2) (S6.mk 13 0 4 3 0 2) 0 = [] := by rfl
lemma contrib_h2Exp2_0_93 : contrib (h2Exp 2) (S6.mk 13 2 2 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp2_0_94 : contrib (h2Exp 2) (S6.mk 17 0 4 1 0 0) 0 = [] := by rfl
lemma contrib_h2Exp2_0_95 : contrib (h2Exp 2) (S6.mk 18 0 1 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp2_0_96 : contrib (h2Exp 2) (S6.mk 18 1 0 0 3 0) 0 = [] := by rfl

lemma contrib_h2Exp3_0_0 : contrib (h2Exp 3) (S6.mk 0 0 1 2 0 19) 0 = [] := by rfl
lemma contrib_h2Exp3_0_1 : contrib (h2Exp 3) (S6.mk 0 0 1 2 6 13) 0 = [] := by rfl
lemma contrib_h2Exp3_0_2 : contrib (h2Exp 3) (S6.mk 0 0 1 8 0 13) 0 = [] := by rfl
lemma contrib_h2Exp3_0_3 : contrib (h2Exp 3) (S6.mk 0 0 5 2 4 11) 0 = [] := by rfl
lemma contrib_h2Exp3_0_4 : contrib (h2Exp 3) (S6.mk 0 0 5 2 10 5) 0 = [(S6.mk 1 0 2 0 4 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_5 : contrib (h2Exp 3) (S6.mk 0 0 5 8 4 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_6 : contrib (h2Exp 3) (S6.mk 0 0 7 2 0 13) 0 = [] := by rfl
lemma contrib_h2Exp3_0_7 : contrib (h2Exp 3) (S6.mk 0 0 7 2 6 7) 0 = [(S6.mk 1 0 4 0 0 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_8 : contrib (h2Exp 3) (S6.mk 0 0 7 8 0 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_9 : contrib (h2Exp 3) (S6.mk 0 0 11 2 4 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_10 : contrib (h2Exp 3) (S6.mk 0 1 0 0 3 18) 0 = [] := by rfl
lemma contrib_h2Exp3_0_11 : contrib (h2Exp 3) (S6.mk 0 1 0 6 3 12) 0 = [] := by rfl
lemma contrib_h2Exp3_0_12 : contrib (h2Exp 3) (S6.mk 0 1 2 0 5 14) 0 = [] := by rfl
lemma contrib_h2Exp3_0_13 : contrib (h2Exp 3) (S6.mk 0 1 4 0 1 16) 0 = [] := by rfl
lemma contrib_h2Exp3_0_14 : contrib (h2Exp 3) (S6.mk 0 1 4 6 1 10) 0 = [] := by rfl
lemma contrib_h2Exp3_0_15 : contrib (h2Exp 3) (S6.mk 0 1 4 6 7 4) 0 = [(S6.mk 1 1 1 4 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_16 : contrib (h2Exp 3) (S6.mk 0 1 4 12 1 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_17 : contrib (h2Exp 3) (S6.mk 0 1 6 6 3 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_18 : contrib (h2Exp 3) (S6.mk 0 1 8 6 5 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_19 : contrib (h2Exp 3) (S6.mk 0 2 1 4 2 13) 0 = [] := by rfl
lemma contrib_h2Exp3_0_20 : contrib (h2Exp 3) (S6.mk 0 2 3 4 4 9) 0 = [] := by rfl
lemma contrib_h2Exp3_0_21 : contrib (h2Exp 3) (S6.mk 0 2 3 4 10 3) 0 = [(S6.mk 1 2 0 2 4 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_22 : contrib (h2Exp 3) (S6.mk 0 2 5 4 6 5) 0 = [(S6.mk 1 2 2 2 0 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_23 : contrib (h2Exp 3) (S6.mk 0 2 7 4 2 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_24 : contrib (h2Exp 3) (S6.mk 0 2 9 4 4 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_25 : contrib (h2Exp 3) (S6.mk 0 3 0 2 5 12) 0 = [] := by rfl
lemma contrib_h2Exp3_0_26 : contrib (h2Exp 3) (S6.mk 0 3 6 2 5 6) 0 = [(S6.mk 1 0 2 0 4 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_27 : contrib (h2Exp 3) (S6.mk 0 4 3 6 6 3) 0 = [(S6.mk 1 4 0 4 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_28 : contrib (h2Exp 3) (S6.mk 0 4 5 6 2 5) 0 = [(S6.mk 1 1 1 4 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_29 : contrib (h2Exp 3) (S6.mk 0 4 9 6 0 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_30 : contrib (h2Exp 3) (S6.mk 0 5 0 4 1 12) 0 = [] := by rfl
lemma contrib_h2Exp3_0_31 : contrib (h2Exp 3) (S6.mk 0 5 4 4 5 4) 0 = [(S6.mk 1 2 0 2 4 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_32 : contrib (h2Exp 3) (S6.mk 0 5 6 4 1 6) 0 = [(S6.mk 1 2 2 2 0 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_33 : contrib (h2Exp 3) (S6.mk 0 5 8 4 3 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_34 : contrib (h2Exp 3) (S6.mk 0 6 1 2 0 13) 0 = [] := by rfl
lemma contrib_h2Exp3_0_35 : contrib (h2Exp 3) (S6.mk 0 7 4 6 1 4) 0 = [(S6.mk 1 4 0 4 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_36 : contrib (h2Exp 3) (S6.mk 0 8 3 4 4 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_37 : contrib (h2Exp 3) (S6.mk 1 0 0 3 2 16) 0 = [] := by rfl
lemma contrib_h2Exp3_0_38 : contrib (h2Exp 3) (S6.mk 1 0 2 3 4 12) 0 = [] := by rfl
lemma contrib_h2Exp3_0_39 : contrib (h2Exp 3) (S6.mk 1 0 4 3 0 14) 0 = [] := by rfl
lemma contrib_h2Exp3_0_40 : contrib (h2Exp 3) (S6.mk 1 0 4 3 6 8) 0 = [(S6.mk 2 0 1 1 0 6, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_41 : contrib (h2Exp 3) (S6.mk 1 0 4 3 12 2) 0 = [(S6.mk 2 0 1 1 6 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_42 : contrib (h2Exp 3) (S6.mk 1 0 4 9 6 2) 0 = [(S6.mk 2 0 1 7 0 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_43 : contrib (h2Exp 3) (S6.mk 1 0 8 3 4 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_44 : contrib (h2Exp 3) (S6.mk 1 0 10 3 0 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_45 : contrib (h2Exp 3) (S6.mk 1 0 10 3 6 2) 0 = [(S6.mk 2 0 7 1 0 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_46 : contrib (h2Exp 3) (S6.mk 1 1 1 1 1 17) 0 = [] := by rfl
lemma contrib_h2Exp3_0_47 : contrib (h2Exp 3) (S6.mk 1 1 1 7 7 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_48 : contrib (h2Exp 3) (S6.mk 1 1 5 7 5 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_49 : contrib (h2Exp 3) (S6.mk 1 1 7 7 1 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_50 : contrib (h2Exp 3) (S6.mk 1 2 0 5 4 10) 0 = [] := by rfl
lemma contrib_h2Exp3_0_51 : contrib (h2Exp 3) (S6.mk 1 2 0 5 10 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_52 : contrib (h2Exp 3) (S6.mk 1 2 0 11 4 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_53 : contrib (h2Exp 3) (S6.mk 1 2 2 5 6 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_54 : contrib (h2Exp 3) (S6.mk 1 2 4 5 2 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_55 : contrib (h2Exp 3) (S6.mk 1 2 4 5 8 2) 0 = [(S6.mk 2 2 1 3 2 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_56 : contrib (h2Exp 3) (S6.mk 1 2 6 5 4 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_57 : contrib (h2Exp 3) (S6.mk 1 2 8 5 0 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_58 : contrib (h2Exp 3) (S6.mk 1 2 10 5 2 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_59 : contrib (h2Exp 3) (S6.mk 1 3 1 3 3 11) 0 = [] := by rfl
lemma contrib_h2Exp3_0_60 : contrib (h2Exp 3) (S6.mk 1 3 1 3 9 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_61 : contrib (h2Exp 3) (S6.mk 1 3 3 3 5 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_62 : contrib (h2Exp 3) (S6.mk 1 3 3 3 11 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_63 : contrib (h2Exp 3) (S6.mk 1 3 3 9 5 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_64 : contrib (h2Exp 3) (S6.mk 1 3 9 3 5 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_65 : contrib (h2Exp 3) (S6.mk 1 4 0 1 0 16) 0 = [] := by rfl
lemma contrib_h2Exp3_0_66 : contrib (h2Exp 3) (S6.mk 1 4 0 7 6 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_67 : contrib (h2Exp 3) (S6.mk 1 5 1 5 5 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_68 : contrib (h2Exp 3) (S6.mk 1 5 3 5 1 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_69 : contrib (h2Exp 3) (S6.mk 1 5 5 5 3 3) 0 = [(S6.mk 2 2 1 3 2 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_70 : contrib (h2Exp 3) (S6.mk 1 6 0 3 2 10) 0 = [] := by rfl
lemma contrib_h2Exp3_0_71 : contrib (h2Exp 3) (S6.mk 1 6 0 3 8 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_72 : contrib (h2Exp 3) (S6.mk 1 6 2 3 4 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_73 : contrib (h2Exp 3) (S6.mk 1 6 4 3 6 2) 0 = [(S6.mk 2 6 1 1 0 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_74 : contrib (h2Exp 3) (S6.mk 1 8 4 5 2 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_75 : contrib (h2Exp 3) (S6.mk 1 9 1 3 3 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_76 : contrib (h2Exp 3) (S6.mk 1 9 3 3 5 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_77 : contrib (h2Exp 3) (S6.mk 1 12 0 3 2 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_78 : contrib (h2Exp 3) (S6.mk 2 0 1 4 0 15) 0 = [] := by rfl
lemma contrib_h2Exp3_0_79 : contrib (h2Exp 3) (S6.mk 2 0 5 4 4 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_80 : contrib (h2Exp 3) (S6.mk 2 0 7 4 0 9) 0 = [] := by rfl
lemma contrib_h2Exp3_0_81 : contrib (h2Exp 3) (S6.mk 2 0 7 4 6 3) 0 = [(S6.mk 3 0 4 2 0 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_82 : contrib (h2Exp 3) (S6.mk 2 3 6 4 5 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_83 : contrib (h2Exp 3) (S6.mk 12 0 1 2 0 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_84 : contrib (h2Exp 3) (S6.mk 12 0 1 8 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_85 : contrib (h2Exp 3) (S6.mk 12 0 7 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_86 : contrib (h2Exp 3) (S6.mk 12 1 2 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_87 : contrib (h2Exp 3) (S6.mk 12 1 4 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_88 : contrib (h2Exp 3) (S6.mk 12 1 6 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_89 : contrib (h2Exp 3) (S6.mk 12 4 3 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_90 : contrib (h2Exp 3) (S6.mk 12 6 1 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_91 : contrib (h2Exp 3) (S6.mk 13 0 2 3 4 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_92 : contrib (h2Exp 3) (S6.mk 13 0 4 3 0 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_93 : contrib (h2Exp 3) (S6.mk 13 2 2 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_94 : contrib (h2Exp 3) (S6.mk 17 0 4 1 0 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_95 : contrib (h2Exp 3) (S6.mk 18 0 1 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_96 : contrib (h2Exp 3) (S6.mk 18 1 0 0 3 0) 0 = [] := by rfl

lemma contrib_h2Exp4_0_0 : contrib (h2Exp 4) (S6.mk 0 0 1 2 0 19) 0 = [] := by rfl
lemma contrib_h2Exp4_0_1 : contrib (h2Exp 4) (S6.mk 0 0 1 2 6 13) 0 = [] := by rfl
lemma contrib_h2Exp4_0_2 : contrib (h2Exp 4) (S6.mk 0 0 1 8 0 13) 0 = [] := by rfl
lemma contrib_h2Exp4_0_3 : contrib (h2Exp 4) (S6.mk 0 0 5 2 4 11) 0 = [(S6.mk 1 0 2 0 3 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_4 : contrib (h2Exp 4) (S6.mk 0 0 5 2 10 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_5 : contrib (h2Exp 4) (S6.mk 0 0 5 8 4 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_6 : contrib (h2Exp 4) (S6.mk 0 0 7 2 0 13) 0 = [] := by rfl
lemma contrib_h2Exp4_0_7 : contrib (h2Exp 4) (S6.mk 0 0 7 2 6 7) 0 = [(S6.mk 1 0 4 0 5 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_8 : contrib (h2Exp 4) (S6.mk 0 0 7 8 0 7) 0 = [] := by rfl
lemma contrib_h2Exp4_0_9 : contrib (h2Exp 4) (S6.mk 0 0 11 2 4 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_10 : contrib (h2Exp 4) (S6.mk 0 1 0 0 3 18) 0 = [] := by rfl
lemma contrib_h2Exp4_0_11 : contrib (h2Exp 4) (S6.mk 0 1 0 6 3 12) 0 = [] := by rfl
lemma contrib_h2Exp4_0_12 : contrib (h2Exp 4) (S6.mk 0 1 2 0 5 14) 0 = [] := by rfl
lemma contrib_h2Exp4_0_13 : contrib (h2Exp 4) (S6.mk 0 1 4 0 1 16) 0 = [] := by rfl
lemma contrib_h2Exp4_0_14 : contrib (h2Exp 4) (S6.mk 0 1 4 6 1 10) 0 = [(S6.mk 1 1 1 4 0 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_15 : contrib (h2Exp 4) (S6.mk 0 1 4 6 7 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_16 : contrib (h2Exp 4) (S6.mk 0 1 4 12 1 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_17 : contrib (h2Exp 4) (S6.mk 0 1 6 6 3 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_18 : contrib (h2Exp 4) (S6.mk 0 1 8 6 5 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_19 : contrib (h2Exp 4) (S6.mk 0 2 1 4 2 13) 0 = [] := by rfl
lemma contrib_h2Exp4_0_20 : contrib (h2Exp 4) (S6.mk 0 2 3 4 4 9) 0 = [(S6.mk 1 2 0 2 3 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_21 : contrib (h2Exp 4) (S6.mk 0 2 3 4 10 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_22 : contrib (h2Exp 4) (S6.mk 0 2 5 4 6 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_23 : contrib (h2Exp 4) (S6.mk 0 2 7 4 2 7) 0 = [(S6.mk 1 2 4 2 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_24 : contrib (h2Exp 4) (S6.mk 0 2 9 4 4 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_25 : contrib (h2Exp 4) (S6.mk 0 3 0 2 5 12) 0 = [] := by rfl
lemma contrib_h2Exp4_0_26 : contrib (h2Exp 4) (S6.mk 0 3 6 2 5 6) 0 = [(S6.mk 1 0 2 0 3 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_27 : contrib (h2Exp 4) (S6.mk 0 4 3 6 6 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_28 : contrib (h2Exp 4) (S6.mk 0 4 5 6 2 5) 0 = [(S6.mk 1 1 1 4 0 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_29 : contrib (h2Exp 4) (S6.mk 0 4 9 6 0 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_30 : contrib (h2Exp 4) (S6.mk 0 5 0 4 1 12) 0 = [] := by rfl
lemma contrib_h2Exp4_0_31 : contrib (h2Exp 4) (S6.mk 0 5 4 4 5 4) 0 = [(S6.mk 1 2 0 2 3 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_32 : contrib (h2Exp 4) (S6.mk 0 5 6 4 1 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_33 : contrib (h2Exp 4) (S6.mk 0 5 8 4 3 2) 0 = [(S6.mk 1 2 4 2 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_34 : contrib (h2Exp 4) (S6.mk 0 6 1 2 0 13) 0 = [] := by rfl
lemma contrib_h2Exp4_0_35 : contrib (h2Exp 4) (S6.mk 0 7 4 6 1 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_36 : contrib (h2Exp 4) (S6.mk 0 8 3 4 4 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_37 : contrib (h2Exp 4) (S6.mk 1 0 0 3 2 16) 0 = [] := by rfl
lemma contrib_h2Exp4_0_38 : contrib (h2Exp 4) (S6.mk 1 0 2 3 4 12) 0 = [] := by rfl
lemma contrib_h2Exp4_0_39 : contrib (h2Exp 4) (S6.mk 1 0 4 3 0 14) 0 = [] := by rfl
lemma contrib_h2Exp4_0_40 : contrib (h2Exp 4) (S6.mk 1 0 4 3 6 8) 0 = [(S6.mk 2 0 1 1 5 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_41 : contrib (h2Exp 4) (S6.mk 1 0 4 3 12 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_42 : contrib (h2Exp 4) (S6.mk 1 0 4 9 6 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_43 : contrib (h2Exp 4) (S6.mk 1 0 8 3 4 6) 0 = [(S6.mk 1 0 2 0 3 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_44 : contrib (h2Exp 4) (S6.mk 1 0 10 3 0 8) 0 = [] := by rfl
lemma contrib_h2Exp4_0_45 : contrib (h2Exp 4) (S6.mk 1 0 10 3 6 2) 0 = [(S6.mk 1 0 4 0 5 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_46 : contrib (h2Exp 4) (S6.mk 1 1 1 1 1 17) 0 = [] := by rfl
lemma contrib_h2Exp4_0_47 : contrib (h2Exp 4) (S6.mk 1 1 1 7 7 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_48 : contrib (h2Exp 4) (S6.mk 1 1 5 7 5 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_49 : contrib (h2Exp 4) (S6.mk 1 1 7 7 1 5) 0 = [(S6.mk 1 1 1 4 0 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_50 : contrib (h2Exp 4) (S6.mk 1 2 0 5 4 10) 0 = [] := by rfl
lemma contrib_h2Exp4_0_51 : contrib (h2Exp 4) (S6.mk 1 2 0 5 10 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_52 : contrib (h2Exp 4) (S6.mk 1 2 0 11 4 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_53 : contrib (h2Exp 4) (S6.mk 1 2 2 5 6 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_54 : contrib (h2Exp 4) (S6.mk 1 2 4 5 2 8) 0 = [(S6.mk 2 2 1 3 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_55 : contrib (h2Exp 4) (S6.mk 1 2 4 5 8 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_56 : contrib (h2Exp 4) (S6.mk 1 2 6 5 4 4) 0 = [(S6.mk 1 2 0 2 3 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_57 : contrib (h2Exp 4) (S6.mk 1 2 8 5 0 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_58 : contrib (h2Exp 4) (S6.mk 1 2 10 5 2 2) 0 = [(S6.mk 1 2 4 2 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_59 : contrib (h2Exp 4) (S6.mk 1 3 1 3 3 11) 0 = [] := by rfl
lemma contrib_h2Exp4_0_60 : contrib (h2Exp 4) (S6.mk 1 3 1 3 9 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_61 : contrib (h2Exp 4) (S6.mk 1 3 3 3 5 7) 0 = [(S6.mk 2 3 0 1 4 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_62 : contrib (h2Exp 4) (S6.mk 1 3 3 3 11 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_63 : contrib (h2Exp 4) (S6.mk 1 3 3 9 5 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_64 : contrib (h2Exp 4) (S6.mk 1 3 9 3 5 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_65 : contrib (h2Exp 4) (S6.mk 1 4 0 1 0 16) 0 = [] := by rfl
lemma contrib_h2Exp4_0_66 : contrib (h2Exp 4) (S6.mk 1 4 0 7 6 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_67 : contrib (h2Exp 4) (S6.mk 1 5 1 5 5 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_68 : contrib (h2Exp 4) (S6.mk 1 5 3 5 1 7) 0 = [(S6.mk 2 5 0 3 0 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_69 : contrib (h2Exp 4) (S6.mk 1 5 5 5 3 3) 0 = [(S6.mk 2 2 1 3 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_70 : contrib (h2Exp 4) (S6.mk 1 6 0 3 2 10) 0 = [] := by rfl
lemma contrib_h2Exp4_0_71 : contrib (h2Exp 4) (S6.mk 1 6 0 3 8 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_72 : contrib (h2Exp 4) (S6.mk 1 6 2 3 4 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_73 : contrib (h2Exp 4) (S6.mk 1 6 4 3 6 2) 0 = [(S6.mk 2 3 0 1 4 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_74 : contrib (h2Exp 4) (S6.mk 1 8 4 5 2 2) 0 = [(S6.mk 2 5 0 3 0 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_75 : contrib (h2Exp 4) (S6.mk 1 9 1 3 3 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_76 : contrib (h2Exp 4) (S6.mk 1 9 3 3 5 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_77 : contrib (h2Exp 4) (S6.mk 1 12 0 3 2 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_78 : contrib (h2Exp 4) (S6.mk 2 0 1 4 0 15) 0 = [] := by rfl
lemma contrib_h2Exp4_0_79 : contrib (h2Exp 4) (S6.mk 2 0 5 4 4 7) 0 = [(S6.mk 3 0 2 2 3 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_80 : contrib (h2Exp 4) (S6.mk 2 0 7 4 0 9) 0 = [] := by rfl
lemma contrib_h2Exp4_0_81 : contrib (h2Exp 4) (S6.mk 2 0 7 4 6 3) 0 = [(S6.mk 2 0 1 1 5 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_82 : contrib (h2Exp 4) (S6.mk 2 3 6 4 5 2) 0 = [(S6.mk 2 3 0 1 4 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 0 2 2 3 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_83 : contrib (h2Exp 4) (S6.mk 12 0 1 2 0 7) 0 = [] := by rfl
lemma contrib_h2Exp4_0_84 : contrib (h2Exp 4) (S6.mk 12 0 1 8 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_85 : contrib (h2Exp 4) (S6.mk 12 0 7 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_86 : contrib (h2Exp 4) (S6.mk 12 1 2 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_87 : contrib (h2Exp 4) (S6.mk 12 1 4 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_88 : contrib (h2Exp 4) (S6.mk 12 1 6 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_89 : contrib (h2Exp 4) (S6.mk 12 4 3 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_90 : contrib (h2Exp 4) (S6.mk 12 6 1 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_91 : contrib (h2Exp 4) (S6.mk 13 0 2 3 4 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_92 : contrib (h2Exp 4) (S6.mk 13 0 4 3 0 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_93 : contrib (h2Exp 4) (S6.mk 13 2 2 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_94 : contrib (h2Exp 4) (S6.mk 17 0 4 1 0 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_95 : contrib (h2Exp 4) (S6.mk 18 0 1 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_96 : contrib (h2Exp 4) (S6.mk 18 1 0 0 3 0) 0 = [] := by rfl

lemma contrib0_cExp0_0 : contrib0 (cExp 0) (S6.mk 0 0 1 2 0 19) = [] := by rfl
lemma contrib0_cExp0_1 : contrib0 (cExp 0) (S6.mk 0 0 1 2 6 13) = [] := by rfl
lemma contrib0_cExp0_2 : contrib0 (cExp 0) (S6.mk 0 0 1 8 0 13) = [] := by rfl
lemma contrib0_cExp0_3 : contrib0 (cExp 0) (S6.mk 0 0 5 2 4 11) = [] := by rfl
lemma contrib0_cExp0_4 : contrib0 (cExp 0) (S6.mk 0 0 5 2 10 5) = [] := by rfl
lemma contrib0_cExp0_5 : contrib0 (cExp 0) (S6.mk 0 0 5 8 4 5) = [] := by rfl
lemma contrib0_cExp0_6 : contrib0 (cExp 0) (S6.mk 0 0 7 2 0 13) = [] := by rfl
lemma contrib0_cExp0_7 : contrib0 (cExp 0) (S6.mk 0 0 7 2 6 7) = [] := by rfl
lemma contrib0_cExp0_8 : contrib0 (cExp 0) (S6.mk 0 0 7 8 0 7) = [] := by rfl
lemma contrib0_cExp0_9 : contrib0 (cExp 0) (S6.mk 0 0 11 2 4 5) = [] := by rfl
lemma contrib0_cExp0_10 : contrib0 (cExp 0) (S6.mk 0 1 0 0 3 18) = [] := by rfl
lemma contrib0_cExp0_11 : contrib0 (cExp 0) (S6.mk 0 1 0 6 3 12) = [] := by rfl
lemma contrib0_cExp0_12 : contrib0 (cExp 0) (S6.mk 0 1 2 0 5 14) = [] := by rfl
lemma contrib0_cExp0_13 : contrib0 (cExp 0) (S6.mk 0 1 4 0 1 16) = [] := by rfl
lemma contrib0_cExp0_14 : contrib0 (cExp 0) (S6.mk 0 1 4 6 1 10) = [] := by rfl
lemma contrib0_cExp0_15 : contrib0 (cExp 0) (S6.mk 0 1 4 6 7 4) = [] := by rfl
lemma contrib0_cExp0_16 : contrib0 (cExp 0) (S6.mk 0 1 4 12 1 4) = [] := by rfl
lemma contrib0_cExp0_17 : contrib0 (cExp 0) (S6.mk 0 1 6 6 3 6) = [] := by rfl
lemma contrib0_cExp0_18 : contrib0 (cExp 0) (S6.mk 0 1 8 6 5 2) = [] := by rfl
lemma contrib0_cExp0_19 : contrib0 (cExp 0) (S6.mk 0 2 1 4 2 13) = [] := by rfl
lemma contrib0_cExp0_20 : contrib0 (cExp 0) (S6.mk 0 2 3 4 4 9) = [] := by rfl
lemma contrib0_cExp0_21 : contrib0 (cExp 0) (S6.mk 0 2 3 4 10 3) = [] := by rfl
lemma contrib0_cExp0_22 : contrib0 (cExp 0) (S6.mk 0 2 5 4 6 5) = [] := by rfl
lemma contrib0_cExp0_23 : contrib0 (cExp 0) (S6.mk 0 2 7 4 2 7) = [] := by rfl
lemma contrib0_cExp0_24 : contrib0 (cExp 0) (S6.mk 0 2 9 4 4 3) = [] := by rfl
lemma contrib0_cExp0_25 : contrib0 (cExp 0) (S6.mk 0 3 0 2 5 12) = [] := by rfl
lemma contrib0_cExp0_26 : contrib0 (cExp 0) (S6.mk 0 3 6 2 5 6) = [] := by rfl
lemma contrib0_cExp0_27 : contrib0 (cExp 0) (S6.mk 0 4 3 6 6 3) = [] := by rfl
lemma contrib0_cExp0_28 : contrib0 (cExp 0) (S6.mk 0 4 5 6 2 5) = [] := by rfl
lemma contrib0_cExp0_29 : contrib0 (cExp 0) (S6.mk 0 4 9 6 0 3) = [] := by rfl
lemma contrib0_cExp0_30 : contrib0 (cExp 0) (S6.mk 0 5 0 4 1 12) = [] := by rfl
lemma contrib0_cExp0_31 : contrib0 (cExp 0) (S6.mk 0 5 4 4 5 4) = [] := by rfl
lemma contrib0_cExp0_32 : contrib0 (cExp 0) (S6.mk 0 5 6 4 1 6) = [] := by rfl
lemma contrib0_cExp0_33 : contrib0 (cExp 0) (S6.mk 0 5 8 4 3 2) = [] := by rfl
lemma contrib0_cExp0_34 : contrib0 (cExp 0) (S6.mk 0 6 1 2 0 13) = [] := by rfl
lemma contrib0_cExp0_35 : contrib0 (cExp 0) (S6.mk 0 7 4 6 1 4) = [] := by rfl
lemma contrib0_cExp0_36 : contrib0 (cExp 0) (S6.mk 0 8 3 4 4 3) = [] := by rfl
lemma contrib0_cExp0_37 : contrib0 (cExp 0) (S6.mk 1 0 0 3 2 16) = [] := by rfl
lemma contrib0_cExp0_38 : contrib0 (cExp 0) (S6.mk 1 0 2 3 4 12) = [] := by rfl
lemma contrib0_cExp0_39 : contrib0 (cExp 0) (S6.mk 1 0 4 3 0 14) = [] := by rfl
lemma contrib0_cExp0_40 : contrib0 (cExp 0) (S6.mk 1 0 4 3 6 8) = [] := by rfl
lemma contrib0_cExp0_41 : contrib0 (cExp 0) (S6.mk 1 0 4 3 12 2) = [] := by rfl
lemma contrib0_cExp0_42 : contrib0 (cExp 0) (S6.mk 1 0 4 9 6 2) = [] := by rfl
lemma contrib0_cExp0_43 : contrib0 (cExp 0) (S6.mk 1 0 8 3 4 6) = [] := by rfl
lemma contrib0_cExp0_44 : contrib0 (cExp 0) (S6.mk 1 0 10 3 0 8) = [] := by rfl
lemma contrib0_cExp0_45 : contrib0 (cExp 0) (S6.mk 1 0 10 3 6 2) = [] := by rfl
lemma contrib0_cExp0_46 : contrib0 (cExp 0) (S6.mk 1 1 1 1 1 17) = [] := by rfl
lemma contrib0_cExp0_47 : contrib0 (cExp 0) (S6.mk 1 1 1 7 7 5) = [] := by rfl
lemma contrib0_cExp0_48 : contrib0 (cExp 0) (S6.mk 1 1 5 7 5 3) = [] := by rfl
lemma contrib0_cExp0_49 : contrib0 (cExp 0) (S6.mk 1 1 7 7 1 5) = [] := by rfl
lemma contrib0_cExp0_50 : contrib0 (cExp 0) (S6.mk 1 2 0 5 4 10) = [] := by rfl
lemma contrib0_cExp0_51 : contrib0 (cExp 0) (S6.mk 1 2 0 5 10 4) = [] := by rfl
lemma contrib0_cExp0_52 : contrib0 (cExp 0) (S6.mk 1 2 0 11 4 4) = [] := by rfl
lemma contrib0_cExp0_53 : contrib0 (cExp 0) (S6.mk 1 2 2 5 6 6) = [] := by rfl
lemma contrib0_cExp0_54 : contrib0 (cExp 0) (S6.mk 1 2 4 5 2 8) = [] := by rfl
lemma contrib0_cExp0_55 : contrib0 (cExp 0) (S6.mk 1 2 4 5 8 2) = [] := by rfl
lemma contrib0_cExp0_56 : contrib0 (cExp 0) (S6.mk 1 2 6 5 4 4) = [] := by rfl
lemma contrib0_cExp0_57 : contrib0 (cExp 0) (S6.mk 1 2 8 5 0 6) = [] := by rfl
lemma contrib0_cExp0_58 : contrib0 (cExp 0) (S6.mk 1 2 10 5 2 2) = [] := by rfl
lemma contrib0_cExp0_59 : contrib0 (cExp 0) (S6.mk 1 3 1 3 3 11) = [(S6.mk 0 0 0 1 0 9, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_60 : contrib0 (cExp 0) (S6.mk 1 3 1 3 9 5) = [(S6.mk 0 0 0 1 6 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_61 : contrib0 (cExp 0) (S6.mk 1 3 3 3 5 7) = [(S6.mk 0 0 2 1 2 5, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_62 : contrib0 (cExp 0) (S6.mk 1 3 3 3 11 1) = [] := by rfl
lemma contrib0_cExp0_63 : contrib0 (cExp 0) (S6.mk 1 3 3 9 5 1) = [] := by rfl
lemma contrib0_cExp0_64 : contrib0 (cExp 0) (S6.mk 1 3 9 3 5 1) = [] := by rfl
lemma contrib0_cExp0_65 : contrib0 (cExp 0) (S6.mk 1 4 0 1 0 16) = [] := by rfl
lemma contrib0_cExp0_66 : contrib0 (cExp 0) (S6.mk 1 4 0 7 6 4) = [] := by rfl
lemma contrib0_cExp0_67 : contrib0 (cExp 0) (S6.mk 1 5 1 5 5 5) = [(S6.mk 0 2 0 3 2 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_68 : contrib0 (cExp 0) (S6.mk 1 5 3 5 1 7) = [] := by rfl
lemma contrib0_cExp0_69 : contrib0 (cExp 0) (S6.mk 1 5 5 5 3 3) = [(S6.mk 0 2 4 3 0 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_70 : contrib0 (cExp 0) (S6.mk 1 6 0 3 2 10) = [(S6.mk 0 0 0 1 0 9, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_71 : contrib0 (cExp 0) (S6.mk 1 6 0 3 8 4) = [(S6.mk 0 0 0 1 6 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_72 : contrib0 (cExp 0) (S6.mk 1 6 2 3 4 6) = [(S6.mk 0 0 2 1 2 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 1 1 1 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_73 : contrib0 (cExp 0) (S6.mk 1 6 4 3 6 2) = [(S6.mk 0 0 4 1 4 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 3 1 3 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_74 : contrib0 (cExp 0) (S6.mk 1 8 4 5 2 2) = [(S6.mk 0 2 4 3 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_75 : contrib0 (cExp 0) (S6.mk 1 9 1 3 3 5) = [(S6.mk 0 3 1 1 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 6 0 1 0 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_76 : contrib0 (cExp 0) (S6.mk 1 9 3 3 5 1) = [(S6.mk 0 3 3 1 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_77 : contrib0 (cExp 0) (S6.mk 1 12 0 3 2 4) = [(S6.mk 0 6 0 1 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_78 : contrib0 (cExp 0) (S6.mk 2 0 1 4 0 15) = [] := by rfl
lemma contrib0_cExp0_79 : contrib0 (cExp 0) (S6.mk 2 0 5 4 4 7) = [(S6.mk 0 0 2 1 2 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_80 : contrib0 (cExp 0) (S6.mk 2 0 7 4 0 9) = [] := by rfl
lemma contrib0_cExp0_81 : contrib0 (cExp 0) (S6.mk 2 0 7 4 6 3) = [(S6.mk 0 0 4 1 4 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_82 : contrib0 (cExp 0) (S6.mk 2 3 6 4 5 2) = [(S6.mk 1 0 5 2 2 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 3 1 3 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_83 : contrib0 (cExp 0) (S6.mk 12 0 1 2 0 7) = [] := by rfl
lemma contrib0_cExp0_84 : contrib0 (cExp 0) (S6.mk 12 0 1 8 0 1) = [] := by rfl
lemma contrib0_cExp0_85 : contrib0 (cExp 0) (S6.mk 12 0 7 2 0 1) = [] := by rfl
lemma contrib0_cExp0_86 : contrib0 (cExp 0) (S6.mk 12 1 2 0 5 2) = [] := by rfl
lemma contrib0_cExp0_87 : contrib0 (cExp 0) (S6.mk 12 1 4 0 1 4) = [] := by rfl
lemma contrib0_cExp0_88 : contrib0 (cExp 0) (S6.mk 12 1 6 0 3 0) = [] := by rfl
lemma contrib0_cExp0_89 : contrib0 (cExp 0) (S6.mk 12 4 3 0 0 3) = [] := by rfl
lemma contrib0_cExp0_90 : contrib0 (cExp 0) (S6.mk 12 6 1 2 0 1) = [] := by rfl
lemma contrib0_cExp0_91 : contrib0 (cExp 0) (S6.mk 13 0 2 3 4 0) = [] := by rfl
lemma contrib0_cExp0_92 : contrib0 (cExp 0) (S6.mk 13 0 4 3 0 2) = [] := by rfl
lemma contrib0_cExp0_93 : contrib0 (cExp 0) (S6.mk 13 2 2 5 0 0) = [] := by rfl
lemma contrib0_cExp0_94 : contrib0 (cExp 0) (S6.mk 17 0 4 1 0 0) = [] := by rfl
lemma contrib0_cExp0_95 : contrib0 (cExp 0) (S6.mk 18 0 1 2 0 1) = [] := by rfl
lemma contrib0_cExp0_96 : contrib0 (cExp 0) (S6.mk 18 1 0 0 3 0) = [] := by rfl

lemma contrib0_cExp1_0 : contrib0 (cExp 1) (S6.mk 0 0 1 2 0 19) = [] := by rfl
lemma contrib0_cExp1_1 : contrib0 (cExp 1) (S6.mk 0 0 1 2 6 13) = [] := by rfl
lemma contrib0_cExp1_2 : contrib0 (cExp 1) (S6.mk 0 0 1 8 0 13) = [] := by rfl
lemma contrib0_cExp1_3 : contrib0 (cExp 1) (S6.mk 0 0 5 2 4 11) = [] := by rfl
lemma contrib0_cExp1_4 : contrib0 (cExp 1) (S6.mk 0 0 5 2 10 5) = [] := by rfl
lemma contrib0_cExp1_5 : contrib0 (cExp 1) (S6.mk 0 0 5 8 4 5) = [(S6.mk 0 0 0 5 3 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (3 : ℕ)))))] := by rfl
lemma contrib0_cExp1_6 : contrib0 (cExp 1) (S6.mk 0 0 7 2 0 13) = [] := by rfl
lemma contrib0_cExp1_7 : contrib0 (cExp 1) (S6.mk 0 0 7 2 6 7) = [] := by rfl
lemma contrib0_cExp1_8 : contrib0 (cExp 1) (S6.mk 0 0 7 8 0 7) = [] := by rfl
lemma contrib0_cExp1_9 : contrib0 (cExp 1) (S6.mk 0 0 11 2 4 5) = [] := by rfl
lemma contrib0_cExp1_10 : contrib0 (cExp 1) (S6.mk 0 1 0 0 3 18) = [] := by rfl
lemma contrib0_cExp1_11 : contrib0 (cExp 1) (S6.mk 0 1 0 6 3 12) = [] := by rfl
lemma contrib0_cExp1_12 : contrib0 (cExp 1) (S6.mk 0 1 2 0 5 14) = [] := by rfl
lemma contrib0_cExp1_13 : contrib0 (cExp 1) (S6.mk 0 1 4 0 1 16) = [] := by rfl
lemma contrib0_cExp1_14 : contrib0 (cExp 1) (S6.mk 0 1 4 6 1 10) = [] := by rfl
lemma contrib0_cExp1_15 : contrib0 (cExp 1) (S6.mk 0 1 4 6 7 4) = [] := by rfl
lemma contrib0_cExp1_16 : contrib0 (cExp 1) (S6.mk 0 1 4 12 1 4) = [] := by rfl
lemma contrib0_cExp1_17 : contrib0 (cExp 1) (S6.mk 0 1 6 6 3 6) = [(S6.mk 0 1 1 3 2 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (3 : ℕ)))))] := by rfl
lemma contrib0_cExp1_18 : contrib0 (cExp 1) (S6.mk 0 1 8 6 5 2) = [] := by rfl
lemma contrib0_cExp1_19 : contrib0 (cExp 1) (S6.mk 0 2 1 4 2 13) = [] := by rfl
lemma contrib0_cExp1_20 : contrib0 (cExp 1) (S6.mk 0 2 3 4 4 9) = [] := by rfl
lemma contrib0_cExp1_21 : contrib0 (cExp 1) (S6.mk 0 2 3 4 10 3) = [] := by rfl
lemma contrib0_cExp1_22 : contrib0 (cExp 1) (S6.mk 0 2 5 4 6 5) = [(S6.mk 0 2 0 1 5 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (3 : ℕ)))))] := by rfl
lemma contrib0_cExp1_23 : contrib0 (cExp 1) (S6.mk 0 2 7 4 2 7) = [(S6.mk 0 2 2 1 1 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (3 : ℕ)))))] := by rfl
lemma contrib0_cExp1_24 : contrib0 (cExp 1) (S6.mk 0 2 9 4 4 3) = [(S6.mk 0 2 4 1 3 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (3 : ℕ)))))] := by rfl
lemma contrib0_cExp1_25 : contrib0 (cExp 1) (S6.mk 0 3 0 2 5 12) = [] := by rfl
lemma contrib0_cExp1_26 : contrib0 (cExp 1) (S6.mk 0 3 6 2 5 6) = [] := by rfl
lemma contrib0_cExp1_27 : contrib0 (cExp 1) (S6.mk 0 4 3 6 6 3) = [] := by rfl
lemma contrib0_cExp1_28 : contrib0 (cExp 1) (S6.mk 0 4 5 6 2 5) = [(S6.mk 0 4 0 3 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (3 : ℕ)))))] := by rfl
lemma contrib0_cExp1_29 : contrib0 (cExp 1) (S6.mk 0 4 9 6 0 3) = [] := by rfl
lemma contrib0_cExp1_30 : contrib0 (cExp 1) (S6.mk 0 5 0 4 1 12) = [] := by rfl
lemma contrib0_cExp1_31 : contrib0 (cExp 1) (S6.mk 0 5 4 4 5 4) = [] := by rfl
lemma contrib0_cExp1_32 : contrib0 (cExp 1) (S6.mk 0 5 6 4 1 6) = [(S6.mk 0 5 1 1 0 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (3 : ℕ)))))] := by rfl
lemma contrib0_cExp1_33 : contrib0 (cExp 1) (S6.mk 0 5 8 4 3 2) = [] := by rfl
lemma contrib0_cExp1_34 : contrib0 (cExp 1) (S6.mk 0 6 1 2 0 13) = [] := by rfl
lemma contrib0_cExp1_35 : contrib0 (cExp 1) (S6.mk 0 7 4 6 1 4) = [] := by rfl
lemma contrib0_cExp1_36 : contrib0 (cExp 1) (S6.mk 0 8 3 4 4 3) = [] := by rfl
lemma contrib0_cExp1_37 : contrib0 (cExp 1) (S6.mk 1 0 0 3 2 16) = [] := by rfl
lemma contrib0_cExp1_38 : contrib0 (cExp 1) (S6.mk 1 0 2 3 4 12) = [] := by rfl
lemma contrib0_cExp1_39 : contrib0 (cExp 1) (S6.mk 1 0 4 3 0 14) = [] := by rfl
lemma contrib0_cExp1_40 : contrib0 (cExp 1) (S6.mk 1 0 4 3 6 8) = [] := by rfl
lemma contrib0_cExp1_41 : contrib0 (cExp 1) (S6.mk 1 0 4 3 12 2) = [] := by rfl
lemma contrib0_cExp1_42 : contrib0 (cExp 1) (S6.mk 1 0 4 9 6 2) = [] := by rfl
lemma contrib0_cExp1_43 : contrib0 (cExp 1) (S6.mk 1 0 8 3 4 6) = [(S6.mk 1 0 3 0 3 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (3 : ℕ)))))] := by rfl
lemma contrib0_cExp1_44 : contrib0 (cExp 1) (S6.mk 1 0 10 3 0 8) = [] := by rfl
lemma contrib0_cExp1_45 : contrib0 (cExp 1) (S6.mk 1 0 10 3 6 2) = [] := by rfl
lemma contrib0_cExp1_46 : contrib0 (cExp 1) (S6.mk 1 1 1 1 1 17) = [] := by rfl
lemma contrib0_cExp1_47 : contrib0 (cExp 1) (S6.mk 1 1 1 7 7 5) = [] := by rfl
lemma contrib0_cExp1_48 : contrib0 (cExp 1) (S6.mk 1 1 5 7 5 3) = [(S6.mk 0 0 0 5 3 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 0 4 4 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (3 : ℕ)))))] := by rfl
lemma contrib0_cExp1_49 : contrib0 (cExp 1) (S6.mk 1 1 7 7 1 5) = [(S6.mk 1 1 2 4 0 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (3 : ℕ)))))] := by rfl
lemma contrib0_cExp1_50 : contrib0 (cExp 1) (S6.mk 1 2 0 5 4 10) = [] := by rfl
lemma contrib0_cExp1_51 : contrib0 (cExp 1) (S6.mk 1 2 0 5 10 4) = [] := by rfl
lemma contrib0_cExp1_52 : contrib0 (cExp 1) (S6.mk 1 2 0 11 4 4) = [] := by rfl
lemma contrib0_cExp1_53 : contrib0 (cExp 1) (S6.mk 1 2 2 5 6 6) = [] := by rfl
lemma contrib0_cExp1_54 : contrib0 (cExp 1) (S6.mk 1 2 4 5 2 8) = [] := by rfl
lemma contrib0_cExp1_55 : contrib0 (cExp 1) (S6.mk 1 2 4 5 8 2) = [] := by rfl
lemma contrib0_cExp1_56 : contrib0 (cExp 1) (S6.mk 1 2 6 5 4 4) = [(S6.mk 0 1 1 3 2 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 1 2 3 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (3 : ℕ)))))] := by rfl
lemma contrib0_cExp1_57 : contrib0 (cExp 1) (S6.mk 1 2 8 5 0 6) = [] := by rfl
lemma contrib0_cExp1_58 : contrib0 (cExp 1) (S6.mk 1 2 10 5 2 2) = [(S6.mk 0 1 5 3 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp1_59 : contrib0 (cExp 1) (S6.mk 1 3 1 3 3 11) = [] := by rfl
lemma contrib0_cExp1_60 : contrib0 (cExp 1) (S6.mk 1 3 1 3 9 5) = [] := by rfl
lemma contrib0_cExp1_61 : contrib0 (cExp 1) (S6.mk 1 3 3 3 5 7) = [] := by rfl
lemma contrib0_cExp1_62 : contrib0 (cExp 1) (S6.mk 1 3 3 3 11 1) = [] := by rfl
lemma contrib0_cExp1_63 : contrib0 (cExp 1) (S6.mk 1 3 3 9 5 1) = [] := by rfl
lemma contrib0_cExp1_64 : contrib0 (cExp 1) (S6.mk 1 3 9 3 5 1) = [(S6.mk 0 2 4 1 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp1_65 : contrib0 (cExp 1) (S6.mk 1 4 0 1 0 16) = [] := by rfl
lemma contrib0_cExp1_66 : contrib0 (cExp 1) (S6.mk 1 4 0 7 6 4) = [(S6.mk 0 0 0 5 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp1_67 : contrib0 (cExp 1) (S6.mk 1 5 1 5 5 5) = [(S6.mk 0 1 1 3 2 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp1_68 : contrib0 (cExp 1) (S6.mk 1 5 3 5 1 7) = [] := by rfl
lemma contrib0_cExp1_69 : contrib0 (cExp 1) (S6.mk 1 5 5 5 3 3) = [(S6.mk 0 1 5 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 0 3 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 0 2 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (3 : ℕ)))))] := by rfl
lemma contrib0_cExp1_70 : contrib0 (cExp 1) (S6.mk 1 6 0 3 2 10) = [] := by rfl
lemma contrib0_cExp1_71 : contrib0 (cExp 1) (S6.mk 1 6 0 3 8 4) = [(S6.mk 0 2 0 1 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp1_72 : contrib0 (cExp 1) (S6.mk 1 6 2 3 4 6) = [(S6.mk 0 2 2 1 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp1_73 : contrib0 (cExp 1) (S6.mk 1 6 4 3 6 2) = [(S6.mk 0 2 4 1 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp1_74 : contrib0 (cExp 1) (S6.mk 1 8 4 5 2 2) = [] := by rfl
lemma contrib0_cExp1_75 : contrib0 (cExp 1) (S6.mk 1 9 1 3 3 5) = [(S6.mk 0 5 1 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp1_76 : contrib0 (cExp 1) (S6.mk 1 9 3 3 5 1) = [] := by rfl
lemma contrib0_cExp1_77 : contrib0 (cExp 1) (S6.mk 1 12 0 3 2 4) = [] := by rfl
lemma contrib0_cExp1_78 : contrib0 (cExp 1) (S6.mk 2 0 1 4 0 15) = [] := by rfl
lemma contrib0_cExp1_79 : contrib0 (cExp 1) (S6.mk 2 0 5 4 4 7) = [(S6.mk 2 0 0 1 3 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (3 : ℕ)))))] := by rfl
lemma contrib0_cExp1_80 : contrib0 (cExp 1) (S6.mk 2 0 7 4 0 9) = [] := by rfl
lemma contrib0_cExp1_81 : contrib0 (cExp 1) (S6.mk 2 0 7 4 6 3) = [(S6.mk 2 0 2 1 5 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (3 : ℕ)))))] := by rfl
lemma contrib0_cExp1_82 : contrib0 (cExp 1) (S6.mk 2 3 6 4 5 2) = [(S6.mk 0 2 4 1 3 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 1 2 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 4 1 3 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (3 : ℕ)))))] := by rfl
lemma contrib0_cExp1_83 : contrib0 (cExp 1) (S6.mk 12 0 1 2 0 7) = [] := by rfl
lemma contrib0_cExp1_84 : contrib0 (cExp 1) (S6.mk 12 0 1 8 0 1) = [] := by rfl
lemma contrib0_cExp1_85 : contrib0 (cExp 1) (S6.mk 12 0 7 2 0 1) = [] := by rfl
lemma contrib0_cExp1_86 : contrib0 (cExp 1) (S6.mk 12 1 2 0 5 2) = [] := by rfl
lemma contrib0_cExp1_87 : contrib0 (cExp 1) (S6.mk 12 1 4 0 1 4) = [] := by rfl
lemma contrib0_cExp1_88 : contrib0 (cExp 1) (S6.mk 12 1 6 0 3 0) = [] := by rfl
lemma contrib0_cExp1_89 : contrib0 (cExp 1) (S6.mk 12 4 3 0 0 3) = [] := by rfl
lemma contrib0_cExp1_90 : contrib0 (cExp 1) (S6.mk 12 6 1 2 0 1) = [] := by rfl
lemma contrib0_cExp1_91 : contrib0 (cExp 1) (S6.mk 13 0 2 3 4 0) = [] := by rfl
lemma contrib0_cExp1_92 : contrib0 (cExp 1) (S6.mk 13 0 4 3 0 2) = [] := by rfl
lemma contrib0_cExp1_93 : contrib0 (cExp 1) (S6.mk 13 2 2 5 0 0) = [] := by rfl
lemma contrib0_cExp1_94 : contrib0 (cExp 1) (S6.mk 17 0 4 1 0 0) = [] := by rfl
lemma contrib0_cExp1_95 : contrib0 (cExp 1) (S6.mk 18 0 1 2 0 1) = [] := by rfl
lemma contrib0_cExp1_96 : contrib0 (cExp 1) (S6.mk 18 1 0 0 3 0) = [] := by rfl

lemma contrib0_cExp2_0 : contrib0 (cExp 2) (S6.mk 0 0 1 2 0 19) = [] := by rfl
lemma contrib0_cExp2_1 : contrib0 (cExp 2) (S6.mk 0 0 1 2 6 13) = [] := by rfl
lemma contrib0_cExp2_2 : contrib0 (cExp 2) (S6.mk 0 0 1 8 0 13) = [] := by rfl
lemma contrib0_cExp2_3 : contrib0 (cExp 2) (S6.mk 0 0 5 2 4 11) = [] := by rfl
lemma contrib0_cExp2_4 : contrib0 (cExp 2) (S6.mk 0 0 5 2 10 5) = [] := by rfl
lemma contrib0_cExp2_5 : contrib0 (cExp 2) (S6.mk 0 0 5 8 4 5) = [] := by rfl
lemma contrib0_cExp2_6 : contrib0 (cExp 2) (S6.mk 0 0 7 2 0 13) = [] := by rfl
lemma contrib0_cExp2_7 : contrib0 (cExp 2) (S6.mk 0 0 7 2 6 7) = [(S6.mk 0 0 1 0 5 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 0 1 0 5 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_8 : contrib0 (cExp 2) (S6.mk 0 0 7 8 0 7) = [] := by rfl
lemma contrib0_cExp2_9 : contrib0 (cExp 2) (S6.mk 0 0 11 2 4 5) = [(S6.mk 0 0 5 0 3 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 0 5 0 3 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_10 : contrib0 (cExp 2) (S6.mk 0 1 0 0 3 18) = [] := by rfl
lemma contrib0_cExp2_11 : contrib0 (cExp 2) (S6.mk 0 1 0 6 3 12) = [] := by rfl
lemma contrib0_cExp2_12 : contrib0 (cExp 2) (S6.mk 0 1 2 0 5 14) = [] := by rfl
lemma contrib0_cExp2_13 : contrib0 (cExp 2) (S6.mk 0 1 4 0 1 16) = [] := by rfl
lemma contrib0_cExp2_14 : contrib0 (cExp 2) (S6.mk 0 1 4 6 1 10) = [] := by rfl
lemma contrib0_cExp2_15 : contrib0 (cExp 2) (S6.mk 0 1 4 6 7 4) = [] := by rfl
lemma contrib0_cExp2_16 : contrib0 (cExp 2) (S6.mk 0 1 4 12 1 4) = [] := by rfl
lemma contrib0_cExp2_17 : contrib0 (cExp 2) (S6.mk 0 1 6 6 3 6) = [(S6.mk 0 1 0 4 2 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 1 0 4 2 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_18 : contrib0 (cExp 2) (S6.mk 0 1 8 6 5 2) = [] := by rfl
lemma contrib0_cExp2_19 : contrib0 (cExp 2) (S6.mk 0 2 1 4 2 13) = [] := by rfl
lemma contrib0_cExp2_20 : contrib0 (cExp 2) (S6.mk 0 2 3 4 4 9) = [] := by rfl
lemma contrib0_cExp2_21 : contrib0 (cExp 2) (S6.mk 0 2 3 4 10 3) = [] := by rfl
lemma contrib0_cExp2_22 : contrib0 (cExp 2) (S6.mk 0 2 5 4 6 5) = [] := by rfl
lemma contrib0_cExp2_23 : contrib0 (cExp 2) (S6.mk 0 2 7 4 2 7) = [(S6.mk 0 2 1 2 1 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 2 1 2 1 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_24 : contrib0 (cExp 2) (S6.mk 0 2 9 4 4 3) = [(S6.mk 0 2 3 2 3 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 2 3 2 3 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_25 : contrib0 (cExp 2) (S6.mk 0 3 0 2 5 12) = [] := by rfl
lemma contrib0_cExp2_26 : contrib0 (cExp 2) (S6.mk 0 3 6 2 5 6) = [(S6.mk 0 3 0 0 4 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 3 0 0 4 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_27 : contrib0 (cExp 2) (S6.mk 0 4 3 6 6 3) = [] := by rfl
lemma contrib0_cExp2_28 : contrib0 (cExp 2) (S6.mk 0 4 5 6 2 5) = [] := by rfl
lemma contrib0_cExp2_29 : contrib0 (cExp 2) (S6.mk 0 4 9 6 0 3) = [] := by rfl
lemma contrib0_cExp2_30 : contrib0 (cExp 2) (S6.mk 0 5 0 4 1 12) = [] := by rfl
lemma contrib0_cExp2_31 : contrib0 (cExp 2) (S6.mk 0 5 4 4 5 4) = [] := by rfl
lemma contrib0_cExp2_32 : contrib0 (cExp 2) (S6.mk 0 5 6 4 1 6) = [(S6.mk 0 5 0 2 0 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 5 0 2 0 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_33 : contrib0 (cExp 2) (S6.mk 0 5 8 4 3 2) = [] := by rfl
lemma contrib0_cExp2_34 : contrib0 (cExp 2) (S6.mk 0 6 1 2 0 13) = [] := by rfl
lemma contrib0_cExp2_35 : contrib0 (cExp 2) (S6.mk 0 7 4 6 1 4) = [] := by rfl
lemma contrib0_cExp2_36 : contrib0 (cExp 2) (S6.mk 0 8 3 4 4 3) = [] := by rfl
lemma contrib0_cExp2_37 : contrib0 (cExp 2) (S6.mk 1 0 0 3 2 16) = [] := by rfl
lemma contrib0_cExp2_38 : contrib0 (cExp 2) (S6.mk 1 0 2 3 4 12) = [] := by rfl
lemma contrib0_cExp2_39 : contrib0 (cExp 2) (S6.mk 1 0 4 3 0 14) = [] := by rfl
lemma contrib0_cExp2_40 : contrib0 (cExp 2) (S6.mk 1 0 4 3 6 8) = [] := by rfl
lemma contrib0_cExp2_41 : contrib0 (cExp 2) (S6.mk 1 0 4 3 12 2) = [] := by rfl
lemma contrib0_cExp2_42 : contrib0 (cExp 2) (S6.mk 1 0 4 9 6 2) = [] := by rfl
lemma contrib0_cExp2_43 : contrib0 (cExp 2) (S6.mk 1 0 8 3 4 6) = [(S6.mk 1 0 2 1 3 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 0 2 1 3 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_44 : contrib0 (cExp 2) (S6.mk 1 0 10 3 0 8) = [] := by rfl
lemma contrib0_cExp2_45 : contrib0 (cExp 2) (S6.mk 1 0 10 3 6 2) = [] := by rfl
lemma contrib0_cExp2_46 : contrib0 (cExp 2) (S6.mk 1 1 1 1 1 17) = [] := by rfl
lemma contrib0_cExp2_47 : contrib0 (cExp 2) (S6.mk 1 1 1 7 7 5) = [(S6.mk 0 0 1 0 5 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_48 : contrib0 (cExp 2) (S6.mk 1 1 5 7 5 3) = [(S6.mk 0 0 5 0 3 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_49 : contrib0 (cExp 2) (S6.mk 1 1 7 7 1 5) = [(S6.mk 1 1 1 5 0 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 1 1 5 0 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_50 : contrib0 (cExp 2) (S6.mk 1 2 0 5 4 10) = [] := by rfl
lemma contrib0_cExp2_51 : contrib0 (cExp 2) (S6.mk 1 2 0 5 10 4) = [] := by rfl
lemma contrib0_cExp2_52 : contrib0 (cExp 2) (S6.mk 1 2 0 11 4 4) = [(S6.mk 0 1 0 4 2 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_53 : contrib0 (cExp 2) (S6.mk 1 2 2 5 6 6) = [] := by rfl
lemma contrib0_cExp2_54 : contrib0 (cExp 2) (S6.mk 1 2 4 5 2 8) = [] := by rfl
lemma contrib0_cExp2_55 : contrib0 (cExp 2) (S6.mk 1 2 4 5 8 2) = [] := by rfl
lemma contrib0_cExp2_56 : contrib0 (cExp 2) (S6.mk 1 2 6 5 4 4) = [(S6.mk 1 2 0 3 3 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 2 0 3 3 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_57 : contrib0 (cExp 2) (S6.mk 1 2 8 5 0 6) = [] := by rfl
lemma contrib0_cExp2_58 : contrib0 (cExp 2) (S6.mk 1 2 10 5 2 2) = [] := by rfl
lemma contrib0_cExp2_59 : contrib0 (cExp 2) (S6.mk 1 3 1 3 3 11) = [] := by rfl
lemma contrib0_cExp2_60 : contrib0 (cExp 2) (S6.mk 1 3 1 3 9 5) = [] := by rfl
lemma contrib0_cExp2_61 : contrib0 (cExp 2) (S6.mk 1 3 3 3 5 7) = [] := by rfl
lemma contrib0_cExp2_62 : contrib0 (cExp 2) (S6.mk 1 3 3 3 11 1) = [] := by rfl
lemma contrib0_cExp2_63 : contrib0 (cExp 2) (S6.mk 1 3 3 9 5 1) = [(S6.mk 0 2 3 2 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_64 : contrib0 (cExp 2) (S6.mk 1 3 9 3 5 1) = [] := by rfl
lemma contrib0_cExp2_65 : contrib0 (cExp 2) (S6.mk 1 4 0 1 0 16) = [] := by rfl
lemma contrib0_cExp2_66 : contrib0 (cExp 2) (S6.mk 1 4 0 7 6 4) = [(S6.mk 0 3 0 0 4 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_67 : contrib0 (cExp 2) (S6.mk 1 5 1 5 5 5) = [] := by rfl
lemma contrib0_cExp2_68 : contrib0 (cExp 2) (S6.mk 1 5 3 5 1 7) = [] := by rfl
lemma contrib0_cExp2_69 : contrib0 (cExp 2) (S6.mk 1 5 5 5 3 3) = [] := by rfl
lemma contrib0_cExp2_70 : contrib0 (cExp 2) (S6.mk 1 6 0 3 2 10) = [] := by rfl
lemma contrib0_cExp2_71 : contrib0 (cExp 2) (S6.mk 1 6 0 3 8 4) = [] := by rfl
lemma contrib0_cExp2_72 : contrib0 (cExp 2) (S6.mk 1 6 2 3 4 6) = [] := by rfl
lemma contrib0_cExp2_73 : contrib0 (cExp 2) (S6.mk 1 6 4 3 6 2) = [] := by rfl
lemma contrib0_cExp2_74 : contrib0 (cExp 2) (S6.mk 1 8 4 5 2 2) = [] := by rfl
lemma contrib0_cExp2_75 : contrib0 (cExp 2) (S6.mk 1 9 1 3 3 5) = [] := by rfl
lemma contrib0_cExp2_76 : contrib0 (cExp 2) (S6.mk 1 9 3 3 5 1) = [] := by rfl
lemma contrib0_cExp2_77 : contrib0 (cExp 2) (S6.mk 1 12 0 3 2 4) = [] := by rfl
lemma contrib0_cExp2_78 : contrib0 (cExp 2) (S6.mk 2 0 1 4 0 15) = [] := by rfl
lemma contrib0_cExp2_79 : contrib0 (cExp 2) (S6.mk 2 0 5 4 4 7) = [] := by rfl
lemma contrib0_cExp2_80 : contrib0 (cExp 2) (S6.mk 2 0 7 4 0 9) = [] := by rfl
lemma contrib0_cExp2_81 : contrib0 (cExp 2) (S6.mk 2 0 7 4 6 3) = [(S6.mk 2 0 1 2 5 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 0 1 2 5 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_82 : contrib0 (cExp 2) (S6.mk 2 3 6 4 5 2) = [(S6.mk 0 2 3 2 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 3 2 3 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 2 3 2 3 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ))))), (S6.mk 0 2 3 2 3 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 0 2 3 2 3 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_83 : contrib0 (cExp 2) (S6.mk 12 0 1 2 0 7) = [] := by rfl
lemma contrib0_cExp2_84 : contrib0 (cExp 2) (S6.mk 12 0 1 8 0 1) = [] := by rfl
lemma contrib0_cExp2_85 : contrib0 (cExp 2) (S6.mk 12 0 7 2 0 1) = [] := by rfl
lemma contrib0_cExp2_86 : contrib0 (cExp 2) (S6.mk 12 1 2 0 5 2) = [(S6.mk 2 1 2 0 4 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_87 : contrib0 (cExp 2) (S6.mk 12 1 4 0 1 4) = [(S6.mk 2 1 4 0 0 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_88 : contrib0 (cExp 2) (S6.mk 12 1 6 0 3 0) = [] := by rfl
lemma contrib0_cExp2_89 : contrib0 (cExp 2) (S6.mk 12 4 3 0 0 3) = [] := by rfl
lemma contrib0_cExp2_90 : contrib0 (cExp 2) (S6.mk 12 6 1 2 0 1) = [] := by rfl
lemma contrib0_cExp2_91 : contrib0 (cExp 2) (S6.mk 13 0 2 3 4 0) = [] := by rfl
lemma contrib0_cExp2_92 : contrib0 (cExp 2) (S6.mk 13 0 4 3 0 2) = [] := by rfl
lemma contrib0_cExp2_93 : contrib0 (cExp 2) (S6.mk 13 2 2 5 0 0) = [] := by rfl
lemma contrib0_cExp2_94 : contrib0 (cExp 2) (S6.mk 17 0 4 1 0 0) = [] := by rfl
lemma contrib0_cExp2_95 : contrib0 (cExp 2) (S6.mk 18 0 1 2 0 1) = [] := by rfl
lemma contrib0_cExp2_96 : contrib0 (cExp 2) (S6.mk 18 1 0 0 3 0) = [] := by rfl

lemma contrib0_cExp3_0 : contrib0 (cExp 3) (S6.mk 0 0 1 2 0 19) = [] := by rfl
lemma contrib0_cExp3_1 : contrib0 (cExp 3) (S6.mk 0 0 1 2 6 13) = [] := by rfl
lemma contrib0_cExp3_2 : contrib0 (cExp 3) (S6.mk 0 0 1 8 0 13) = [] := by rfl
lemma contrib0_cExp3_3 : contrib0 (cExp 3) (S6.mk 0 0 5 2 4 11) = [] := by rfl
lemma contrib0_cExp3_4 : contrib0 (cExp 3) (S6.mk 0 0 5 2 10 5) = [] := by rfl
lemma contrib0_cExp3_5 : contrib0 (cExp 3) (S6.mk 0 0 5 8 4 5) = [] := by rfl
lemma contrib0_cExp3_6 : contrib0 (cExp 3) (S6.mk 0 0 7 2 0 13) = [] := by rfl
lemma contrib0_cExp3_7 : contrib0 (cExp 3) (S6.mk 0 0 7 2 6 7) = [] := by rfl
lemma contrib0_cExp3_8 : contrib0 (cExp 3) (S6.mk 0 0 7 8 0 7) = [(S6.mk 0 0 1 5 0 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_9 : contrib0 (cExp 3) (S6.mk 0 0 11 2 4 5) = [] := by rfl
lemma contrib0_cExp3_10 : contrib0 (cExp 3) (S6.mk 0 1 0 0 3 18) = [] := by rfl
lemma contrib0_cExp3_11 : contrib0 (cExp 3) (S6.mk 0 1 0 6 3 12) = [] := by rfl
lemma contrib0_cExp3_12 : contrib0 (cExp 3) (S6.mk 0 1 2 0 5 14) = [] := by rfl
lemma contrib0_cExp3_13 : contrib0 (cExp 3) (S6.mk 0 1 4 0 1 16) = [] := by rfl
lemma contrib0_cExp3_14 : contrib0 (cExp 3) (S6.mk 0 1 4 6 1 10) = [] := by rfl
lemma contrib0_cExp3_15 : contrib0 (cExp 3) (S6.mk 0 1 4 6 7 4) = [] := by rfl
lemma contrib0_cExp3_16 : contrib0 (cExp 3) (S6.mk 0 1 4 12 1 4) = [] := by rfl
lemma contrib0_cExp3_17 : contrib0 (cExp 3) (S6.mk 0 1 6 6 3 6) = [(S6.mk 0 1 0 3 3 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_18 : contrib0 (cExp 3) (S6.mk 0 1 8 6 5 2) = [] := by rfl
lemma contrib0_cExp3_19 : contrib0 (cExp 3) (S6.mk 0 2 1 4 2 13) = [] := by rfl
lemma contrib0_cExp3_20 : contrib0 (cExp 3) (S6.mk 0 2 3 4 4 9) = [] := by rfl
lemma contrib0_cExp3_21 : contrib0 (cExp 3) (S6.mk 0 2 3 4 10 3) = [] := by rfl
lemma contrib0_cExp3_22 : contrib0 (cExp 3) (S6.mk 0 2 5 4 6 5) = [] := by rfl
lemma contrib0_cExp3_23 : contrib0 (cExp 3) (S6.mk 0 2 7 4 2 7) = [(S6.mk 0 2 1 1 2 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_24 : contrib0 (cExp 3) (S6.mk 0 2 9 4 4 3) = [(S6.mk 0 2 3 1 4 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_25 : contrib0 (cExp 3) (S6.mk 0 3 0 2 5 12) = [] := by rfl
lemma contrib0_cExp3_26 : contrib0 (cExp 3) (S6.mk 0 3 6 2 5 6) = [] := by rfl
lemma contrib0_cExp3_27 : contrib0 (cExp 3) (S6.mk 0 4 3 6 6 3) = [] := by rfl
lemma contrib0_cExp3_28 : contrib0 (cExp 3) (S6.mk 0 4 5 6 2 5) = [] := by rfl
lemma contrib0_cExp3_29 : contrib0 (cExp 3) (S6.mk 0 4 9 6 0 3) = [(S6.mk 0 4 3 3 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_30 : contrib0 (cExp 3) (S6.mk 0 5 0 4 1 12) = [] := by rfl
lemma contrib0_cExp3_31 : contrib0 (cExp 3) (S6.mk 0 5 4 4 5 4) = [] := by rfl
lemma contrib0_cExp3_32 : contrib0 (cExp 3) (S6.mk 0 5 6 4 1 6) = [(S6.mk 0 5 0 1 1 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_33 : contrib0 (cExp 3) (S6.mk 0 5 8 4 3 2) = [] := by rfl
lemma contrib0_cExp3_34 : contrib0 (cExp 3) (S6.mk 0 6 1 2 0 13) = [] := by rfl
lemma contrib0_cExp3_35 : contrib0 (cExp 3) (S6.mk 0 7 4 6 1 4) = [] := by rfl
lemma contrib0_cExp3_36 : contrib0 (cExp 3) (S6.mk 0 8 3 4 4 3) = [] := by rfl
lemma contrib0_cExp3_37 : contrib0 (cExp 3) (S6.mk 1 0 0 3 2 16) = [] := by rfl
lemma contrib0_cExp3_38 : contrib0 (cExp 3) (S6.mk 1 0 2 3 4 12) = [] := by rfl
lemma contrib0_cExp3_39 : contrib0 (cExp 3) (S6.mk 1 0 4 3 0 14) = [] := by rfl
lemma contrib0_cExp3_40 : contrib0 (cExp 3) (S6.mk 1 0 4 3 6 8) = [] := by rfl
lemma contrib0_cExp3_41 : contrib0 (cExp 3) (S6.mk 1 0 4 3 12 2) = [] := by rfl
lemma contrib0_cExp3_42 : contrib0 (cExp 3) (S6.mk 1 0 4 9 6 2) = [] := by rfl
lemma contrib0_cExp3_43 : contrib0 (cExp 3) (S6.mk 1 0 8 3 4 6) = [(S6.mk 1 0 2 0 4 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_44 : contrib0 (cExp 3) (S6.mk 1 0 10 3 0 8) = [(S6.mk 1 0 4 0 0 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_45 : contrib0 (cExp 3) (S6.mk 1 0 10 3 6 2) = [] := by rfl
lemma contrib0_cExp3_46 : contrib0 (cExp 3) (S6.mk 1 1 1 1 1 17) = [] := by rfl
lemma contrib0_cExp3_47 : contrib0 (cExp 3) (S6.mk 1 1 1 7 7 5) = [(S6.mk 0 0 1 5 0 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_48 : contrib0 (cExp 3) (S6.mk 1 1 5 7 5 3) = [] := by rfl
lemma contrib0_cExp3_49 : contrib0 (cExp 3) (S6.mk 1 1 7 7 1 5) = [(S6.mk 1 1 1 4 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_50 : contrib0 (cExp 3) (S6.mk 1 2 0 5 4 10) = [] := by rfl
lemma contrib0_cExp3_51 : contrib0 (cExp 3) (S6.mk 1 2 0 5 10 4) = [(S6.mk 0 1 0 3 3 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_52 : contrib0 (cExp 3) (S6.mk 1 2 0 11 4 4) = [] := by rfl
lemma contrib0_cExp3_53 : contrib0 (cExp 3) (S6.mk 1 2 2 5 6 6) = [] := by rfl
lemma contrib0_cExp3_54 : contrib0 (cExp 3) (S6.mk 1 2 4 5 2 8) = [] := by rfl
lemma contrib0_cExp3_55 : contrib0 (cExp 3) (S6.mk 1 2 4 5 8 2) = [(S6.mk 0 1 4 3 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_56 : contrib0 (cExp 3) (S6.mk 1 2 6 5 4 4) = [(S6.mk 1 2 0 2 4 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_57 : contrib0 (cExp 3) (S6.mk 1 2 8 5 0 6) = [(S6.mk 1 2 2 2 0 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_58 : contrib0 (cExp 3) (S6.mk 1 2 10 5 2 2) = [] := by rfl
lemma contrib0_cExp3_59 : contrib0 (cExp 3) (S6.mk 1 3 1 3 3 11) = [] := by rfl
lemma contrib0_cExp3_60 : contrib0 (cExp 3) (S6.mk 1 3 1 3 9 5) = [(S6.mk 0 2 1 1 2 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_61 : contrib0 (cExp 3) (S6.mk 1 3 3 3 5 7) = [] := by rfl
lemma contrib0_cExp3_62 : contrib0 (cExp 3) (S6.mk 1 3 3 3 11 1) = [(S6.mk 0 2 3 1 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_63 : contrib0 (cExp 3) (S6.mk 1 3 3 9 5 1) = [] := by rfl
lemma contrib0_cExp3_64 : contrib0 (cExp 3) (S6.mk 1 3 9 3 5 1) = [] := by rfl
lemma contrib0_cExp3_65 : contrib0 (cExp 3) (S6.mk 1 4 0 1 0 16) = [] := by rfl
lemma contrib0_cExp3_66 : contrib0 (cExp 3) (S6.mk 1 4 0 7 6 4) = [] := by rfl
lemma contrib0_cExp3_67 : contrib0 (cExp 3) (S6.mk 1 5 1 5 5 5) = [(S6.mk 0 1 0 3 3 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_68 : contrib0 (cExp 3) (S6.mk 1 5 3 5 1 7) = [] := by rfl
lemma contrib0_cExp3_69 : contrib0 (cExp 3) (S6.mk 1 5 5 5 3 3) = [(S6.mk 0 1 4 3 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_70 : contrib0 (cExp 3) (S6.mk 1 6 0 3 2 10) = [] := by rfl
lemma contrib0_cExp3_71 : contrib0 (cExp 3) (S6.mk 1 6 0 3 8 4) = [(S6.mk 0 5 0 1 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_72 : contrib0 (cExp 3) (S6.mk 1 6 2 3 4 6) = [(S6.mk 0 2 1 1 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_73 : contrib0 (cExp 3) (S6.mk 1 6 4 3 6 2) = [(S6.mk 0 2 3 1 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_74 : contrib0 (cExp 3) (S6.mk 1 8 4 5 2 2) = [(S6.mk 0 4 3 3 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_75 : contrib0 (cExp 3) (S6.mk 1 9 1 3 3 5) = [(S6.mk 0 5 0 1 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_76 : contrib0 (cExp 3) (S6.mk 1 9 3 3 5 1) = [] := by rfl
lemma contrib0_cExp3_77 : contrib0 (cExp 3) (S6.mk 1 12 0 3 2 4) = [] := by rfl
lemma contrib0_cExp3_78 : contrib0 (cExp 3) (S6.mk 2 0 1 4 0 15) = [] := by rfl
lemma contrib0_cExp3_79 : contrib0 (cExp 3) (S6.mk 2 0 5 4 4 7) = [] := by rfl
lemma contrib0_cExp3_80 : contrib0 (cExp 3) (S6.mk 2 0 7 4 0 9) = [(S6.mk 2 0 1 1 0 6, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_81 : contrib0 (cExp 3) (S6.mk 2 0 7 4 6 3) = [(S6.mk 2 0 1 1 6 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_82 : contrib0 (cExp 3) (S6.mk 2 3 6 4 5 2) = [(S6.mk 0 2 3 1 4 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ))))), (S6.mk 0 2 3 1 4 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 0 2 3 1 4 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_83 : contrib0 (cExp 3) (S6.mk 12 0 1 2 0 7) = [(S6.mk 2 0 1 1 0 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_84 : contrib0 (cExp 3) (S6.mk 12 0 1 8 0 1) = [(S6.mk 2 0 1 7 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_85 : contrib0 (cExp 3) (S6.mk 12 0 7 2 0 1) = [(S6.mk 2 0 7 1 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_86 : contrib0 (cExp 3) (S6.mk 12 1 2 0 5 2) = [] := by rfl
lemma contrib0_cExp3_87 : contrib0 (cExp 3) (S6.mk 12 1 4 0 1 4) = [] := by rfl
lemma contrib0_cExp3_88 : contrib0 (cExp 3) (S6.mk 12 1 6 0 3 0) = [] := by rfl
lemma contrib0_cExp3_89 : contrib0 (cExp 3) (S6.mk 12 4 3 0 0 3) = [] := by rfl
lemma contrib0_cExp3_90 : contrib0 (cExp 3) (S6.mk 12 6 1 2 0 1) = [(S6.mk 2 6 1 1 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_91 : contrib0 (cExp 3) (S6.mk 13 0 2 3 4 0) = [] := by rfl
lemma contrib0_cExp3_92 : contrib0 (cExp 3) (S6.mk 13 0 4 3 0 2) = [(S6.mk 3 0 4 2 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (1 : ℕ))))), (S6.mk 8 0 1 1 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ))))), (S6.mk 8 0 1 1 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_93 : contrib0 (cExp 3) (S6.mk 13 2 2 5 0 0) = [] := by rfl
lemma contrib0_cExp3_94 : contrib0 (cExp 3) (S6.mk 17 0 4 1 0 0) = [] := by rfl
lemma contrib0_cExp3_95 : contrib0 (cExp 3) (S6.mk 18 0 1 2 0 1) = [(S6.mk 8 0 1 1 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_96 : contrib0 (cExp 3) (S6.mk 18 1 0 0 3 0) = [] := by rfl

lemma contrib0_cExp4_0 : contrib0 (cExp 4) (S6.mk 0 0 1 2 0 19) = [] := by rfl
lemma contrib0_cExp4_1 : contrib0 (cExp 4) (S6.mk 0 0 1 2 6 13) = [] := by rfl
lemma contrib0_cExp4_2 : contrib0 (cExp 4) (S6.mk 0 0 1 8 0 13) = [] := by rfl
lemma contrib0_cExp4_3 : contrib0 (cExp 4) (S6.mk 0 0 5 2 4 11) = [] := by rfl
lemma contrib0_cExp4_4 : contrib0 (cExp 4) (S6.mk 0 0 5 2 10 5) = [] := by rfl
lemma contrib0_cExp4_5 : contrib0 (cExp 4) (S6.mk 0 0 5 8 4 5) = [] := by rfl
lemma contrib0_cExp4_6 : contrib0 (cExp 4) (S6.mk 0 0 7 2 0 13) = [] := by rfl
lemma contrib0_cExp4_7 : contrib0 (cExp 4) (S6.mk 0 0 7 2 6 7) = [] := by rfl
lemma contrib0_cExp4_8 : contrib0 (cExp 4) (S6.mk 0 0 7 8 0 7) = [] := by rfl
lemma contrib0_cExp4_9 : contrib0 (cExp 4) (S6.mk 0 0 11 2 4 5) = [] := by rfl
lemma contrib0_cExp4_10 : contrib0 (cExp 4) (S6.mk 0 1 0 0 3 18) = [] := by rfl
lemma contrib0_cExp4_11 : contrib0 (cExp 4) (S6.mk 0 1 0 6 3 12) = [] := by rfl
lemma contrib0_cExp4_12 : contrib0 (cExp 4) (S6.mk 0 1 2 0 5 14) = [] := by rfl
lemma contrib0_cExp4_13 : contrib0 (cExp 4) (S6.mk 0 1 4 0 1 16) = [] := by rfl
lemma contrib0_cExp4_14 : contrib0 (cExp 4) (S6.mk 0 1 4 6 1 10) = [] := by rfl
lemma contrib0_cExp4_15 : contrib0 (cExp 4) (S6.mk 0 1 4 6 7 4) = [] := by rfl
lemma contrib0_cExp4_16 : contrib0 (cExp 4) (S6.mk 0 1 4 12 1 4) = [] := by rfl
lemma contrib0_cExp4_17 : contrib0 (cExp 4) (S6.mk 0 1 6 6 3 6) = [(S6.mk 0 1 0 3 2 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 1 0 3 2 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_18 : contrib0 (cExp 4) (S6.mk 0 1 8 6 5 2) = [(S6.mk 0 1 2 3 4 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 1 2 3 4 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_19 : contrib0 (cExp 4) (S6.mk 0 2 1 4 2 13) = [] := by rfl
lemma contrib0_cExp4_20 : contrib0 (cExp 4) (S6.mk 0 2 3 4 4 9) = [] := by rfl
lemma contrib0_cExp4_21 : contrib0 (cExp 4) (S6.mk 0 2 3 4 10 3) = [] := by rfl
lemma contrib0_cExp4_22 : contrib0 (cExp 4) (S6.mk 0 2 5 4 6 5) = [] := by rfl
lemma contrib0_cExp4_23 : contrib0 (cExp 4) (S6.mk 0 2 7 4 2 7) = [(S6.mk 0 2 1 1 1 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 2 1 1 1 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_24 : contrib0 (cExp 4) (S6.mk 0 2 9 4 4 3) = [(S6.mk 0 2 3 1 3 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 2 3 1 3 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_25 : contrib0 (cExp 4) (S6.mk 0 3 0 2 5 12) = [] := by rfl
lemma contrib0_cExp4_26 : contrib0 (cExp 4) (S6.mk 0 3 6 2 5 6) = [] := by rfl
lemma contrib0_cExp4_27 : contrib0 (cExp 4) (S6.mk 0 4 3 6 6 3) = [] := by rfl
lemma contrib0_cExp4_28 : contrib0 (cExp 4) (S6.mk 0 4 5 6 2 5) = [] := by rfl
lemma contrib0_cExp4_29 : contrib0 (cExp 4) (S6.mk 0 4 9 6 0 3) = [] := by rfl
lemma contrib0_cExp4_30 : contrib0 (cExp 4) (S6.mk 0 5 0 4 1 12) = [] := by rfl
lemma contrib0_cExp4_31 : contrib0 (cExp 4) (S6.mk 0 5 4 4 5 4) = [] := by rfl
lemma contrib0_cExp4_32 : contrib0 (cExp 4) (S6.mk 0 5 6 4 1 6) = [(S6.mk 0 5 0 1 0 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 5 0 1 0 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_33 : contrib0 (cExp 4) (S6.mk 0 5 8 4 3 2) = [(S6.mk 0 5 2 1 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 5 2 1 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_34 : contrib0 (cExp 4) (S6.mk 0 6 1 2 0 13) = [] := by rfl
lemma contrib0_cExp4_35 : contrib0 (cExp 4) (S6.mk 0 7 4 6 1 4) = [] := by rfl
lemma contrib0_cExp4_36 : contrib0 (cExp 4) (S6.mk 0 8 3 4 4 3) = [] := by rfl
lemma contrib0_cExp4_37 : contrib0 (cExp 4) (S6.mk 1 0 0 3 2 16) = [] := by rfl
lemma contrib0_cExp4_38 : contrib0 (cExp 4) (S6.mk 1 0 2 3 4 12) = [] := by rfl
lemma contrib0_cExp4_39 : contrib0 (cExp 4) (S6.mk 1 0 4 3 0 14) = [] := by rfl
lemma contrib0_cExp4_40 : contrib0 (cExp 4) (S6.mk 1 0 4 3 6 8) = [] := by rfl
lemma contrib0_cExp4_41 : contrib0 (cExp 4) (S6.mk 1 0 4 3 12 2) = [] := by rfl
lemma contrib0_cExp4_42 : contrib0 (cExp 4) (S6.mk 1 0 4 9 6 2) = [] := by rfl
lemma contrib0_cExp4_43 : contrib0 (cExp 4) (S6.mk 1 0 8 3 4 6) = [(S6.mk 1 0 2 0 3 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 0 2 0 3 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_44 : contrib0 (cExp 4) (S6.mk 1 0 10 3 0 8) = [] := by rfl
lemma contrib0_cExp4_45 : contrib0 (cExp 4) (S6.mk 1 0 10 3 6 2) = [(S6.mk 1 0 4 0 5 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 0 4 0 5 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_46 : contrib0 (cExp 4) (S6.mk 1 1 1 1 1 17) = [] := by rfl
lemma contrib0_cExp4_47 : contrib0 (cExp 4) (S6.mk 1 1 1 7 7 5) = [] := by rfl
lemma contrib0_cExp4_48 : contrib0 (cExp 4) (S6.mk 1 1 5 7 5 3) = [] := by rfl
lemma contrib0_cExp4_49 : contrib0 (cExp 4) (S6.mk 1 1 7 7 1 5) = [(S6.mk 1 1 1 4 0 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 1 1 4 0 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_50 : contrib0 (cExp 4) (S6.mk 1 2 0 5 4 10) = [(S6.mk 0 1 0 3 2 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_51 : contrib0 (cExp 4) (S6.mk 1 2 0 5 10 4) = [] := by rfl
lemma contrib0_cExp4_52 : contrib0 (cExp 4) (S6.mk 1 2 0 11 4 4) = [] := by rfl
lemma contrib0_cExp4_53 : contrib0 (cExp 4) (S6.mk 1 2 2 5 6 6) = [(S6.mk 0 1 2 3 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_54 : contrib0 (cExp 4) (S6.mk 1 2 4 5 2 8) = [(S6.mk 0 1 4 3 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_55 : contrib0 (cExp 4) (S6.mk 1 2 4 5 8 2) = [] := by rfl
lemma contrib0_cExp4_56 : contrib0 (cExp 4) (S6.mk 1 2 6 5 4 4) = [(S6.mk 1 2 0 2 3 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 2 0 2 3 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_57 : contrib0 (cExp 4) (S6.mk 1 2 8 5 0 6) = [] := by rfl
lemma contrib0_cExp4_58 : contrib0 (cExp 4) (S6.mk 1 2 10 5 2 2) = [(S6.mk 1 2 4 2 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 2 4 2 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_59 : contrib0 (cExp 4) (S6.mk 1 3 1 3 3 11) = [(S6.mk 0 2 1 1 1 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_60 : contrib0 (cExp 4) (S6.mk 1 3 1 3 9 5) = [] := by rfl
lemma contrib0_cExp4_61 : contrib0 (cExp 4) (S6.mk 1 3 3 3 5 7) = [(S6.mk 0 2 3 1 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_62 : contrib0 (cExp 4) (S6.mk 1 3 3 3 11 1) = [] := by rfl
lemma contrib0_cExp4_63 : contrib0 (cExp 4) (S6.mk 1 3 3 9 5 1) = [] := by rfl
lemma contrib0_cExp4_64 : contrib0 (cExp 4) (S6.mk 1 3 9 3 5 1) = [] := by rfl
lemma contrib0_cExp4_65 : contrib0 (cExp 4) (S6.mk 1 4 0 1 0 16) = [] := by rfl
lemma contrib0_cExp4_66 : contrib0 (cExp 4) (S6.mk 1 4 0 7 6 4) = [] := by rfl
lemma contrib0_cExp4_67 : contrib0 (cExp 4) (S6.mk 1 5 1 5 5 5) = [(S6.mk 0 1 0 3 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_68 : contrib0 (cExp 4) (S6.mk 1 5 3 5 1 7) = [] := by rfl
lemma contrib0_cExp4_69 : contrib0 (cExp 4) (S6.mk 1 5 5 5 3 3) = [(S6.mk 0 1 4 3 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_70 : contrib0 (cExp 4) (S6.mk 1 6 0 3 2 10) = [(S6.mk 0 5 0 1 0 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_71 : contrib0 (cExp 4) (S6.mk 1 6 0 3 8 4) = [] := by rfl
lemma contrib0_cExp4_72 : contrib0 (cExp 4) (S6.mk 1 6 2 3 4 6) = [(S6.mk 0 2 1 1 1 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 2 1 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_73 : contrib0 (cExp 4) (S6.mk 1 6 4 3 6 2) = [(S6.mk 0 2 3 1 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_74 : contrib0 (cExp 4) (S6.mk 1 8 4 5 2 2) = [] := by rfl
lemma contrib0_cExp4_75 : contrib0 (cExp 4) (S6.mk 1 9 1 3 3 5) = [(S6.mk 0 5 0 1 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_76 : contrib0 (cExp 4) (S6.mk 1 9 3 3 5 1) = [(S6.mk 0 5 2 1 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_77 : contrib0 (cExp 4) (S6.mk 1 12 0 3 2 4) = [] := by rfl
lemma contrib0_cExp4_78 : contrib0 (cExp 4) (S6.mk 2 0 1 4 0 15) = [] := by rfl
lemma contrib0_cExp4_79 : contrib0 (cExp 4) (S6.mk 2 0 5 4 4 7) = [] := by rfl
lemma contrib0_cExp4_80 : contrib0 (cExp 4) (S6.mk 2 0 7 4 0 9) = [] := by rfl
lemma contrib0_cExp4_81 : contrib0 (cExp 4) (S6.mk 2 0 7 4 6 3) = [(S6.mk 2 0 1 1 5 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 0 1 1 5 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_82 : contrib0 (cExp 4) (S6.mk 2 3 6 4 5 2) = [(S6.mk 0 2 3 1 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 3 1 3 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 2 3 1 3 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ))))), (S6.mk 2 3 0 1 4 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 2 3 1 3 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (1 : ℕ))))), (S6.mk 2 3 0 1 4 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_83 : contrib0 (cExp 4) (S6.mk 12 0 1 2 0 7) = [] := by rfl
lemma contrib0_cExp4_84 : contrib0 (cExp 4) (S6.mk 12 0 1 8 0 1) = [] := by rfl
lemma contrib0_cExp4_85 : contrib0 (cExp 4) (S6.mk 12 0 7 2 0 1) = [] := by rfl
lemma contrib0_cExp4_86 : contrib0 (cExp 4) (S6.mk 12 1 2 0 5 2) = [] := by rfl
lemma contrib0_cExp4_87 : contrib0 (cExp 4) (S6.mk 12 1 4 0 1 4) = [] := by rfl
lemma contrib0_cExp4_88 : contrib0 (cExp 4) (S6.mk 12 1 6 0 3 0) = [] := by rfl
lemma contrib0_cExp4_89 : contrib0 (cExp 4) (S6.mk 12 4 3 0 0 3) = [] := by rfl
lemma contrib0_cExp4_90 : contrib0 (cExp 4) (S6.mk 12 6 1 2 0 1) = [] := by rfl
lemma contrib0_cExp4_91 : contrib0 (cExp 4) (S6.mk 13 0 2 3 4 0) = [(S6.mk 3 0 2 2 3 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_92 : contrib0 (cExp 4) (S6.mk 13 0 4 3 0 2) = [] := by rfl
lemma contrib0_cExp4_93 : contrib0 (cExp 4) (S6.mk 13 2 2 5 0 0) = [] := by rfl
lemma contrib0_cExp4_94 : contrib0 (cExp 4) (S6.mk 17 0 4 1 0 0) = [] := by rfl
lemma contrib0_cExp4_95 : contrib0 (cExp 4) (S6.mk 18 0 1 2 0 1) = [] := by rfl
lemma contrib0_cExp4_96 : contrib0 (cExp 4) (S6.mk 18 1 0 0 3 0) = [] := by rfl

lemma contrib0_f2Exp_0 : contrib0 f2Exp (S6.mk 0 0 1 2 0 19) = [(S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_1 : contrib0 f2Exp (S6.mk 0 0 1 2 6 13) = [(S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 6 1, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_2 : contrib0 f2Exp (S6.mk 0 0 1 8 0 13) = [(S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 8 0 1, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_3 : contrib0 f2Exp (S6.mk 0 0 5 2 4 11) = [] := by rfl
lemma contrib0_f2Exp_4 : contrib0 f2Exp (S6.mk 0 0 5 2 10 5) = [] := by rfl
lemma contrib0_f2Exp_5 : contrib0 f2Exp (S6.mk 0 0 5 8 4 5) = [] := by rfl
lemma contrib0_f2Exp_6 : contrib0 f2Exp (S6.mk 0 0 7 2 0 13) = [(S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 7 2 0 1, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_7 : contrib0 f2Exp (S6.mk 0 0 7 2 6 7) = [(S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 6 1, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 7 2 0 1, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 6 1, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 7 2 0 1, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_8 : contrib0 f2Exp (S6.mk 0 0 7 8 0 7) = [(S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 8 0 1, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 7 2 0 1, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 8 0 1, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 7 2 0 1, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_9 : contrib0 f2Exp (S6.mk 0 0 11 2 4 5) = [] := by rfl
lemma contrib0_f2Exp_10 : contrib0 f2Exp (S6.mk 0 1 0 0 3 18) = [(S6.mk 0 1 0 0 3 6, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_11 : contrib0 f2Exp (S6.mk 0 1 0 6 3 12) = [(S6.mk 0 1 0 0 3 6, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 1 0 0 3 6, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 1 0 6 3 0, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_12 : contrib0 f2Exp (S6.mk 0 1 2 0 5 14) = [(S6.mk 0 1 2 0 5 2, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_13 : contrib0 f2Exp (S6.mk 0 1 4 0 1 16) = [(S6.mk 0 1 4 0 1 4, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_14 : contrib0 f2Exp (S6.mk 0 1 4 6 1 10) = [(S6.mk 0 1 4 0 1 4, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 1 4 0 1 4, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_15 : contrib0 f2Exp (S6.mk 0 1 4 6 7 4) = [(S6.mk 0 1 4 0 1 4, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 1 4 0 1 4, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_16 : contrib0 f2Exp (S6.mk 0 1 4 12 1 4) = [(S6.mk 0 1 4 0 1 4, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_17 : contrib0 f2Exp (S6.mk 0 1 6 6 3 6) = [(S6.mk 0 1 0 0 3 6, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 1 0 6 3 0, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 1 0 0 3 6, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 1 6 0 3 0, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 1 0 6 3 0, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 1 6 0 3 0, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_18 : contrib0 f2Exp (S6.mk 0 1 8 6 5 2) = [(S6.mk 0 1 2 0 5 2, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 1 2 0 5 2, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_19 : contrib0 f2Exp (S6.mk 0 2 1 4 2 13) = [(S6.mk 0 2 1 4 2 1, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_20 : contrib0 f2Exp (S6.mk 0 2 3 4 4 9) = [] := by rfl
lemma contrib0_f2Exp_21 : contrib0 f2Exp (S6.mk 0 2 3 4 10 3) = [] := by rfl
lemma contrib0_f2Exp_22 : contrib0 f2Exp (S6.mk 0 2 5 4 6 5) = [] := by rfl
lemma contrib0_f2Exp_23 : contrib0 f2Exp (S6.mk 0 2 7 4 2 7) = [(S6.mk 0 2 1 4 2 1, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 2 1 4 2 1, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_24 : contrib0 f2Exp (S6.mk 0 2 9 4 4 3) = [] := by rfl
lemma contrib0_f2Exp_25 : contrib0 f2Exp (S6.mk 0 3 0 2 5 12) = [(S6.mk 0 3 0 2 5 0, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_26 : contrib0 f2Exp (S6.mk 0 3 6 2 5 6) = [(S6.mk 0 3 0 2 5 0, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 3 0 2 5 0, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_27 : contrib0 f2Exp (S6.mk 0 4 3 6 6 3) = [(S6.mk 0 1 2 0 5 2, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 1 2 0 5 2, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 0 4 3 0 0 3, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 4 3 0 0 3, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_28 : contrib0 f2Exp (S6.mk 0 4 5 6 2 5) = [(S6.mk 0 1 4 0 1 4, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 1 4 0 1 4, ((1 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_29 : contrib0 f2Exp (S6.mk 0 4 9 6 0 3) = [(S6.mk 0 4 3 0 0 3, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 4 3 0 0 3, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_30 : contrib0 f2Exp (S6.mk 0 5 0 4 1 12) = [(S6.mk 0 5 0 4 1 0, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_31 : contrib0 f2Exp (S6.mk 0 5 4 4 5 4) = [] := by rfl
lemma contrib0_f2Exp_32 : contrib0 f2Exp (S6.mk 0 5 6 4 1 6) = [(S6.mk 0 5 0 4 1 0, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 5 0 4 1 0, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_33 : contrib0 f2Exp (S6.mk 0 5 8 4 3 2) = [(S6.mk 0 2 1 4 2 1, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 2 1 4 2 1, ((1 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_34 : contrib0 f2Exp (S6.mk 0 6 1 2 0 13) = [(S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 6 1 2 0 1, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_35 : contrib0 f2Exp (S6.mk 0 7 4 6 1 4) = [(S6.mk 0 1 4 0 1 4, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 4 3 0 0 3, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 1 4 0 1 4, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 4 3 0 0 3, ((1 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_36 : contrib0 f2Exp (S6.mk 0 8 3 4 4 3) = [(S6.mk 0 2 1 4 2 1, ((1 / 2 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_37 : contrib0 f2Exp (S6.mk 1 0 0 3 2 16) = [(S6.mk 1 0 0 3 2 4, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_38 : contrib0 f2Exp (S6.mk 1 0 2 3 4 12) = [(S6.mk 1 0 2 3 4 0, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_39 : contrib0 f2Exp (S6.mk 1 0 4 3 0 14) = [(S6.mk 0 0 1 2 0 7, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 4 3 0 2, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_40 : contrib0 f2Exp (S6.mk 1 0 4 3 6 8) = [(S6.mk 0 0 1 2 0 7, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 6 1, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 4 3 0 2, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 6 1, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 4 3 0 2, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_41 : contrib0 f2Exp (S6.mk 1 0 4 3 12 2) = [(S6.mk 0 0 1 2 6 1, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 6 1, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 4 3 0 2, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_42 : contrib0 f2Exp (S6.mk 1 0 4 9 6 2) = [(S6.mk 0 0 1 2 6 1, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 8 0 1, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 6 1, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 4 3 0 2, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 8 0 1, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 4 3 0 2, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_43 : contrib0 f2Exp (S6.mk 1 0 8 3 4 6) = [(S6.mk 1 0 2 3 4 0, ((1 : ℂ) * (1 : ℂ))), (S6.mk 1 0 2 3 4 0, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_44 : contrib0 f2Exp (S6.mk 1 0 10 3 0 8) = [(S6.mk 0 0 1 2 0 7, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 0 7 2 0 1, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 4 3 0 2, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 7 2 0 1, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 4 3 0 2, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_45 : contrib0 f2Exp (S6.mk 1 0 10 3 6 2) = [(S6.mk 0 0 1 2 6 1, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 0 7 2 0 1, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 6 1, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 4 3 0 2, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 0 7 2 0 1, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 4 3 0 2, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_46 : contrib0 f2Exp (S6.mk 1 1 1 1 1 17) = [(S6.mk 1 1 1 1 1 5, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_47 : contrib0 f2Exp (S6.mk 1 1 1 7 7 5) = [(S6.mk 1 1 1 1 1 5, ((1 : ℂ) * (1 : ℂ))), (S6.mk 1 1 1 1 1 5, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_48 : contrib0 f2Exp (S6.mk 1 1 5 7 5 3) = [(S6.mk 0 1 2 0 5 2, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 1 2 0 5 2, ((1 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_49 : contrib0 f2Exp (S6.mk 1 1 7 7 1 5) = [(S6.mk 0 1 4 0 1 4, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 1 1 1 1 1 5, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 1 4 0 1 4, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 1 1 1 1 5, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_50 : contrib0 f2Exp (S6.mk 1 2 0 5 4 10) = [] := by rfl
lemma contrib0_f2Exp_51 : contrib0 f2Exp (S6.mk 1 2 0 5 10 4) = [] := by rfl
lemma contrib0_f2Exp_52 : contrib0 f2Exp (S6.mk 1 2 0 11 4 4) = [] := by rfl
lemma contrib0_f2Exp_53 : contrib0 f2Exp (S6.mk 1 2 2 5 6 6) = [(S6.mk 1 2 2 5 0 0, ((1 : ℂ) * (1 : ℂ))), (S6.mk 1 2 2 5 0 0, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_54 : contrib0 f2Exp (S6.mk 1 2 4 5 2 8) = [(S6.mk 0 2 1 4 2 1, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 2 1 4 2 1, ((1 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_55 : contrib0 f2Exp (S6.mk 1 2 4 5 8 2) = [(S6.mk 0 2 1 4 2 1, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 2 1 4 2 1, ((1 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_56 : contrib0 f2Exp (S6.mk 1 2 6 5 4 4) = [] := by rfl
lemma contrib0_f2Exp_57 : contrib0 f2Exp (S6.mk 1 2 8 5 0 6) = [(S6.mk 1 2 2 5 0 0, ((1 : ℂ) * (1 : ℂ))), (S6.mk 1 2 2 5 0 0, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_58 : contrib0 f2Exp (S6.mk 1 2 10 5 2 2) = [(S6.mk 0 2 1 4 2 1, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 2 1 4 2 1, ((1 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_59 : contrib0 f2Exp (S6.mk 1 3 1 3 3 11) = [(S6.mk 1 0 0 3 2 4, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 1 0 0 3 2 4, ((1 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_60 : contrib0 f2Exp (S6.mk 1 3 1 3 9 5) = [(S6.mk 1 0 0 3 2 4, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 1 0 0 3 2 4, ((1 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_61 : contrib0 f2Exp (S6.mk 1 3 3 3 5 7) = [(S6.mk 0 3 0 2 5 0, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 1 0 2 3 4 0, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 3 0 2 5 0, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 2 3 4 0, ((1 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_62 : contrib0 f2Exp (S6.mk 1 3 3 3 11 1) = [(S6.mk 0 3 0 2 5 0, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 1 0 2 3 4 0, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 3 0 2 5 0, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 2 3 4 0, ((1 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_63 : contrib0 f2Exp (S6.mk 1 3 3 9 5 1) = [(S6.mk 0 3 0 2 5 0, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 1 0 2 3 4 0, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 3 0 2 5 0, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 2 3 4 0, ((1 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_64 : contrib0 f2Exp (S6.mk 1 3 9 3 5 1) = [(S6.mk 0 3 0 2 5 0, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 1 0 2 3 4 0, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 3 0 2 5 0, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 2 3 4 0, ((1 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_65 : contrib0 f2Exp (S6.mk 1 4 0 1 0 16) = [(S6.mk 1 4 0 1 0 4, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_66 : contrib0 f2Exp (S6.mk 1 4 0 7 6 4) = [(S6.mk 1 4 0 1 0 4, ((1 : ℂ) * (1 : ℂ))), (S6.mk 1 4 0 1 0 4, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_67 : contrib0 f2Exp (S6.mk 1 5 1 5 5 5) = [] := by rfl
lemma contrib0_f2Exp_68 : contrib0 f2Exp (S6.mk 1 5 3 5 1 7) = [(S6.mk 0 5 0 4 1 0, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 1 2 2 5 0 0, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 5 0 4 1 0, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 2 2 5 0 0, ((1 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_69 : contrib0 f2Exp (S6.mk 1 5 5 5 3 3) = [(S6.mk 0 2 1 4 2 1, ((1 / 2 : ℂ) * (1 / 2 : ℂ))), (S6.mk 0 2 1 4 2 1, ((1 / 2 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_70 : contrib0 f2Exp (S6.mk 1 6 0 3 2 10) = [(S6.mk 1 0 0 3 2 4, ((1 : ℂ) * (1 : ℂ))), (S6.mk 1 0 0 3 2 4, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_71 : contrib0 f2Exp (S6.mk 1 6 0 3 8 4) = [(S6.mk 1 0 0 3 2 4, ((1 : ℂ) * (1 : ℂ))), (S6.mk 1 0 0 3 2 4, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_72 : contrib0 f2Exp (S6.mk 1 6 2 3 4 6) = [(S6.mk 1 0 2 3 4 0, ((1 : ℂ) * (1 : ℂ))), (S6.mk 1 0 0 3 2 4, ((1 / 2 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 2 3 4 0, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_73 : contrib0 f2Exp (S6.mk 1 6 4 3 6 2) = [(S6.mk 0 0 1 2 6 1, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 3 0 2 5 0, ((1 / 2 : ℂ) * (1 / 2 : ℂ))), (S6.mk 0 6 1 2 0 1, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 0 1 2 6 1, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 4 3 0 2, ((1 : ℂ) * (1 : ℂ))), (S6.mk 0 3 0 2 5 0, ((1 / 2 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 2 3 4 0, ((1 / 2 : ℂ) * (1 / 2 : ℂ))), (S6.mk 0 6 1 2 0 1, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 4 3 0 2, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_74 : contrib0 f2Exp (S6.mk 1 8 4 5 2 2) = [(S6.mk 0 2 1 4 2 1, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 5 0 4 1 0, ((1 / 2 : ℂ) * (1 / 2 : ℂ))), (S6.mk 0 2 1 4 2 1, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 0 5 0 4 1 0, ((1 / 2 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 2 2 5 0 0, ((1 / 2 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_75 : contrib0 f2Exp (S6.mk 1 9 1 3 3 5) = [(S6.mk 1 0 0 3 2 4, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 0 3 2 4, ((1 / 2 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_76 : contrib0 f2Exp (S6.mk 1 9 3 3 5 1) = [(S6.mk 0 3 0 2 5 0, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 0 3 0 2 5 0, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 2 3 4 0, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 2 3 4 0, ((1 / 2 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_77 : contrib0 f2Exp (S6.mk 1 12 0 3 2 4) = [(S6.mk 1 0 0 3 2 4, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_78 : contrib0 f2Exp (S6.mk 2 0 1 4 0 15) = [(S6.mk 2 0 1 4 0 3, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_79 : contrib0 f2Exp (S6.mk 2 0 5 4 4 7) = [(S6.mk 1 0 2 3 4 0, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 1 0 2 3 4 0, ((1 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_80 : contrib0 f2Exp (S6.mk 2 0 7 4 0 9) = [(S6.mk 0 0 1 2 0 7, ((1 / 2 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 4 3 0 2, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 2 0 1 4 0 3, ((1 : ℂ) * (1 : ℂ))), (S6.mk 1 0 4 3 0 2, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 2 0 1 4 0 3, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_81 : contrib0 f2Exp (S6.mk 2 0 7 4 6 3) = [(S6.mk 0 0 1 2 6 1, ((1 / 2 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 4 3 0 2, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 2 0 1 4 0 3, ((1 : ℂ) * (1 : ℂ))), (S6.mk 1 0 4 3 0 2, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 2 0 1 4 0 3, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_82 : contrib0 f2Exp (S6.mk 2 3 6 4 5 2) = [(S6.mk 0 3 0 2 5 0, ((1 / 2 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 2 3 4 0, ((1 / 2 : ℂ) * (1 / 2 : ℂ))), (S6.mk 1 0 2 3 4 0, ((1 / 2 : ℂ) * (1 / 2 : ℂ)))] := by rfl
lemma contrib0_f2Exp_83 : contrib0 f2Exp (S6.mk 12 0 1 2 0 7) = [(S6.mk 0 0 1 2 0 7, ((1 : ℂ) * (1 : ℂ))), (S6.mk 6 0 1 2 0 1, ((1 : ℂ) * (1 : ℂ))), (S6.mk 6 0 1 2 0 1, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_84 : contrib0 f2Exp (S6.mk 12 0 1 8 0 1) = [(S6.mk 0 0 1 8 0 1, ((1 : ℂ) * (1 : ℂ))), (S6.mk 6 0 1 2 0 1, ((1 : ℂ) * (1 : ℂ))), (S6.mk 6 0 1 2 0 1, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_85 : contrib0 f2Exp (S6.mk 12 0 7 2 0 1) = [(S6.mk 0 0 7 2 0 1, ((1 : ℂ) * (1 : ℂ))), (S6.mk 5 0 4 1 0 0, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 6 0 1 2 0 1, ((1 : ℂ) * (1 : ℂ))), (S6.mk 5 0 4 1 0 0, ((1 / 2 : ℂ) * (1 : ℂ))), (S6.mk 6 0 1 2 0 1, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_86 : contrib0 f2Exp (S6.mk 12 1 2 0 5 2) = [(S6.mk 0 1 2 0 5 2, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_87 : contrib0 f2Exp (S6.mk 12 1 4 0 1 4) = [(S6.mk 0 1 4 0 1 4, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_88 : contrib0 f2Exp (S6.mk 12 1 6 0 3 0) = [(S6.mk 0 1 6 0 3 0, ((1 : ℂ) * (1 : ℂ))), (S6.mk 6 1 0 0 3 0, ((1 : ℂ) * (1 : ℂ))), (S6.mk 6 1 0 0 3 0, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_89 : contrib0 f2Exp (S6.mk 12 4 3 0 0 3) = [(S6.mk 0 4 3 0 0 3, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_90 : contrib0 f2Exp (S6.mk 12 6 1 2 0 1) = [(S6.mk 0 6 1 2 0 1, ((1 : ℂ) * (1 : ℂ))), (S6.mk 6 0 1 2 0 1, ((1 : ℂ) * (1 : ℂ))), (S6.mk 6 0 1 2 0 1, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_91 : contrib0 f2Exp (S6.mk 13 0 2 3 4 0) = [(S6.mk 1 0 2 3 4 0, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_92 : contrib0 f2Exp (S6.mk 13 0 4 3 0 2) = [(S6.mk 1 0 4 3 0 2, ((1 : ℂ) * (1 : ℂ))), (S6.mk 6 0 1 2 0 1, ((1 : ℂ) * (1 / 2 : ℂ))), (S6.mk 6 0 1 2 0 1, ((1 / 2 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_93 : contrib0 f2Exp (S6.mk 13 2 2 5 0 0) = [(S6.mk 1 2 2 5 0 0, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_94 : contrib0 f2Exp (S6.mk 17 0 4 1 0 0) = [(S6.mk 5 0 4 1 0 0, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_95 : contrib0 f2Exp (S6.mk 18 0 1 2 0 1) = [(S6.mk 6 0 1 2 0 1, ((1 : ℂ) * (1 : ℂ)))] := by rfl
lemma contrib0_f2Exp_96 : contrib0 f2Exp (S6.mk 18 1 0 0 3 0) = [(S6.mk 6 1 0 0 3 0, ((1 : ℂ) * (1 : ℂ)))] := by rfl

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

/-! ## Section 7.  The vanishing of the functional on the chart divergence.

Each of the 97 certificate rows is resolved by the generated `rfl` lemmas of
`_pkg_contrib.lean`: those lemmas exhibit, for every row and every multiplier
family, the list of active terms with their slot and multiplicity.  What is left
is rational arithmetic over the slots, and `ring` collects it. -/

lemma psi_chart_j0 (p : AmbientPoly 5) :
    psi (mlsumS hExp * pderiv (1 : Fin 6) p
        - mlsumS (h2Exp 0) * pderiv (0 : Fin 6) p
        + mlsumS (cExp 0) * p) = 0 := by
  simp only [psi_add, psi_sub]
  simp only [psi_mul_pderiv]
  simp only [psi_mul0]
  simp only [rows, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
  simp only [contrib_hExp_1_0, contrib_hExp_1_1, contrib_hExp_1_2, contrib_hExp_1_3, contrib_hExp_1_4, contrib_hExp_1_5, contrib_hExp_1_6, contrib_hExp_1_7, contrib_hExp_1_8, contrib_hExp_1_9, contrib_hExp_1_10, contrib_hExp_1_11, contrib_hExp_1_12, contrib_hExp_1_13, contrib_hExp_1_14, contrib_hExp_1_15, contrib_hExp_1_16, contrib_hExp_1_17, contrib_hExp_1_18, contrib_hExp_1_19, contrib_hExp_1_20, contrib_hExp_1_21, contrib_hExp_1_22, contrib_hExp_1_23, contrib_hExp_1_24, contrib_hExp_1_25, contrib_hExp_1_26, contrib_hExp_1_27, contrib_hExp_1_28, contrib_hExp_1_29, contrib_hExp_1_30, contrib_hExp_1_31, contrib_hExp_1_32, contrib_hExp_1_33, contrib_hExp_1_34, contrib_hExp_1_35, contrib_hExp_1_36, contrib_hExp_1_37, contrib_hExp_1_38, contrib_hExp_1_39, contrib_hExp_1_40, contrib_hExp_1_41, contrib_hExp_1_42, contrib_hExp_1_43, contrib_hExp_1_44, contrib_hExp_1_45, contrib_hExp_1_46, contrib_hExp_1_47, contrib_hExp_1_48, contrib_hExp_1_49, contrib_hExp_1_50, contrib_hExp_1_51, contrib_hExp_1_52, contrib_hExp_1_53, contrib_hExp_1_54, contrib_hExp_1_55, contrib_hExp_1_56, contrib_hExp_1_57, contrib_hExp_1_58, contrib_hExp_1_59, contrib_hExp_1_60, contrib_hExp_1_61, contrib_hExp_1_62, contrib_hExp_1_63, contrib_hExp_1_64, contrib_hExp_1_65, contrib_hExp_1_66, contrib_hExp_1_67, contrib_hExp_1_68, contrib_hExp_1_69, contrib_hExp_1_70, contrib_hExp_1_71, contrib_hExp_1_72, contrib_hExp_1_73, contrib_hExp_1_74, contrib_hExp_1_75, contrib_hExp_1_76, contrib_hExp_1_77, contrib_hExp_1_78, contrib_hExp_1_79, contrib_hExp_1_80, contrib_hExp_1_81, contrib_hExp_1_82, contrib_hExp_1_83, contrib_hExp_1_84, contrib_hExp_1_85, contrib_hExp_1_86, contrib_hExp_1_87, contrib_hExp_1_88, contrib_hExp_1_89, contrib_hExp_1_90, contrib_hExp_1_91, contrib_hExp_1_92, contrib_hExp_1_93, contrib_hExp_1_94, contrib_hExp_1_95, contrib_hExp_1_96, contrib_h2Exp0_0_0, contrib_h2Exp0_0_1, contrib_h2Exp0_0_2, contrib_h2Exp0_0_3, contrib_h2Exp0_0_4, contrib_h2Exp0_0_5, contrib_h2Exp0_0_6, contrib_h2Exp0_0_7, contrib_h2Exp0_0_8, contrib_h2Exp0_0_9, contrib_h2Exp0_0_10, contrib_h2Exp0_0_11, contrib_h2Exp0_0_12, contrib_h2Exp0_0_13, contrib_h2Exp0_0_14, contrib_h2Exp0_0_15, contrib_h2Exp0_0_16, contrib_h2Exp0_0_17, contrib_h2Exp0_0_18, contrib_h2Exp0_0_19, contrib_h2Exp0_0_20, contrib_h2Exp0_0_21, contrib_h2Exp0_0_22, contrib_h2Exp0_0_23, contrib_h2Exp0_0_24, contrib_h2Exp0_0_25, contrib_h2Exp0_0_26, contrib_h2Exp0_0_27, contrib_h2Exp0_0_28, contrib_h2Exp0_0_29, contrib_h2Exp0_0_30, contrib_h2Exp0_0_31, contrib_h2Exp0_0_32, contrib_h2Exp0_0_33, contrib_h2Exp0_0_34, contrib_h2Exp0_0_35, contrib_h2Exp0_0_36, contrib_h2Exp0_0_37, contrib_h2Exp0_0_38, contrib_h2Exp0_0_39, contrib_h2Exp0_0_40, contrib_h2Exp0_0_41, contrib_h2Exp0_0_42, contrib_h2Exp0_0_43, contrib_h2Exp0_0_44, contrib_h2Exp0_0_45, contrib_h2Exp0_0_46, contrib_h2Exp0_0_47, contrib_h2Exp0_0_48, contrib_h2Exp0_0_49, contrib_h2Exp0_0_50, contrib_h2Exp0_0_51, contrib_h2Exp0_0_52, contrib_h2Exp0_0_53, contrib_h2Exp0_0_54, contrib_h2Exp0_0_55, contrib_h2Exp0_0_56, contrib_h2Exp0_0_57, contrib_h2Exp0_0_58, contrib_h2Exp0_0_59, contrib_h2Exp0_0_60, contrib_h2Exp0_0_61, contrib_h2Exp0_0_62, contrib_h2Exp0_0_63, contrib_h2Exp0_0_64, contrib_h2Exp0_0_65, contrib_h2Exp0_0_66, contrib_h2Exp0_0_67, contrib_h2Exp0_0_68, contrib_h2Exp0_0_69, contrib_h2Exp0_0_70, contrib_h2Exp0_0_71, contrib_h2Exp0_0_72, contrib_h2Exp0_0_73, contrib_h2Exp0_0_74, contrib_h2Exp0_0_75, contrib_h2Exp0_0_76, contrib_h2Exp0_0_77, contrib_h2Exp0_0_78, contrib_h2Exp0_0_79, contrib_h2Exp0_0_80, contrib_h2Exp0_0_81, contrib_h2Exp0_0_82, contrib_h2Exp0_0_83, contrib_h2Exp0_0_84, contrib_h2Exp0_0_85, contrib_h2Exp0_0_86, contrib_h2Exp0_0_87, contrib_h2Exp0_0_88, contrib_h2Exp0_0_89, contrib_h2Exp0_0_90, contrib_h2Exp0_0_91, contrib_h2Exp0_0_92, contrib_h2Exp0_0_93, contrib_h2Exp0_0_94, contrib_h2Exp0_0_95, contrib_h2Exp0_0_96, contrib0_cExp0_0, contrib0_cExp0_1, contrib0_cExp0_2, contrib0_cExp0_3, contrib0_cExp0_4, contrib0_cExp0_5, contrib0_cExp0_6, contrib0_cExp0_7, contrib0_cExp0_8, contrib0_cExp0_9, contrib0_cExp0_10, contrib0_cExp0_11, contrib0_cExp0_12, contrib0_cExp0_13, contrib0_cExp0_14, contrib0_cExp0_15, contrib0_cExp0_16, contrib0_cExp0_17, contrib0_cExp0_18, contrib0_cExp0_19, contrib0_cExp0_20, contrib0_cExp0_21, contrib0_cExp0_22, contrib0_cExp0_23, contrib0_cExp0_24, contrib0_cExp0_25, contrib0_cExp0_26, contrib0_cExp0_27, contrib0_cExp0_28, contrib0_cExp0_29, contrib0_cExp0_30, contrib0_cExp0_31, contrib0_cExp0_32, contrib0_cExp0_33, contrib0_cExp0_34, contrib0_cExp0_35, contrib0_cExp0_36, contrib0_cExp0_37, contrib0_cExp0_38, contrib0_cExp0_39, contrib0_cExp0_40, contrib0_cExp0_41, contrib0_cExp0_42, contrib0_cExp0_43, contrib0_cExp0_44, contrib0_cExp0_45, contrib0_cExp0_46, contrib0_cExp0_47, contrib0_cExp0_48, contrib0_cExp0_49, contrib0_cExp0_50, contrib0_cExp0_51, contrib0_cExp0_52, contrib0_cExp0_53, contrib0_cExp0_54, contrib0_cExp0_55, contrib0_cExp0_56, contrib0_cExp0_57, contrib0_cExp0_58, contrib0_cExp0_59, contrib0_cExp0_60, contrib0_cExp0_61, contrib0_cExp0_62, contrib0_cExp0_63, contrib0_cExp0_64, contrib0_cExp0_65, contrib0_cExp0_66, contrib0_cExp0_67, contrib0_cExp0_68, contrib0_cExp0_69, contrib0_cExp0_70, contrib0_cExp0_71, contrib0_cExp0_72, contrib0_cExp0_73, contrib0_cExp0_74, contrib0_cExp0_75, contrib0_cExp0_76, contrib0_cExp0_77, contrib0_cExp0_78, contrib0_cExp0_79, contrib0_cExp0_80, contrib0_cExp0_81, contrib0_cExp0_82, contrib0_cExp0_83, contrib0_cExp0_84, contrib0_cExp0_85, contrib0_cExp0_86, contrib0_cExp0_87, contrib0_cExp0_88, contrib0_cExp0_89, contrib0_cExp0_90, contrib0_cExp0_91, contrib0_cExp0_92, contrib0_cExp0_93, contrib0_cExp0_94, contrib0_cExp0_95, contrib0_cExp0_96]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
  ring

lemma psi_chart_j1 (p : AmbientPoly 5) :
    psi (mlsumS hExp * pderiv (2 : Fin 6) p
        - mlsumS (h2Exp 1) * pderiv (0 : Fin 6) p
        + mlsumS (cExp 1) * p) = 0 := by
  simp only [psi_add, psi_sub]
  simp only [psi_mul_pderiv]
  simp only [psi_mul0]
  simp only [rows, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
  simp only [contrib_hExp_2_0, contrib_hExp_2_1, contrib_hExp_2_2, contrib_hExp_2_3, contrib_hExp_2_4, contrib_hExp_2_5, contrib_hExp_2_6, contrib_hExp_2_7, contrib_hExp_2_8, contrib_hExp_2_9, contrib_hExp_2_10, contrib_hExp_2_11, contrib_hExp_2_12, contrib_hExp_2_13, contrib_hExp_2_14, contrib_hExp_2_15, contrib_hExp_2_16, contrib_hExp_2_17, contrib_hExp_2_18, contrib_hExp_2_19, contrib_hExp_2_20, contrib_hExp_2_21, contrib_hExp_2_22, contrib_hExp_2_23, contrib_hExp_2_24, contrib_hExp_2_25, contrib_hExp_2_26, contrib_hExp_2_27, contrib_hExp_2_28, contrib_hExp_2_29, contrib_hExp_2_30, contrib_hExp_2_31, contrib_hExp_2_32, contrib_hExp_2_33, contrib_hExp_2_34, contrib_hExp_2_35, contrib_hExp_2_36, contrib_hExp_2_37, contrib_hExp_2_38, contrib_hExp_2_39, contrib_hExp_2_40, contrib_hExp_2_41, contrib_hExp_2_42, contrib_hExp_2_43, contrib_hExp_2_44, contrib_hExp_2_45, contrib_hExp_2_46, contrib_hExp_2_47, contrib_hExp_2_48, contrib_hExp_2_49, contrib_hExp_2_50, contrib_hExp_2_51, contrib_hExp_2_52, contrib_hExp_2_53, contrib_hExp_2_54, contrib_hExp_2_55, contrib_hExp_2_56, contrib_hExp_2_57, contrib_hExp_2_58, contrib_hExp_2_59, contrib_hExp_2_60, contrib_hExp_2_61, contrib_hExp_2_62, contrib_hExp_2_63, contrib_hExp_2_64, contrib_hExp_2_65, contrib_hExp_2_66, contrib_hExp_2_67, contrib_hExp_2_68, contrib_hExp_2_69, contrib_hExp_2_70, contrib_hExp_2_71, contrib_hExp_2_72, contrib_hExp_2_73, contrib_hExp_2_74, contrib_hExp_2_75, contrib_hExp_2_76, contrib_hExp_2_77, contrib_hExp_2_78, contrib_hExp_2_79, contrib_hExp_2_80, contrib_hExp_2_81, contrib_hExp_2_82, contrib_hExp_2_83, contrib_hExp_2_84, contrib_hExp_2_85, contrib_hExp_2_86, contrib_hExp_2_87, contrib_hExp_2_88, contrib_hExp_2_89, contrib_hExp_2_90, contrib_hExp_2_91, contrib_hExp_2_92, contrib_hExp_2_93, contrib_hExp_2_94, contrib_hExp_2_95, contrib_hExp_2_96, contrib_h2Exp1_0_0, contrib_h2Exp1_0_1, contrib_h2Exp1_0_2, contrib_h2Exp1_0_3, contrib_h2Exp1_0_4, contrib_h2Exp1_0_5, contrib_h2Exp1_0_6, contrib_h2Exp1_0_7, contrib_h2Exp1_0_8, contrib_h2Exp1_0_9, contrib_h2Exp1_0_10, contrib_h2Exp1_0_11, contrib_h2Exp1_0_12, contrib_h2Exp1_0_13, contrib_h2Exp1_0_14, contrib_h2Exp1_0_15, contrib_h2Exp1_0_16, contrib_h2Exp1_0_17, contrib_h2Exp1_0_18, contrib_h2Exp1_0_19, contrib_h2Exp1_0_20, contrib_h2Exp1_0_21, contrib_h2Exp1_0_22, contrib_h2Exp1_0_23, contrib_h2Exp1_0_24, contrib_h2Exp1_0_25, contrib_h2Exp1_0_26, contrib_h2Exp1_0_27, contrib_h2Exp1_0_28, contrib_h2Exp1_0_29, contrib_h2Exp1_0_30, contrib_h2Exp1_0_31, contrib_h2Exp1_0_32, contrib_h2Exp1_0_33, contrib_h2Exp1_0_34, contrib_h2Exp1_0_35, contrib_h2Exp1_0_36, contrib_h2Exp1_0_37, contrib_h2Exp1_0_38, contrib_h2Exp1_0_39, contrib_h2Exp1_0_40, contrib_h2Exp1_0_41, contrib_h2Exp1_0_42, contrib_h2Exp1_0_43, contrib_h2Exp1_0_44, contrib_h2Exp1_0_45, contrib_h2Exp1_0_46, contrib_h2Exp1_0_47, contrib_h2Exp1_0_48, contrib_h2Exp1_0_49, contrib_h2Exp1_0_50, contrib_h2Exp1_0_51, contrib_h2Exp1_0_52, contrib_h2Exp1_0_53, contrib_h2Exp1_0_54, contrib_h2Exp1_0_55, contrib_h2Exp1_0_56, contrib_h2Exp1_0_57, contrib_h2Exp1_0_58, contrib_h2Exp1_0_59, contrib_h2Exp1_0_60, contrib_h2Exp1_0_61, contrib_h2Exp1_0_62, contrib_h2Exp1_0_63, contrib_h2Exp1_0_64, contrib_h2Exp1_0_65, contrib_h2Exp1_0_66, contrib_h2Exp1_0_67, contrib_h2Exp1_0_68, contrib_h2Exp1_0_69, contrib_h2Exp1_0_70, contrib_h2Exp1_0_71, contrib_h2Exp1_0_72, contrib_h2Exp1_0_73, contrib_h2Exp1_0_74, contrib_h2Exp1_0_75, contrib_h2Exp1_0_76, contrib_h2Exp1_0_77, contrib_h2Exp1_0_78, contrib_h2Exp1_0_79, contrib_h2Exp1_0_80, contrib_h2Exp1_0_81, contrib_h2Exp1_0_82, contrib_h2Exp1_0_83, contrib_h2Exp1_0_84, contrib_h2Exp1_0_85, contrib_h2Exp1_0_86, contrib_h2Exp1_0_87, contrib_h2Exp1_0_88, contrib_h2Exp1_0_89, contrib_h2Exp1_0_90, contrib_h2Exp1_0_91, contrib_h2Exp1_0_92, contrib_h2Exp1_0_93, contrib_h2Exp1_0_94, contrib_h2Exp1_0_95, contrib_h2Exp1_0_96, contrib0_cExp1_0, contrib0_cExp1_1, contrib0_cExp1_2, contrib0_cExp1_3, contrib0_cExp1_4, contrib0_cExp1_5, contrib0_cExp1_6, contrib0_cExp1_7, contrib0_cExp1_8, contrib0_cExp1_9, contrib0_cExp1_10, contrib0_cExp1_11, contrib0_cExp1_12, contrib0_cExp1_13, contrib0_cExp1_14, contrib0_cExp1_15, contrib0_cExp1_16, contrib0_cExp1_17, contrib0_cExp1_18, contrib0_cExp1_19, contrib0_cExp1_20, contrib0_cExp1_21, contrib0_cExp1_22, contrib0_cExp1_23, contrib0_cExp1_24, contrib0_cExp1_25, contrib0_cExp1_26, contrib0_cExp1_27, contrib0_cExp1_28, contrib0_cExp1_29, contrib0_cExp1_30, contrib0_cExp1_31, contrib0_cExp1_32, contrib0_cExp1_33, contrib0_cExp1_34, contrib0_cExp1_35, contrib0_cExp1_36, contrib0_cExp1_37, contrib0_cExp1_38, contrib0_cExp1_39, contrib0_cExp1_40, contrib0_cExp1_41, contrib0_cExp1_42, contrib0_cExp1_43, contrib0_cExp1_44, contrib0_cExp1_45, contrib0_cExp1_46, contrib0_cExp1_47, contrib0_cExp1_48, contrib0_cExp1_49, contrib0_cExp1_50, contrib0_cExp1_51, contrib0_cExp1_52, contrib0_cExp1_53, contrib0_cExp1_54, contrib0_cExp1_55, contrib0_cExp1_56, contrib0_cExp1_57, contrib0_cExp1_58, contrib0_cExp1_59, contrib0_cExp1_60, contrib0_cExp1_61, contrib0_cExp1_62, contrib0_cExp1_63, contrib0_cExp1_64, contrib0_cExp1_65, contrib0_cExp1_66, contrib0_cExp1_67, contrib0_cExp1_68, contrib0_cExp1_69, contrib0_cExp1_70, contrib0_cExp1_71, contrib0_cExp1_72, contrib0_cExp1_73, contrib0_cExp1_74, contrib0_cExp1_75, contrib0_cExp1_76, contrib0_cExp1_77, contrib0_cExp1_78, contrib0_cExp1_79, contrib0_cExp1_80, contrib0_cExp1_81, contrib0_cExp1_82, contrib0_cExp1_83, contrib0_cExp1_84, contrib0_cExp1_85, contrib0_cExp1_86, contrib0_cExp1_87, contrib0_cExp1_88, contrib0_cExp1_89, contrib0_cExp1_90, contrib0_cExp1_91, contrib0_cExp1_92, contrib0_cExp1_93, contrib0_cExp1_94, contrib0_cExp1_95, contrib0_cExp1_96]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
  ring

lemma psi_chart_j2 (p : AmbientPoly 5) :
    psi (mlsumS hExp * pderiv (3 : Fin 6) p
        - mlsumS (h2Exp 2) * pderiv (0 : Fin 6) p
        + mlsumS (cExp 2) * p) = 0 := by
  simp only [psi_add, psi_sub]
  simp only [psi_mul_pderiv]
  simp only [psi_mul0]
  simp only [rows, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
  simp only [contrib_hExp_3_0, contrib_hExp_3_1, contrib_hExp_3_2, contrib_hExp_3_3, contrib_hExp_3_4, contrib_hExp_3_5, contrib_hExp_3_6, contrib_hExp_3_7, contrib_hExp_3_8, contrib_hExp_3_9, contrib_hExp_3_10, contrib_hExp_3_11, contrib_hExp_3_12, contrib_hExp_3_13, contrib_hExp_3_14, contrib_hExp_3_15, contrib_hExp_3_16, contrib_hExp_3_17, contrib_hExp_3_18, contrib_hExp_3_19, contrib_hExp_3_20, contrib_hExp_3_21, contrib_hExp_3_22, contrib_hExp_3_23, contrib_hExp_3_24, contrib_hExp_3_25, contrib_hExp_3_26, contrib_hExp_3_27, contrib_hExp_3_28, contrib_hExp_3_29, contrib_hExp_3_30, contrib_hExp_3_31, contrib_hExp_3_32, contrib_hExp_3_33, contrib_hExp_3_34, contrib_hExp_3_35, contrib_hExp_3_36, contrib_hExp_3_37, contrib_hExp_3_38, contrib_hExp_3_39, contrib_hExp_3_40, contrib_hExp_3_41, contrib_hExp_3_42, contrib_hExp_3_43, contrib_hExp_3_44, contrib_hExp_3_45, contrib_hExp_3_46, contrib_hExp_3_47, contrib_hExp_3_48, contrib_hExp_3_49, contrib_hExp_3_50, contrib_hExp_3_51, contrib_hExp_3_52, contrib_hExp_3_53, contrib_hExp_3_54, contrib_hExp_3_55, contrib_hExp_3_56, contrib_hExp_3_57, contrib_hExp_3_58, contrib_hExp_3_59, contrib_hExp_3_60, contrib_hExp_3_61, contrib_hExp_3_62, contrib_hExp_3_63, contrib_hExp_3_64, contrib_hExp_3_65, contrib_hExp_3_66, contrib_hExp_3_67, contrib_hExp_3_68, contrib_hExp_3_69, contrib_hExp_3_70, contrib_hExp_3_71, contrib_hExp_3_72, contrib_hExp_3_73, contrib_hExp_3_74, contrib_hExp_3_75, contrib_hExp_3_76, contrib_hExp_3_77, contrib_hExp_3_78, contrib_hExp_3_79, contrib_hExp_3_80, contrib_hExp_3_81, contrib_hExp_3_82, contrib_hExp_3_83, contrib_hExp_3_84, contrib_hExp_3_85, contrib_hExp_3_86, contrib_hExp_3_87, contrib_hExp_3_88, contrib_hExp_3_89, contrib_hExp_3_90, contrib_hExp_3_91, contrib_hExp_3_92, contrib_hExp_3_93, contrib_hExp_3_94, contrib_hExp_3_95, contrib_hExp_3_96, contrib_h2Exp2_0_0, contrib_h2Exp2_0_1, contrib_h2Exp2_0_2, contrib_h2Exp2_0_3, contrib_h2Exp2_0_4, contrib_h2Exp2_0_5, contrib_h2Exp2_0_6, contrib_h2Exp2_0_7, contrib_h2Exp2_0_8, contrib_h2Exp2_0_9, contrib_h2Exp2_0_10, contrib_h2Exp2_0_11, contrib_h2Exp2_0_12, contrib_h2Exp2_0_13, contrib_h2Exp2_0_14, contrib_h2Exp2_0_15, contrib_h2Exp2_0_16, contrib_h2Exp2_0_17, contrib_h2Exp2_0_18, contrib_h2Exp2_0_19, contrib_h2Exp2_0_20, contrib_h2Exp2_0_21, contrib_h2Exp2_0_22, contrib_h2Exp2_0_23, contrib_h2Exp2_0_24, contrib_h2Exp2_0_25, contrib_h2Exp2_0_26, contrib_h2Exp2_0_27, contrib_h2Exp2_0_28, contrib_h2Exp2_0_29, contrib_h2Exp2_0_30, contrib_h2Exp2_0_31, contrib_h2Exp2_0_32, contrib_h2Exp2_0_33, contrib_h2Exp2_0_34, contrib_h2Exp2_0_35, contrib_h2Exp2_0_36, contrib_h2Exp2_0_37, contrib_h2Exp2_0_38, contrib_h2Exp2_0_39, contrib_h2Exp2_0_40, contrib_h2Exp2_0_41, contrib_h2Exp2_0_42, contrib_h2Exp2_0_43, contrib_h2Exp2_0_44, contrib_h2Exp2_0_45, contrib_h2Exp2_0_46, contrib_h2Exp2_0_47, contrib_h2Exp2_0_48, contrib_h2Exp2_0_49, contrib_h2Exp2_0_50, contrib_h2Exp2_0_51, contrib_h2Exp2_0_52, contrib_h2Exp2_0_53, contrib_h2Exp2_0_54, contrib_h2Exp2_0_55, contrib_h2Exp2_0_56, contrib_h2Exp2_0_57, contrib_h2Exp2_0_58, contrib_h2Exp2_0_59, contrib_h2Exp2_0_60, contrib_h2Exp2_0_61, contrib_h2Exp2_0_62, contrib_h2Exp2_0_63, contrib_h2Exp2_0_64, contrib_h2Exp2_0_65, contrib_h2Exp2_0_66, contrib_h2Exp2_0_67, contrib_h2Exp2_0_68, contrib_h2Exp2_0_69, contrib_h2Exp2_0_70, contrib_h2Exp2_0_71, contrib_h2Exp2_0_72, contrib_h2Exp2_0_73, contrib_h2Exp2_0_74, contrib_h2Exp2_0_75, contrib_h2Exp2_0_76, contrib_h2Exp2_0_77, contrib_h2Exp2_0_78, contrib_h2Exp2_0_79, contrib_h2Exp2_0_80, contrib_h2Exp2_0_81, contrib_h2Exp2_0_82, contrib_h2Exp2_0_83, contrib_h2Exp2_0_84, contrib_h2Exp2_0_85, contrib_h2Exp2_0_86, contrib_h2Exp2_0_87, contrib_h2Exp2_0_88, contrib_h2Exp2_0_89, contrib_h2Exp2_0_90, contrib_h2Exp2_0_91, contrib_h2Exp2_0_92, contrib_h2Exp2_0_93, contrib_h2Exp2_0_94, contrib_h2Exp2_0_95, contrib_h2Exp2_0_96, contrib0_cExp2_0, contrib0_cExp2_1, contrib0_cExp2_2, contrib0_cExp2_3, contrib0_cExp2_4, contrib0_cExp2_5, contrib0_cExp2_6, contrib0_cExp2_7, contrib0_cExp2_8, contrib0_cExp2_9, contrib0_cExp2_10, contrib0_cExp2_11, contrib0_cExp2_12, contrib0_cExp2_13, contrib0_cExp2_14, contrib0_cExp2_15, contrib0_cExp2_16, contrib0_cExp2_17, contrib0_cExp2_18, contrib0_cExp2_19, contrib0_cExp2_20, contrib0_cExp2_21, contrib0_cExp2_22, contrib0_cExp2_23, contrib0_cExp2_24, contrib0_cExp2_25, contrib0_cExp2_26, contrib0_cExp2_27, contrib0_cExp2_28, contrib0_cExp2_29, contrib0_cExp2_30, contrib0_cExp2_31, contrib0_cExp2_32, contrib0_cExp2_33, contrib0_cExp2_34, contrib0_cExp2_35, contrib0_cExp2_36, contrib0_cExp2_37, contrib0_cExp2_38, contrib0_cExp2_39, contrib0_cExp2_40, contrib0_cExp2_41, contrib0_cExp2_42, contrib0_cExp2_43, contrib0_cExp2_44, contrib0_cExp2_45, contrib0_cExp2_46, contrib0_cExp2_47, contrib0_cExp2_48, contrib0_cExp2_49, contrib0_cExp2_50, contrib0_cExp2_51, contrib0_cExp2_52, contrib0_cExp2_53, contrib0_cExp2_54, contrib0_cExp2_55, contrib0_cExp2_56, contrib0_cExp2_57, contrib0_cExp2_58, contrib0_cExp2_59, contrib0_cExp2_60, contrib0_cExp2_61, contrib0_cExp2_62, contrib0_cExp2_63, contrib0_cExp2_64, contrib0_cExp2_65, contrib0_cExp2_66, contrib0_cExp2_67, contrib0_cExp2_68, contrib0_cExp2_69, contrib0_cExp2_70, contrib0_cExp2_71, contrib0_cExp2_72, contrib0_cExp2_73, contrib0_cExp2_74, contrib0_cExp2_75, contrib0_cExp2_76, contrib0_cExp2_77, contrib0_cExp2_78, contrib0_cExp2_79, contrib0_cExp2_80, contrib0_cExp2_81, contrib0_cExp2_82, contrib0_cExp2_83, contrib0_cExp2_84, contrib0_cExp2_85, contrib0_cExp2_86, contrib0_cExp2_87, contrib0_cExp2_88, contrib0_cExp2_89, contrib0_cExp2_90, contrib0_cExp2_91, contrib0_cExp2_92, contrib0_cExp2_93, contrib0_cExp2_94, contrib0_cExp2_95, contrib0_cExp2_96]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
  ring

lemma psi_chart_j3 (p : AmbientPoly 5) :
    psi (mlsumS hExp * pderiv (4 : Fin 6) p
        - mlsumS (h2Exp 3) * pderiv (0 : Fin 6) p
        + mlsumS (cExp 3) * p) = 0 := by
  simp only [psi_add, psi_sub]
  simp only [psi_mul_pderiv]
  simp only [psi_mul0]
  simp only [rows, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
  simp only [contrib_hExp_4_0, contrib_hExp_4_1, contrib_hExp_4_2, contrib_hExp_4_3, contrib_hExp_4_4, contrib_hExp_4_5, contrib_hExp_4_6, contrib_hExp_4_7, contrib_hExp_4_8, contrib_hExp_4_9, contrib_hExp_4_10, contrib_hExp_4_11, contrib_hExp_4_12, contrib_hExp_4_13, contrib_hExp_4_14, contrib_hExp_4_15, contrib_hExp_4_16, contrib_hExp_4_17, contrib_hExp_4_18, contrib_hExp_4_19, contrib_hExp_4_20, contrib_hExp_4_21, contrib_hExp_4_22, contrib_hExp_4_23, contrib_hExp_4_24, contrib_hExp_4_25, contrib_hExp_4_26, contrib_hExp_4_27, contrib_hExp_4_28, contrib_hExp_4_29, contrib_hExp_4_30, contrib_hExp_4_31, contrib_hExp_4_32, contrib_hExp_4_33, contrib_hExp_4_34, contrib_hExp_4_35, contrib_hExp_4_36, contrib_hExp_4_37, contrib_hExp_4_38, contrib_hExp_4_39, contrib_hExp_4_40, contrib_hExp_4_41, contrib_hExp_4_42, contrib_hExp_4_43, contrib_hExp_4_44, contrib_hExp_4_45, contrib_hExp_4_46, contrib_hExp_4_47, contrib_hExp_4_48, contrib_hExp_4_49, contrib_hExp_4_50, contrib_hExp_4_51, contrib_hExp_4_52, contrib_hExp_4_53, contrib_hExp_4_54, contrib_hExp_4_55, contrib_hExp_4_56, contrib_hExp_4_57, contrib_hExp_4_58, contrib_hExp_4_59, contrib_hExp_4_60, contrib_hExp_4_61, contrib_hExp_4_62, contrib_hExp_4_63, contrib_hExp_4_64, contrib_hExp_4_65, contrib_hExp_4_66, contrib_hExp_4_67, contrib_hExp_4_68, contrib_hExp_4_69, contrib_hExp_4_70, contrib_hExp_4_71, contrib_hExp_4_72, contrib_hExp_4_73, contrib_hExp_4_74, contrib_hExp_4_75, contrib_hExp_4_76, contrib_hExp_4_77, contrib_hExp_4_78, contrib_hExp_4_79, contrib_hExp_4_80, contrib_hExp_4_81, contrib_hExp_4_82, contrib_hExp_4_83, contrib_hExp_4_84, contrib_hExp_4_85, contrib_hExp_4_86, contrib_hExp_4_87, contrib_hExp_4_88, contrib_hExp_4_89, contrib_hExp_4_90, contrib_hExp_4_91, contrib_hExp_4_92, contrib_hExp_4_93, contrib_hExp_4_94, contrib_hExp_4_95, contrib_hExp_4_96, contrib_h2Exp3_0_0, contrib_h2Exp3_0_1, contrib_h2Exp3_0_2, contrib_h2Exp3_0_3, contrib_h2Exp3_0_4, contrib_h2Exp3_0_5, contrib_h2Exp3_0_6, contrib_h2Exp3_0_7, contrib_h2Exp3_0_8, contrib_h2Exp3_0_9, contrib_h2Exp3_0_10, contrib_h2Exp3_0_11, contrib_h2Exp3_0_12, contrib_h2Exp3_0_13, contrib_h2Exp3_0_14, contrib_h2Exp3_0_15, contrib_h2Exp3_0_16, contrib_h2Exp3_0_17, contrib_h2Exp3_0_18, contrib_h2Exp3_0_19, contrib_h2Exp3_0_20, contrib_h2Exp3_0_21, contrib_h2Exp3_0_22, contrib_h2Exp3_0_23, contrib_h2Exp3_0_24, contrib_h2Exp3_0_25, contrib_h2Exp3_0_26, contrib_h2Exp3_0_27, contrib_h2Exp3_0_28, contrib_h2Exp3_0_29, contrib_h2Exp3_0_30, contrib_h2Exp3_0_31, contrib_h2Exp3_0_32, contrib_h2Exp3_0_33, contrib_h2Exp3_0_34, contrib_h2Exp3_0_35, contrib_h2Exp3_0_36, contrib_h2Exp3_0_37, contrib_h2Exp3_0_38, contrib_h2Exp3_0_39, contrib_h2Exp3_0_40, contrib_h2Exp3_0_41, contrib_h2Exp3_0_42, contrib_h2Exp3_0_43, contrib_h2Exp3_0_44, contrib_h2Exp3_0_45, contrib_h2Exp3_0_46, contrib_h2Exp3_0_47, contrib_h2Exp3_0_48, contrib_h2Exp3_0_49, contrib_h2Exp3_0_50, contrib_h2Exp3_0_51, contrib_h2Exp3_0_52, contrib_h2Exp3_0_53, contrib_h2Exp3_0_54, contrib_h2Exp3_0_55, contrib_h2Exp3_0_56, contrib_h2Exp3_0_57, contrib_h2Exp3_0_58, contrib_h2Exp3_0_59, contrib_h2Exp3_0_60, contrib_h2Exp3_0_61, contrib_h2Exp3_0_62, contrib_h2Exp3_0_63, contrib_h2Exp3_0_64, contrib_h2Exp3_0_65, contrib_h2Exp3_0_66, contrib_h2Exp3_0_67, contrib_h2Exp3_0_68, contrib_h2Exp3_0_69, contrib_h2Exp3_0_70, contrib_h2Exp3_0_71, contrib_h2Exp3_0_72, contrib_h2Exp3_0_73, contrib_h2Exp3_0_74, contrib_h2Exp3_0_75, contrib_h2Exp3_0_76, contrib_h2Exp3_0_77, contrib_h2Exp3_0_78, contrib_h2Exp3_0_79, contrib_h2Exp3_0_80, contrib_h2Exp3_0_81, contrib_h2Exp3_0_82, contrib_h2Exp3_0_83, contrib_h2Exp3_0_84, contrib_h2Exp3_0_85, contrib_h2Exp3_0_86, contrib_h2Exp3_0_87, contrib_h2Exp3_0_88, contrib_h2Exp3_0_89, contrib_h2Exp3_0_90, contrib_h2Exp3_0_91, contrib_h2Exp3_0_92, contrib_h2Exp3_0_93, contrib_h2Exp3_0_94, contrib_h2Exp3_0_95, contrib_h2Exp3_0_96, contrib0_cExp3_0, contrib0_cExp3_1, contrib0_cExp3_2, contrib0_cExp3_3, contrib0_cExp3_4, contrib0_cExp3_5, contrib0_cExp3_6, contrib0_cExp3_7, contrib0_cExp3_8, contrib0_cExp3_9, contrib0_cExp3_10, contrib0_cExp3_11, contrib0_cExp3_12, contrib0_cExp3_13, contrib0_cExp3_14, contrib0_cExp3_15, contrib0_cExp3_16, contrib0_cExp3_17, contrib0_cExp3_18, contrib0_cExp3_19, contrib0_cExp3_20, contrib0_cExp3_21, contrib0_cExp3_22, contrib0_cExp3_23, contrib0_cExp3_24, contrib0_cExp3_25, contrib0_cExp3_26, contrib0_cExp3_27, contrib0_cExp3_28, contrib0_cExp3_29, contrib0_cExp3_30, contrib0_cExp3_31, contrib0_cExp3_32, contrib0_cExp3_33, contrib0_cExp3_34, contrib0_cExp3_35, contrib0_cExp3_36, contrib0_cExp3_37, contrib0_cExp3_38, contrib0_cExp3_39, contrib0_cExp3_40, contrib0_cExp3_41, contrib0_cExp3_42, contrib0_cExp3_43, contrib0_cExp3_44, contrib0_cExp3_45, contrib0_cExp3_46, contrib0_cExp3_47, contrib0_cExp3_48, contrib0_cExp3_49, contrib0_cExp3_50, contrib0_cExp3_51, contrib0_cExp3_52, contrib0_cExp3_53, contrib0_cExp3_54, contrib0_cExp3_55, contrib0_cExp3_56, contrib0_cExp3_57, contrib0_cExp3_58, contrib0_cExp3_59, contrib0_cExp3_60, contrib0_cExp3_61, contrib0_cExp3_62, contrib0_cExp3_63, contrib0_cExp3_64, contrib0_cExp3_65, contrib0_cExp3_66, contrib0_cExp3_67, contrib0_cExp3_68, contrib0_cExp3_69, contrib0_cExp3_70, contrib0_cExp3_71, contrib0_cExp3_72, contrib0_cExp3_73, contrib0_cExp3_74, contrib0_cExp3_75, contrib0_cExp3_76, contrib0_cExp3_77, contrib0_cExp3_78, contrib0_cExp3_79, contrib0_cExp3_80, contrib0_cExp3_81, contrib0_cExp3_82, contrib0_cExp3_83, contrib0_cExp3_84, contrib0_cExp3_85, contrib0_cExp3_86, contrib0_cExp3_87, contrib0_cExp3_88, contrib0_cExp3_89, contrib0_cExp3_90, contrib0_cExp3_91, contrib0_cExp3_92, contrib0_cExp3_93, contrib0_cExp3_94, contrib0_cExp3_95, contrib0_cExp3_96]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
  ring

lemma psi_chart_j4 (p : AmbientPoly 5) :
    psi (mlsumS hExp * pderiv (5 : Fin 6) p
        - mlsumS (h2Exp 4) * pderiv (0 : Fin 6) p
        + mlsumS (cExp 4) * p) = 0 := by
  simp only [psi_add, psi_sub]
  simp only [psi_mul_pderiv]
  simp only [psi_mul0]
  simp only [rows, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
  simp only [contrib_hExp_5_0, contrib_hExp_5_1, contrib_hExp_5_2, contrib_hExp_5_3, contrib_hExp_5_4, contrib_hExp_5_5, contrib_hExp_5_6, contrib_hExp_5_7, contrib_hExp_5_8, contrib_hExp_5_9, contrib_hExp_5_10, contrib_hExp_5_11, contrib_hExp_5_12, contrib_hExp_5_13, contrib_hExp_5_14, contrib_hExp_5_15, contrib_hExp_5_16, contrib_hExp_5_17, contrib_hExp_5_18, contrib_hExp_5_19, contrib_hExp_5_20, contrib_hExp_5_21, contrib_hExp_5_22, contrib_hExp_5_23, contrib_hExp_5_24, contrib_hExp_5_25, contrib_hExp_5_26, contrib_hExp_5_27, contrib_hExp_5_28, contrib_hExp_5_29, contrib_hExp_5_30, contrib_hExp_5_31, contrib_hExp_5_32, contrib_hExp_5_33, contrib_hExp_5_34, contrib_hExp_5_35, contrib_hExp_5_36, contrib_hExp_5_37, contrib_hExp_5_38, contrib_hExp_5_39, contrib_hExp_5_40, contrib_hExp_5_41, contrib_hExp_5_42, contrib_hExp_5_43, contrib_hExp_5_44, contrib_hExp_5_45, contrib_hExp_5_46, contrib_hExp_5_47, contrib_hExp_5_48, contrib_hExp_5_49, contrib_hExp_5_50, contrib_hExp_5_51, contrib_hExp_5_52, contrib_hExp_5_53, contrib_hExp_5_54, contrib_hExp_5_55, contrib_hExp_5_56, contrib_hExp_5_57, contrib_hExp_5_58, contrib_hExp_5_59, contrib_hExp_5_60, contrib_hExp_5_61, contrib_hExp_5_62, contrib_hExp_5_63, contrib_hExp_5_64, contrib_hExp_5_65, contrib_hExp_5_66, contrib_hExp_5_67, contrib_hExp_5_68, contrib_hExp_5_69, contrib_hExp_5_70, contrib_hExp_5_71, contrib_hExp_5_72, contrib_hExp_5_73, contrib_hExp_5_74, contrib_hExp_5_75, contrib_hExp_5_76, contrib_hExp_5_77, contrib_hExp_5_78, contrib_hExp_5_79, contrib_hExp_5_80, contrib_hExp_5_81, contrib_hExp_5_82, contrib_hExp_5_83, contrib_hExp_5_84, contrib_hExp_5_85, contrib_hExp_5_86, contrib_hExp_5_87, contrib_hExp_5_88, contrib_hExp_5_89, contrib_hExp_5_90, contrib_hExp_5_91, contrib_hExp_5_92, contrib_hExp_5_93, contrib_hExp_5_94, contrib_hExp_5_95, contrib_hExp_5_96, contrib_h2Exp4_0_0, contrib_h2Exp4_0_1, contrib_h2Exp4_0_2, contrib_h2Exp4_0_3, contrib_h2Exp4_0_4, contrib_h2Exp4_0_5, contrib_h2Exp4_0_6, contrib_h2Exp4_0_7, contrib_h2Exp4_0_8, contrib_h2Exp4_0_9, contrib_h2Exp4_0_10, contrib_h2Exp4_0_11, contrib_h2Exp4_0_12, contrib_h2Exp4_0_13, contrib_h2Exp4_0_14, contrib_h2Exp4_0_15, contrib_h2Exp4_0_16, contrib_h2Exp4_0_17, contrib_h2Exp4_0_18, contrib_h2Exp4_0_19, contrib_h2Exp4_0_20, contrib_h2Exp4_0_21, contrib_h2Exp4_0_22, contrib_h2Exp4_0_23, contrib_h2Exp4_0_24, contrib_h2Exp4_0_25, contrib_h2Exp4_0_26, contrib_h2Exp4_0_27, contrib_h2Exp4_0_28, contrib_h2Exp4_0_29, contrib_h2Exp4_0_30, contrib_h2Exp4_0_31, contrib_h2Exp4_0_32, contrib_h2Exp4_0_33, contrib_h2Exp4_0_34, contrib_h2Exp4_0_35, contrib_h2Exp4_0_36, contrib_h2Exp4_0_37, contrib_h2Exp4_0_38, contrib_h2Exp4_0_39, contrib_h2Exp4_0_40, contrib_h2Exp4_0_41, contrib_h2Exp4_0_42, contrib_h2Exp4_0_43, contrib_h2Exp4_0_44, contrib_h2Exp4_0_45, contrib_h2Exp4_0_46, contrib_h2Exp4_0_47, contrib_h2Exp4_0_48, contrib_h2Exp4_0_49, contrib_h2Exp4_0_50, contrib_h2Exp4_0_51, contrib_h2Exp4_0_52, contrib_h2Exp4_0_53, contrib_h2Exp4_0_54, contrib_h2Exp4_0_55, contrib_h2Exp4_0_56, contrib_h2Exp4_0_57, contrib_h2Exp4_0_58, contrib_h2Exp4_0_59, contrib_h2Exp4_0_60, contrib_h2Exp4_0_61, contrib_h2Exp4_0_62, contrib_h2Exp4_0_63, contrib_h2Exp4_0_64, contrib_h2Exp4_0_65, contrib_h2Exp4_0_66, contrib_h2Exp4_0_67, contrib_h2Exp4_0_68, contrib_h2Exp4_0_69, contrib_h2Exp4_0_70, contrib_h2Exp4_0_71, contrib_h2Exp4_0_72, contrib_h2Exp4_0_73, contrib_h2Exp4_0_74, contrib_h2Exp4_0_75, contrib_h2Exp4_0_76, contrib_h2Exp4_0_77, contrib_h2Exp4_0_78, contrib_h2Exp4_0_79, contrib_h2Exp4_0_80, contrib_h2Exp4_0_81, contrib_h2Exp4_0_82, contrib_h2Exp4_0_83, contrib_h2Exp4_0_84, contrib_h2Exp4_0_85, contrib_h2Exp4_0_86, contrib_h2Exp4_0_87, contrib_h2Exp4_0_88, contrib_h2Exp4_0_89, contrib_h2Exp4_0_90, contrib_h2Exp4_0_91, contrib_h2Exp4_0_92, contrib_h2Exp4_0_93, contrib_h2Exp4_0_94, contrib_h2Exp4_0_95, contrib_h2Exp4_0_96, contrib0_cExp4_0, contrib0_cExp4_1, contrib0_cExp4_2, contrib0_cExp4_3, contrib0_cExp4_4, contrib0_cExp4_5, contrib0_cExp4_6, contrib0_cExp4_7, contrib0_cExp4_8, contrib0_cExp4_9, contrib0_cExp4_10, contrib0_cExp4_11, contrib0_cExp4_12, contrib0_cExp4_13, contrib0_cExp4_14, contrib0_cExp4_15, contrib0_cExp4_16, contrib0_cExp4_17, contrib0_cExp4_18, contrib0_cExp4_19, contrib0_cExp4_20, contrib0_cExp4_21, contrib0_cExp4_22, contrib0_cExp4_23, contrib0_cExp4_24, contrib0_cExp4_25, contrib0_cExp4_26, contrib0_cExp4_27, contrib0_cExp4_28, contrib0_cExp4_29, contrib0_cExp4_30, contrib0_cExp4_31, contrib0_cExp4_32, contrib0_cExp4_33, contrib0_cExp4_34, contrib0_cExp4_35, contrib0_cExp4_36, contrib0_cExp4_37, contrib0_cExp4_38, contrib0_cExp4_39, contrib0_cExp4_40, contrib0_cExp4_41, contrib0_cExp4_42, contrib0_cExp4_43, contrib0_cExp4_44, contrib0_cExp4_45, contrib0_cExp4_46, contrib0_cExp4_47, contrib0_cExp4_48, contrib0_cExp4_49, contrib0_cExp4_50, contrib0_cExp4_51, contrib0_cExp4_52, contrib0_cExp4_53, contrib0_cExp4_54, contrib0_cExp4_55, contrib0_cExp4_56, contrib0_cExp4_57, contrib0_cExp4_58, contrib0_cExp4_59, contrib0_cExp4_60, contrib0_cExp4_61, contrib0_cExp4_62, contrib0_cExp4_63, contrib0_cExp4_64, contrib0_cExp4_65, contrib0_cExp4_66, contrib0_cExp4_67, contrib0_cExp4_68, contrib0_cExp4_69, contrib0_cExp4_70, contrib0_cExp4_71, contrib0_cExp4_72, contrib0_cExp4_73, contrib0_cExp4_74, contrib0_cExp4_75, contrib0_cExp4_76, contrib0_cExp4_77, contrib0_cExp4_78, contrib0_cExp4_79, contrib0_cExp4_80, contrib0_cExp4_81, contrib0_cExp4_82, contrib0_cExp4_83, contrib0_cExp4_84, contrib0_cExp4_85, contrib0_cExp4_86, contrib0_cExp4_87, contrib0_cExp4_88, contrib0_cExp4_89, contrib0_cExp4_90, contrib0_cExp4_91, contrib0_cExp4_92, contrib0_cExp4_93, contrib0_cExp4_94, contrib0_cExp4_95, contrib0_cExp4_96]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
  ring

lemma psi_chart_j (j : Fin 5) (p : AmbientPoly 5) :
    psi (mlsumS hExp * pderiv j.succ p
        - mlsumS (h2Exp j) * pderiv (0 : Fin 6) p
        + mlsumS (cExp j) * p) = 0 := by
  fin_cases j
  · exact psi_chart_j0 p
  · exact psi_chart_j1 p
  · exact psi_chart_j2 p
  · exact psi_chart_j3 p
  · exact psi_chart_j4 p

/-! ### The functional against a sum over the chart index. -/

lemma psi_finset_sum (s : Finset (Fin 5)) (X : Fin 5 → AmbientPoly 5) :
    psi (∑ j ∈ s, X j) = ∑ j ∈ s, psi (X j) := by
  induction s using Finset.induction_on with
  | empty => simp [psi]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [psi_add, ih]

lemma psi_chartDivergence (W : Fin 5 → AmbientPoly n) :
    psi (cast5 (chartDivergence (((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))) W)) = 0 := by
  rw [chartDivergence_eq]
  rw [psi_cast5]
  rw [psi_asN]
  rw [psi_finset_sum]
  calc (∑ j ∈ (Finset.univ : Finset (Fin 5)),
      psi (mlsumS hExp * pderiv j.succ (cast5 (W j))
        - mlsumS (h2Exp j) * pderiv (0 : Fin 6) (cast5 (W j))
        + mlsumS (cExp j) * (cast5 (W j))))
      = ∑ j ∈ (Finset.univ : Finset (Fin 5)), (0 : ℂ) := by
        rw [Finset.sum_congr rfl (fun j _ => psi_chart_j j (cast5 (W j)))]
    _ = 0 := by simp

/-! ### The vanishing of the functional on the square `F^2`. -/

lemma psi_F2_mul (Q : AmbientPoly 5) : psi (mlsumS f2Exp * Q) = 0 := by
  simp only [psi_mul0]
  simp only [rows, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
  simp only [contrib0_f2Exp_0, contrib0_f2Exp_1, contrib0_f2Exp_2, contrib0_f2Exp_3, contrib0_f2Exp_4, contrib0_f2Exp_5, contrib0_f2Exp_6, contrib0_f2Exp_7, contrib0_f2Exp_8, contrib0_f2Exp_9, contrib0_f2Exp_10, contrib0_f2Exp_11, contrib0_f2Exp_12, contrib0_f2Exp_13, contrib0_f2Exp_14, contrib0_f2Exp_15, contrib0_f2Exp_16, contrib0_f2Exp_17, contrib0_f2Exp_18, contrib0_f2Exp_19, contrib0_f2Exp_20, contrib0_f2Exp_21, contrib0_f2Exp_22, contrib0_f2Exp_23, contrib0_f2Exp_24, contrib0_f2Exp_25, contrib0_f2Exp_26, contrib0_f2Exp_27, contrib0_f2Exp_28, contrib0_f2Exp_29, contrib0_f2Exp_30, contrib0_f2Exp_31, contrib0_f2Exp_32, contrib0_f2Exp_33, contrib0_f2Exp_34, contrib0_f2Exp_35, contrib0_f2Exp_36, contrib0_f2Exp_37, contrib0_f2Exp_38, contrib0_f2Exp_39, contrib0_f2Exp_40, contrib0_f2Exp_41, contrib0_f2Exp_42, contrib0_f2Exp_43, contrib0_f2Exp_44, contrib0_f2Exp_45, contrib0_f2Exp_46, contrib0_f2Exp_47, contrib0_f2Exp_48, contrib0_f2Exp_49, contrib0_f2Exp_50, contrib0_f2Exp_51, contrib0_f2Exp_52, contrib0_f2Exp_53, contrib0_f2Exp_54, contrib0_f2Exp_55, contrib0_f2Exp_56, contrib0_f2Exp_57, contrib0_f2Exp_58, contrib0_f2Exp_59, contrib0_f2Exp_60, contrib0_f2Exp_61, contrib0_f2Exp_62, contrib0_f2Exp_63, contrib0_f2Exp_64, contrib0_f2Exp_65, contrib0_f2Exp_66, contrib0_f2Exp_67, contrib0_f2Exp_68, contrib0_f2Exp_69, contrib0_f2Exp_70, contrib0_f2Exp_71, contrib0_f2Exp_72, contrib0_f2Exp_73, contrib0_f2Exp_74, contrib0_f2Exp_75, contrib0_f2Exp_76, contrib0_f2Exp_77, contrib0_f2Exp_78, contrib0_f2Exp_79, contrib0_f2Exp_80, contrib0_f2Exp_81, contrib0_f2Exp_82, contrib0_f2Exp_83, contrib0_f2Exp_84, contrib0_f2Exp_85, contrib0_f2Exp_86, contrib0_f2Exp_87, contrib0_f2Exp_88, contrib0_f2Exp_89, contrib0_f2Exp_90, contrib0_f2Exp_91, contrib0_f2Exp_92, contrib0_f2Exp_93, contrib0_f2Exp_94, contrib0_f2Exp_95, contrib0_f2Exp_96]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
  ring

/-! ### The theorem. -/

theorem solution : ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S = ((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))) ∧
      S ≠ 0 ∧ S.IsHomogeneous 3 ∧ S.totalDegree = 3 ∧
      IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (3 + 7)) ∧
      Q.IsHomogeneous (2 * 3 + 4) ∧
      IsCharacter 0 (S : AmbientPoly 5) ∧
      IsCharacter 1 (Q : AmbientPoly 5) ∧
      (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) ∧
      gradedLinear S W Q = gradedInhomogeneous S := by
  rintro ⟨S, W, Q, hS, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq⟩
  have hEq :
      cast5 (gradedLinear (((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))) W Q)
        = cast5 (gradedInhomogeneous (((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))))) := by
    rw [← hS]
    exact heq
  have hpsi := congrArg psi hEq
  have hgl :
      cast5 (gradedLinear (((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))) W Q)
        = cast5 (chartDivergence (((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))) W)
          - F5 ^ 2 * (cast5 Q) := by
    simp only [gradedLinear]
    rfl
  rw [hgl] at hpsi
  rw [psi_sub] at hpsi
  have hc :
      psi (cast5 (chartDivergence (((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)))) W)) = 0 :=
    psi_chartDivergence W
  have hf : psi (F5 ^ 2 * (cast5 Q)) = 0 := by
    rw [← f2Exp_eq]
    exact psi_F2_mul (cast5 Q)
  rw [hc, hf] at hpsi
  rw [psi_cast5] at hpsi
  rw [psi_inhomogeneous] at hpsi
  have hz : (0 : ℂ) = -10030552538112 := by
    simpa using hpsi
  exact absurd hz (by norm_num)

end HodgeComputer.CycleQ2
