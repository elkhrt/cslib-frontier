module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.LinearSubstitution
public import CslibFrontier.Foundations.Data.MvPolynomial.PartialDerivatives
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Shifted and Projected Partial Derivative Complexity Measures

Formalization of shifted partial derivatives, affine projections of partial derivatives, skewed
partial derivatives, and the structural upper bound for partial-derivative spaces of products of
homogeneous multivariate polynomials over an arbitrary field.

## Main definitions

- `CslibFrontier.Computability.Circuit.Arithmetic.monomialCount`: the count `Nat.multichoose a b`
  of monic degree-`b` monomials in `a` variables.
- `CslibFrontier.Computability.Circuit.Arithmetic.distToInt` and
  `CslibFrontier.Computability.Circuit.Arithmetic.residue`: distance to the nearest integer and the
  residue of a sequence of polynomial degrees at derivative order `k`.
- `CslibFrontier.Computability.Circuit.Arithmetic.pderivMultiset`: order-independent iterated
  partial derivative indexed by a multiset of variables.
- `CslibFrontier.Computability.Circuit.Arithmetic.shiftedPartialSpace` and
  `CslibFrontier.Computability.Circuit.Arithmetic.shiftedPartialDim`: the shifted partial
  derivative subspace `⟨x^ℓ · ∂^k P⟩` and its dimension over `K`.
- `CslibFrontier.Computability.Circuit.Arithmetic.projPartialSpace` and
  `CslibFrontier.Computability.Circuit.Arithmetic.affineProjPartialDim`: the linear-projection
  partial derivative subspace and its supremum dimension over all linear maps `K^{n₀} → K^n`.
- `CslibFrontier.Computability.Circuit.Arithmetic.skewedPartialDim`: the skewed partial derivative
  dimension with respect to a distinguished variable subset.
- `CslibFrontier.Computability.Circuit.Arithmetic.FeasibleShiftPair` and
  `CslibFrontier.Computability.Circuit.Arithmetic.productDerivCoverSpace`: feasible shifted-partial
  parameter pairs and covering subspace for products of homogeneous polynomials.

## Main results

- `CslibFrontier.Computability.Circuit.Arithmetic.pderivMultiset_finset_prod_partitions`:
  partition-indexed iterated Leibniz rule for finite products of multivariate polynomials.
- `CslibFrontier.Computability.Circuit.Arithmetic.shiftedPartialDim_sum_le` and
  `CslibFrontier.Computability.Circuit.Arithmetic.affineProjPartialDim_sum_le`: subadditivity of
  shifted partial dimension and affine-projection partial dimension.
- `CslibFrontier.Computability.Circuit.Arithmetic.residue_linear_combination_bound`: linear
  trade-off inequality linking split derivative counts and remaining degree to the residue.
- `CslibFrontier.Computability.Circuit.Arithmetic.span_pderivSet_prod_le`: containment of the
  `k`-th partial-derivative span of a product of homogeneous polynomials in a sum of shifted
  partial spaces of subproducts at feasible parameter pairs.
- `CslibFrontier.Computability.Circuit.Arithmetic.shiftedPartialDim_prod_le` and
  `CslibFrontier.Computability.Circuit.Arithmetic.affineProjPartialDim_prod_le`: dimension upper
  bounds for shifted and projected partial derivatives of products of homogeneous polynomials.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open MvPolynomial

/-! ### Monomial counts and degree-sequence residue -/

section Residue

/-- Number of monic monomials of degree `b` in `a` variables, equal to `Nat.multichoose a b`. -/
def monomialCount (a b : ℕ) : ℕ :=
  Nat.multichoose a b

/-- `monomialCount a b` equals `(a + b - 1).choose b`. -/
theorem monomialCount_eq_choose (a b : ℕ) :
    monomialCount a b = (a + b - 1).choose b := by
  exact Nat.multichoose_eq a b

@[simp]
theorem monomialCount_zero_right (a : ℕ) : monomialCount a 0 = 1 := by
  exact Nat.multichoose_zero_right a

@[simp]
theorem monomialCount_one_right (a : ℕ) : monomialCount a 1 = a := by
  exact Nat.multichoose_one_right a

@[simp]
theorem monomialCount_one_left (b : ℕ) : monomialCount 1 b = 1 := by
  exact Nat.multichoose_one b

theorem monomialCount_pos {a : ℕ} (ha : 0 < a) (b : ℕ) : 0 < monomialCount a b := by
  rw [monomialCount_eq_choose]
  exact Nat.choose_pos (by omega)

theorem monomialCount_mono_left {a₁ a₂ : ℕ} (h : a₁ ≤ a₂) (b : ℕ) :
    monomialCount a₁ b ≤ monomialCount a₂ b := by
  rw [monomialCount_eq_choose, monomialCount_eq_choose]
  exact Nat.choose_le_choose b (by omega)

/-- Distance from a real number `x` to the nearest integer:
`min (Int.fract x) (1 - Int.fract x)`. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := by
  unfold distToInt
  exact le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  unfold distToInt
  rcases le_or_gt (Int.fract x) (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

theorem distToInt_le_abs_sub_int (x : ℝ) (z : ℤ) : distToInt x ≤ |(z : ℝ) - x| := by
  unfold distToInt
  have hfx : Int.fract x = x - ⌊x⌋ := Int.fract.eq_1 x
  rcases le_or_gt z ⌊x⌋ with hz | hz
  · have h1 : (z : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hz
    have h2 : Int.fract x ≤ x - z := by linarith
    exact (min_le_left _ _).trans (h2.trans (by rw [abs_sub_comm]; exact le_abs_self _))
  · have h1 : (⌊x⌋ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hz
    have h2 : 1 - Int.fract x ≤ z - x := by linarith
    exact (min_le_right _ _).trans (h2.trans (le_abs_self _))

theorem distToInt_eq_abs_sub_round (x : ℝ) :
    ∃ z : ℤ, distToInt x = |(z : ℝ) - x| := by
  unfold distToInt
  have hfx : Int.fract x = x - ⌊x⌋ := Int.fract.eq_1 x
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  rcases le_or_gt (Int.fract x) (1 - Int.fract x) with h | h
  · refine ⟨⌊x⌋, ?_⟩
    rw [min_eq_left h]
    have hsub : (⌊x⌋ : ℝ) - x = -Int.fract x := by linarith
    rw [hsub, abs_neg, abs_of_nonneg h0]
  · refine ⟨⌊x⌋ + 1, ?_⟩
    rw [min_eq_right h.le]
    have hsub : ((⌊x⌋ + 1 : ℤ) : ℝ) - x = 1 - Int.fract x := by push_cast; linarith
    rw [hsub, abs_of_nonneg (by linarith)]

theorem distToInt_eq_abs_sub_nat_of_nonneg {x : ℝ} (hx : 0 ≤ x) {M : ℕ} (hM : x ≤ M) :
    ∃ m : ℕ, m ≤ M ∧ distToInt x = |(m : ℝ) - x| := by
  unfold distToInt
  have hfl0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  have hfx : Int.fract x = x - ⌊x⌋ := Int.fract.eq_1 x
  rcases le_or_gt (Int.fract x) (1 - Int.fract x) with h | h
  · refine ⟨⌊x⌋.toNat, ?_, ?_⟩
    · have : (⌊x⌋ : ℝ) ≤ M := (Int.floor_le x).trans hM
      have : ⌊x⌋ ≤ (M : ℤ) := by exact_mod_cast this
      omega
    · rw [min_eq_left h]
      have hcoe : ((⌊x⌋.toNat : ℕ) : ℝ) = (⌊x⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl0
      have hsub : ((⌊x⌋.toNat : ℕ) : ℝ) - x = -Int.fract x := by linarith
      rw [hsub, abs_neg, abs_of_nonneg h0]
  · have hlt : (⌊x⌋ : ℝ) < M := by linarith
    have hltZ : ⌊x⌋ < (M : ℤ) := by exact_mod_cast hlt
    refine ⟨(⌊x⌋ + 1).toNat, by omega, ?_⟩
    rw [min_eq_right h.le]
    have hcoe : (((⌊x⌋ + 1).toNat : ℕ) : ℝ) = (⌊x⌋ : ℝ) + 1 := by
      have : ((⌊x⌋ + 1).toNat : ℤ) = ⌊x⌋ + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hsub : (((⌊x⌋ + 1).toNat : ℕ) : ℝ) - x = 1 - Int.fract x := by linarith
    rw [hsub, abs_of_nonneg (by linarith)]

theorem distToInt_zero : distToInt 0 = 0 := by
  simp [distToInt]

/-- The residue of a degree sequence `ds : Fin t → ℕ` at derivative order `k`:
`(1 / 2) * ∑ i, distToInt ((k / d) * ds i)` where `d = ∑ i, ds i`. -/
noncomputable def residue (k : ℕ) {t : ℕ} (ds : Fin t → ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin t, distToInt ((k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ))

theorem residue_nonneg (k : ℕ) {t : ℕ} (ds : Fin t → ℕ) : 0 ≤ residue k ds := by
  unfold residue
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => distToInt_nonneg _)

/-- Variational upper bound for `residue`: for any integer choices `ks : Fin t → ℤ`,
`residue k ds ≤ (1 / 2) * ∑ i, |ks i - (k / d) * ds i|`. -/
theorem residue_le_half_sum_abs (k : ℕ) {t : ℕ} (ds : Fin t → ℕ) (ks : Fin t → ℤ) :
    residue k ds ≤
      (1 / 2 : ℝ) * ∑ i : Fin t,
        |(ks i : ℝ) - (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ)| := by
  unfold residue
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun i _ => distToInt_le_abs_sub_int _ (ks i)

/-- The variational minimum defining `residue k ds` is attained by natural-number choices bounded
by `ds` whenever `k ≤ ∑ j, ds j`. -/
theorem exists_residue_minimizer {k t : ℕ} {ds : Fin t → ℕ} (hk : k ≤ ∑ j, ds j) :
    ∃ ks : Fin t → ℕ, (∀ i, ks i ≤ ds i) ∧
      residue k ds =
        (1 / 2 : ℝ) * ∑ i : Fin t,
          |(ks i : ℝ) - (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ)| := by
  classical
  have hex : ∀ i : Fin t, ∃ m : ℕ, m ≤ ds i ∧
      distToInt ((k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ)) =
        |(m : ℝ) - (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ)| := by
    intro i
    have hnonneg : 0 ≤ (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ) := by positivity
    have hle : (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ) ≤ (ds i : ℝ) := by
      rcases Nat.eq_zero_or_pos (∑ j, ds j) with hd | hd
      · simp [hd]
      · have hkd : (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hd)]
          exact_mod_cast hk
        nlinarith [Nat.cast_nonneg (α := ℝ) (ds i)]
    exact distToInt_eq_abs_sub_nat_of_nonneg hnonneg hle
  choose ks hks_le hks_eq using hex
  exact ⟨ks, hks_le, by
    unfold residue
    congr 1
    exact Finset.sum_congr rfl fun i _ => hks_eq i⟩

theorem residue_le_half_k (k : ℕ) {t : ℕ} (ds : Fin t → ℕ) (hd : 0 < ∑ j, ds j) :
    residue k ds ≤ (k : ℝ) / 2 := by
  have h := residue_le_half_sum_abs k ds (fun _ => 0)
  have hsum :
      ∑ i : Fin t, |((0 : ℤ) : ℝ) - (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ)| = (k : ℝ) := by
    have hterm : ∀ i : Fin t,
        |((0 : ℤ) : ℝ) - (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ)| =
          (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ) := fun i => by
      rw [Int.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    simp_rw [hterm, ← Finset.mul_sum]
    have hcast : ∑ x : Fin t, (ds x : ℝ) = ((∑ j, ds j : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, div_mul_cancel₀ _ (by exact_mod_cast hd.ne')]
  linarith

theorem residue_zero_left {t : ℕ} (ds : Fin t → ℕ) : residue 0 ds = 0 := by
  simp [residue, distToInt_zero]

end Residue

/-! ### Order-independent multiset partial derivatives and Leibniz rules -/

section PDerivMultiset

variable {R : Type*} {σ : Type*} [CommSemiring R]

/-- Order-independent iterated partial derivative indexed by a multiset of variables,
well-defined by commutativity of formal partial derivatives (`MvPolynomial.pderiv_comm`). -/
noncomputable def pderivMultiset (X : Multiset σ) : Module.End R (MvPolynomial σ R) :=
  Quotient.liftOn X (fun l => l.foldr (fun v f => (pderiv v).toLinearMap.comp f) 1) (by
    intro l₁ l₂ h
    induction h with
    | nil => rfl
    | cons v _ ih =>
      dsimp only [List.foldr_cons]
      rw [ih]
    | swap v w l =>
      dsimp only [List.foldr_cons]
      refine LinearMap.ext fun p => ?_
      simp only [LinearMap.comp_apply, Derivation.coeFn_coe]
      exact pderiv_comm w v _
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

theorem pderivMultiset_zero :
    pderivMultiset (R := R) (σ := σ) 0 = 1 := by
  rfl

theorem pderivMultiset_cons (v : σ) (X : Multiset σ) :
    pderivMultiset (R := R) (v ::ₘ X) =
      (pderiv (R := R) v).toLinearMap.comp (pderivMultiset (R := R) X) := by
  induction X using Quotient.inductionOn with
  | h l => rfl

@[simp]
theorem pderivMultiset_zero_apply (P : MvPolynomial σ R) :
    pderivMultiset (0 : Multiset σ) P = P := by
  rfl

@[simp]
theorem pderivMultiset_cons_apply (v : σ) (X : Multiset σ) (P : MvPolynomial σ R) :
    pderivMultiset (v ::ₘ X) P = pderiv v (pderivMultiset X P) := by
  rw [pderivMultiset_cons]
  rfl

@[simp]
theorem pderivMultiset_singleton_apply (v : σ) (P : MvPolynomial σ R) :
    pderivMultiset ({v} : Multiset σ) P = pderiv v P := by
  have h : ({v} : Multiset σ) = v ::ₘ 0 := rfl
  rw [h, pderivMultiset_cons_apply, pderivMultiset_zero_apply]

theorem pderivMultiset_add_apply (X Y : Multiset σ) (P : MvPolynomial σ R) :
    pderivMultiset (X + Y) P = pderivMultiset X (pderivMultiset Y P) := by
  induction X using Multiset.induction with
  | empty => simp
  | cons v X ih =>
    rw [Multiset.cons_add, pderivMultiset_cons_apply, pderivMultiset_cons_apply, ih]

theorem pderivMultiset_ofList_ofFn {k : ℕ} (μ : Fin k → σ) (P : MvPolynomial σ R) :
    pderivMultiset (Multiset.ofList (List.ofFn μ)) P = iteratedPDeriv μ P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, show Multiset.ofList (μ 0 :: List.ofFn (fun i => μ i.succ)) =
      μ 0 ::ₘ Multiset.ofList (List.ofFn (fun i => μ i.succ)) from rfl,
      pderivMultiset_cons_apply, iteratedPDeriv_succ_apply, ih]
    rfl

theorem isHomogeneous_pderiv (v : σ) {d : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous d) :
    (pderiv v P).IsHomogeneous (d - 1) := by
  classical
  intro m hm
  rw [coeff_pderiv] at hm
  have hcoeff : P.coeff (m + Finsupp.single v 1) ≠ 0 := by
    intro h
    simp [h] at hm
  have hdeg := hP hcoeff
  have hsing : Finsupp.weight (1 : σ → ℕ) (Finsupp.single v 1) = 1 := by
    simp [Finsupp.weight_apply]
  rw [map_add, hsing] at hdeg
  omega

theorem pderiv_eq_zero_of_isHomogeneous_zero (v : σ) {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous 0) :
    pderiv v P = 0 := by
  classical
  ext m
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero]
  by_cases h : P.coeff (m + Finsupp.single v 1) = 0
  · simp [h]
  · exfalso
    have hdeg := hP h
    have hsing : Finsupp.weight (1 : σ → ℕ) (Finsupp.single v 1) = 1 := by
      simp [Finsupp.weight_apply]
    rw [map_add, hsing] at hdeg
    omega

theorem isHomogeneous_pderivMultiset (X : Multiset σ) {d : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous d) :
    (pderivMultiset X P).IsHomogeneous (d - Multiset.card X) := by
  induction X using Multiset.induction generalizing d with
  | empty => simpa using hP
  | cons v X ih =>
    rw [pderivMultiset_cons_apply, Multiset.card_cons]
    have h1 := isHomogeneous_pderiv v (ih hP)
    simpa [Nat.sub_sub, add_comm] using h1

theorem pderivMultiset_eq_zero_of_card_gt {X : Multiset σ} {d : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous d) (hgt : d < Multiset.card X) :
    pderivMultiset X P = 0 := by
  induction X using Multiset.induction generalizing d with
  | empty => simp at hgt
  | cons v X ih =>
    rw [Multiset.card_cons] at hgt
    rw [pderivMultiset_cons_apply]
    rcases lt_or_ge d (Multiset.card X) with h | h
    · rw [ih hP h, map_zero]
    · have heq : d - Multiset.card X = 0 := by omega
      have h0 : (pderivMultiset X P).IsHomogeneous 0 := heq ▸ isHomogeneous_pderivMultiset X hP
      exact pderiv_eq_zero_of_isHomogeneous_zero v h0

theorem pderivMultiset_rename {τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    (X : Multiset σ) (P : MvPolynomial σ R) :
    pderivMultiset (X.map f) (rename f P) = rename f (pderivMultiset X P) := by
  induction X using Multiset.induction with
  | empty => simp
  | cons v X ih =>
    rw [Multiset.map_cons, pderivMultiset_cons_apply, pderivMultiset_cons_apply, ih,
      pderiv_rename hf]

/-- Single-variable Leibniz rule for finite products of multivariate polynomials. -/
theorem pderiv_finset_prod {ι : Type*} [DecidableEq ι] (v : σ) (S : Finset ι)
    (Q : ι → MvPolynomial σ R) :
    pderiv v (∏ i ∈ S, Q i) =
      ∑ j ∈ S, (∏ i ∈ S.erase j, Q i) * pderiv v (Q j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.mul_sum, Finset.sum_insert ha,
      Finset.erase_insert ha, mul_comm (pderiv v (Q a))]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert (by simp [ha]), mul_assoc]

/-- Function-indexed iterated Leibniz rule for finite products of multivariate polynomials. -/
theorem pderivMultiset_finset_prod {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (P : Finset α) (μ : α → σ) (S : Finset ι) (Q : ι → MvPolynomial σ R) :
    pderivMultiset (P.val.map μ) (∏ i ∈ S, Q i) =
      ∑ f ∈ Fintype.piFinset (fun _ : P => S),
        ∏ i ∈ S, pderivMultiset
          ((P.attach.filter fun x => f x = i).val.map (fun x => μ x.1)) (Q i) := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.empty_val, Multiset.map_zero, pderivMultiset_zero_apply]
    have huniq : Fintype.piFinset (fun _ : (∅ : Finset α) => S) =
        {fun x => (Finset.notMem_empty _ x.2).elim} := by
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; ext ⟨x, hx⟩; exact (Finset.notMem_empty x hx).elim
      · rintro rfl ⟨x, hx⟩; exact (Finset.notMem_empty x hx).elim
    rw [huniq, Finset.sum_singleton]
    simp
  | insert a P ha ih =>
    have hval : (insert a P).val.map μ = μ a ::ₘ P.val.map μ := by
      rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.map_cons]
    rw [hval, pderivMultiset_cons_apply, ih, map_sum]
    simp_rw [pderiv_finset_prod]
    rw [Finset.sum_comm]
    let e : ι × (↥P → ι) → (↥(insert a P) → ι) :=
      fun jf x =>
        if hx : x.1 = a then jf.1
        else jf.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' e
      (fun g => (g ⟨a, Finset.mem_insert_self a P⟩,
        fun x => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, f⟩ h
      simp only [Finset.mem_product, Fintype.mem_piFinset] at h ⊢
      intro x
      dsimp only [e]
      split_ifs
      · exact h.1
      · exact h.2 _
    · intro g hg
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hg ⊢
      exact ⟨hg _, fun x => hg _⟩
    · rintro ⟨j, f⟩ _
      refine Prod.ext (by simp [e]) ?_
      funext ⟨x, hx⟩
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      simp [e, hxa]
    · intro g _
      funext ⟨x, hx⟩
      dsimp only [e]
      split_ifs with h
      · subst h; rfl
      · rfl
    · rintro ⟨j, f⟩ h
      simp only [Finset.mem_product, Fintype.mem_piFinset] at h
      have hj : j ∈ S := h.1
      rw [← Finset.prod_erase_mul S _ hj]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        congr 1
        have hfilt :
            ((insert a P).attach.filter fun x => e (j, f) x = i).val.map (fun x => μ x.1) =
              (P.attach.filter fun x => f x = i).val.map (fun x => μ x.1) := by
          change Multiset.map (μ ∘ Subtype.val) _ = Multiset.map (μ ∘ Subtype.val) _
          rw [← Multiset.map_map, ← Multiset.map_map]
          congr 1
          have h1 :
              ((insert a P).attach.filter fun x => e (j, f) x = i).image Subtype.val =
                (P.attach.filter fun x => f x = i).image Subtype.val := by
            ext x
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
              Subtype.exists, exists_and_right, exists_eq_right]
            constructor
            · rintro ⟨hx, hgx⟩
              dsimp only [e] at hgx
              split_ifs at hgx with hxa
              · exact absurd hgx.symm hij
              · exact ⟨(Finset.mem_insert.mp hx).resolve_left hxa, hgx⟩
            · rintro ⟨hx, hfx⟩
              have hxa : x ≠ a := fun h => ha (h ▸ hx)
              exact ⟨Finset.mem_insert_of_mem hx, by simp [e, hxa, hfx]⟩
          have hinj₁ : ∀ s : Finset ↥(insert a P),
              (s.image Subtype.val).val = s.val.map Subtype.val :=
            fun s => Finset.image_val_of_injOn Subtype.val_injective.injOn
          have hinj₂ : ∀ s : Finset ↥P,
              (s.image Subtype.val).val = s.val.map Subtype.val :=
            fun s => Finset.image_val_of_injOn Subtype.val_injective.injOn
          rw [← hinj₁, ← hinj₂, h1]
        rw [hfilt]
      · rw [← pderivMultiset_cons_apply]
        congr 1
        have hfilt :
            ((insert a P).attach.filter fun x => e (j, f) x = j).val.map (fun x => μ x.1) =
              μ a ::ₘ (P.attach.filter fun x => f x = j).val.map (fun x => μ x.1) := by
          have h1 :
              ((insert a P).attach.filter fun x => e (j, f) x = j).image Subtype.val =
                insert a ((P.attach.filter fun x => f x = j).image Subtype.val) := by
            ext x
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
              Subtype.exists, exists_and_right, exists_eq_right, Finset.mem_insert]
            constructor
            · rintro ⟨hx, hgx⟩
              dsimp only [e] at hgx
              split_ifs at hgx with hxa
              · exact Or.inl hxa
              · exact Or.inr ⟨hx.resolve_left hxa, hgx⟩
            · rintro (rfl | ⟨hx, hfx⟩)
              · exact ⟨Or.inl rfl, by simp [e]⟩
              · have hxa : x ≠ a := fun h => ha (h ▸ hx)
                exact ⟨Or.inr hx, by simp [e, hxa, hfx]⟩
          have ha' : a ∉ (P.attach.filter fun x => f x = j).image Subtype.val := by
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
              Subtype.exists, exists_and_right, exists_eq_right, not_exists]
            intro hx _
            exact ha hx
          have hval1 :
              (((insert a P).attach.filter fun x => e (j, f) x = j).image Subtype.val).val =
                ((insert a P).attach.filter fun x => e (j, f) x = j).val.map Subtype.val :=
            Finset.image_val_of_injOn Subtype.val_injective.injOn
          have hval2 : ((P.attach.filter fun x => f x = j).image Subtype.val).val =
              (P.attach.filter fun x => f x = j).val.map Subtype.val :=
            Finset.image_val_of_injOn Subtype.val_injective.injOn
          change Multiset.map (μ ∘ Subtype.val) _ = μ a ::ₘ Multiset.map (μ ∘ Subtype.val) _
          rw [← Multiset.map_map, ← Multiset.map_map, ← hval1, ← hval2, h1, Finset.insert_val,
            Multiset.ndinsert_of_notMem ha', Multiset.map_cons]
        rw [hfilt]

/-- Ordered partition predicate on `P : Finset α` indexed by `S : Finset ι`. -/
@[expose]
def IsFinsetPartition {α ι : Type*} [DecidableEq α]
    (P : Finset α) (S : Finset ι) (κ : ι → Finset α) : Prop :=
  (∀ i ∉ S, κ i = ∅) ∧
    (S : Set ι).PairwiseDisjoint κ ∧
    S.biUnion κ = P

/-- Partition-indexed iterated Leibniz rule for finite products of multivariate polynomials. -/
theorem pderivMultiset_finset_prod_partitions {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    [Fintype ι] (P : Finset α) (μ : α → σ) (S : Finset ι) (Q : ι → MvPolynomial σ R)
    [DecidablePred (IsFinsetPartition P S)] :
    pderivMultiset (P.val.map μ) (∏ i ∈ S, Q i) =
      ∑ κ ∈ (Fintype.piFinset (fun _ : ι => P.powerset)).filter (IsFinsetPartition P S),
        ∏ i ∈ S, pderivMultiset ((κ i).val.map μ) (Q i) := by
  classical
  rw [pderivMultiset_finset_prod P μ S Q]
  let toPart : (P → ι) → (ι → Finset α) :=
    fun f i => if i ∈ S then (P.attach.filter fun x => f x = i).image Subtype.val else ∅
  refine Finset.sum_nbij toPart ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Fintype.mem_piFinset] at hf
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset]
    refine ⟨fun i => ?_, ?_, ?_, ?_⟩
    · dsimp only [toPart]
      split_ifs
      · intro x hx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
          Subtype.exists, exists_and_right, exists_eq_right] at hx
        exact hx.1
      · exact Finset.empty_subset P
    · intro i hi; simp [toPart, hi]
    · intro i hi j hj hij
      simp only [Finset.mem_coe] at hi hj
      change Disjoint (toPart f i) (toPart f j)
      rw [Finset.disjoint_left]
      intro x hxi hxj
      simp only [toPart, hi, hj, ↓reduceIte, Finset.mem_image, Finset.mem_filter,
        Finset.mem_attach, true_and, Subtype.exists, exists_and_right, exists_eq_right] at hxi hxj
      exact hij (hxi.2.symm.trans hxj.2)
    · ext x
      simp only [Finset.mem_biUnion, toPart]
      constructor
      · rintro ⟨i, hi, hx⟩
        simp only [hi, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
          true_and, Subtype.exists, exists_and_right, exists_eq_right] at hx
        exact hx.1
      · intro hx
        refine ⟨f ⟨x, hx⟩, hf ⟨x, hx⟩, ?_⟩
        simp only [hf ⟨x, hx⟩, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
          true_and, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨hx, trivial⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    simp only [Finset.mem_coe, Fintype.mem_piFinset] at hf₁ hf₂
    funext ⟨x, hx⟩
    have hmem : x ∈ toPart f₁ (f₁ ⟨x, hx⟩) := by
      simp only [toPart, hf₁ ⟨x, hx⟩, ↓reduceIte, Finset.mem_image, Finset.mem_filter,
        Finset.mem_attach, true_and, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨hx, trivial⟩
    rw [heq] at hmem
    simp only [toPart, hf₁ ⟨x, hx⟩, ↓reduceIte, Finset.mem_image, Finset.mem_filter,
      Finset.mem_attach, true_and, Subtype.exists, exists_and_right, exists_eq_right] at hmem
    exact hmem.2.symm
  · intro κ hκ
    simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset] at hκ
    obtain ⟨_, hzero, hdisj, hunion⟩ := hκ
    have hex : ∀ x : P, ∃ i ∈ S, x.1 ∈ κ i := fun x => by
      have hx : x.1 ∈ S.biUnion κ := hunion.symm ▸ x.2
      exact Finset.mem_biUnion.mp hx
    choose f hfS hfx using hex
    refine ⟨f, by simpa only [Finset.mem_coe, Fintype.mem_piFinset] using hfS, ?_⟩
    funext i
    by_cases hi : i ∈ S
    · ext x
      simp only [toPart, hi, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
        true_and, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨hx, rfl⟩
        exact hfx ⟨x, hx⟩
      · intro hx
        have hxP : x ∈ P := hunion ▸ Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
        refine ⟨hxP, ?_⟩
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj (hfS ⟨x, hxP⟩) hi hne) (hfx ⟨x, hxP⟩) hx
    · simp [toPart, hi, hzero i hi]
  · intro f _
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [toPart, hi, ↓reduceIte]
    have hval : ((P.attach.filter fun x => f x = i).image Subtype.val).val =
        (P.attach.filter fun x => f x = i).val.map Subtype.val :=
      Finset.image_val_of_injOn Subtype.val_injective.injOn
    rw [hval, Multiset.map_map]
    rfl

end PDerivMultiset

/-! ### Shifted partials, affine projections of partials, and skewed partials -/

section ComplexityMeasures

variable {K : Type*} [Field K]

/-- Finite set of degree-`ℓ` exponent vectors in `n` variables. -/
noncomputable def expSet (n ℓ : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.univ : Finset (Sym (Fin n) ℓ)).image fun s => Multiset.toFinsupp s.1

theorem mem_expSet_iff {n ℓ : ℕ} {m : Fin n →₀ ℕ} :
    m ∈ expSet n ℓ ↔ m.degree = ℓ := by
  classical
  simp only [expSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩
    have hsum := Finsupp.card_toMultiset (Multiset.toFinsupp s.1)
    rw [Multiset.toFinsupp_toMultiset] at hsum
    exact (show (Multiset.toFinsupp s.1).degree = Multiset.card s.1 from hsum.symm).trans s.2
  · intro hm
    refine ⟨⟨m.toMultiset, ?_⟩, Finsupp.toMultiset_toFinsupp m⟩
    exact (Finsupp.card_toMultiset m).trans hm

theorem card_expSet (n ℓ : ℕ) : (expSet n ℓ).card = monomialCount n ℓ := by
  classical
  rw [expSet, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Sym.card_sym_eq_multichoose, Fintype.card_fin, monomialCount]
  · intro s₁ s₂ h
    exact Subtype.ext (Multiset.toFinsupp.injective h)

/-- The finite set of all monic degree-`ℓ` monomials in `n` variables. -/
noncomputable def monomialSet (K : Type*) [CommSemiring K] (n ℓ : ℕ) :
    Finset (MvPolynomial (Fin n) K) :=
  let _ := Classical.decEq K
  (expSet n ℓ).image fun m => monomial m (1 : K)

theorem mem_monomialSet_iff {n ℓ : ℕ} {p : MvPolynomial (Fin n) K} :
    p ∈ monomialSet K n ℓ ↔ ∃ m : Fin n →₀ ℕ, m.degree = ℓ ∧ p = monomial m 1 := by
  classical
  simp only [monomialSet, Finset.mem_image, mem_expSet_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩

theorem card_monomialSet (n ℓ : ℕ) :
    (monomialSet K n ℓ).card = monomialCount n ℓ := by
  classical
  unfold monomialSet
  rw [Finset.card_image_of_injective _ (fun m₁ m₂ h => by
    have := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff m₁) h
    simp only [coeff_monomial, ↓reduceIte] at this
    by_contra hne
    rw [ite_eq_right (fun h' => hne h'.symm)] at this
    exact one_ne_zero this), card_expSet]

/-- The finite set of all `k`-th order partial derivatives of a polynomial `P`. -/
noncomputable def pderivSet {n : ℕ} (k : ℕ) (P : MvPolynomial (Fin n) K) :
    Finset (MvPolynomial (Fin n) K) :=
  let _ := Classical.decEq K
  (Finset.univ : Finset (Sym (Fin n) k)).image fun s => pderivMultiset s.1 P

theorem mem_pderivSet_iff {n : ℕ} {k : ℕ} {P q : MvPolynomial (Fin n) K} :
    q ∈ pderivSet k P ↔
      ∃ X : Multiset (Fin n), Multiset.card X = k ∧ pderivMultiset X P = q := by
  classical
  simp only [pderivSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨s.1, s.2, rfl⟩
  · rintro ⟨X, hX, rfl⟩; exact ⟨⟨X, hX⟩, rfl⟩

theorem card_pderivSet_le {n : ℕ} (k : ℕ) (P : MvPolynomial (Fin n) K) :
    (pderivSet k P).card ≤ monomialCount n k := by
  classical
  unfold pderivSet
  calc ((Finset.univ : Finset (Sym (Fin n) k)).image fun s => pderivMultiset s.1 P).card
      ≤ (Finset.univ : Finset (Sym (Fin n) k)).card := Finset.card_image_le
    _ = monomialCount n k := by
        rw [Finset.card_univ, Sym.card_sym_eq_multichoose, Fintype.card_fin, monomialCount]

/-- Pointwise product of two finite sets of polynomials. -/
noncomputable def polySetMul {σ : Type*} (S T : Finset (MvPolynomial σ K)) :
    Finset (MvPolynomial σ K) :=
  let _ := Classical.decEq σ
  let _ := Classical.decEq K
  (S ×ˢ T).image fun pq => pq.1 * pq.2

theorem mem_polySetMul_iff {σ : Type*} {S T : Finset (MvPolynomial σ K)}
    {r : MvPolynomial σ K} :
    r ∈ polySetMul S T ↔ ∃ p ∈ S, ∃ q ∈ T, p * q = r := by
  classical
  simp only [polySetMul, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨p, q, ⟨hp, hq⟩, h⟩ => ⟨p, hp, q, hq, h⟩,
    fun ⟨p, hp, q, hq, h⟩ => ⟨p, q, ⟨hp, hq⟩, h⟩⟩

theorem card_polySetMul_le {σ : Type*} (S T : Finset (MvPolynomial σ K)) :
    (polySetMul S T).card ≤ S.card * T.card := by
  classical
  unfold polySetMul
  exact Finset.card_image_le.trans (Finset.card_product S T).le

/-- The shifted partial derivative subspace `⟨x^ℓ · ∂^k P⟩`. -/
noncomputable def shiftedPartialSpace {n : ℕ} (k ℓ : ℕ) (P : MvPolynomial (Fin n) K) :
    Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (polySetMul (monomialSet K n ℓ) (pderivSet k P) : Set (MvPolynomial (Fin n) K))

theorem shiftedPartialSpace_eq_span {n : ℕ} (k ℓ : ℕ) (P : MvPolynomial (Fin n) K) :
    shiftedPartialSpace k ℓ P =
      Submodule.span K
        (polySetMul (monomialSet K n ℓ) (pderivSet k P) : Set (MvPolynomial (Fin n) K)) := by
  rfl

theorem finiteDimensional_shiftedPartialSpace {n : ℕ} (k ℓ : ℕ) (P : MvPolynomial (Fin n) K) :
    FiniteDimensional K (shiftedPartialSpace k ℓ P) :=
  FiniteDimensional.span_of_finite K (polySetMul _ _).finite_toSet

/-- The shifted partials complexity measure `dim ⟨x^ℓ · ∂^k P⟩`. -/
noncomputable def shiftedPartialDim {n : ℕ} (k ℓ : ℕ) (P : MvPolynomial (Fin n) K) : ℕ :=
  Module.finrank K (shiftedPartialSpace k ℓ P)

theorem shiftedPartialDim_eq_finrank {n : ℕ} (k ℓ : ℕ) (P : MvPolynomial (Fin n) K) :
    shiftedPartialDim k ℓ P = Module.finrank K (shiftedPartialSpace k ℓ P) := by
  rfl

/-- The linear-projection partial derivative subspace `⟨π_A(∂^k P)⟩` for a matrix
`A : Matrix (Fin n) (Fin n₀) K`. -/
noncomputable def projPartialSpace {n n₀ : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n₀) K)
    (P : MvPolynomial (Fin n) K) : Submodule K (MvPolynomial (Fin n₀) K) :=
  Submodule.span K (linearSubst A '' (pderivSet k P : Set (MvPolynomial (Fin n) K)))

theorem projPartialSpace_eq_span {n n₀ : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n₀) K)
    (P : MvPolynomial (Fin n) K) :
    projPartialSpace k A P =
      Submodule.span K (linearSubst A '' (pderivSet k P : Set (MvPolynomial (Fin n) K))) := by
  rfl

theorem finiteDimensional_projPartialSpace {n n₀ : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n₀) K)
    (P : MvPolynomial (Fin n) K) :
    FiniteDimensional K (projPartialSpace k A P) :=
  FiniteDimensional.span_of_finite K ((pderivSet k P).finite_toSet.image _)

/-- The affine projections of partials measure `max_A dim ⟨π_A(∂^k P)⟩` over matrices
`A : Matrix (Fin n) (Fin n₀) K`. -/
noncomputable def affineProjPartialDim {n : ℕ} (k n₀ : ℕ) (P : MvPolynomial (Fin n) K) : ℕ :=
  sSup { d : ℕ | ∃ A : Matrix (Fin n) (Fin n₀) K,
    Module.finrank K (projPartialSpace k A P) = d }

theorem bddAbove_projPartialDim {n : ℕ} (k n₀ : ℕ) (P : MvPolynomial (Fin n) K) :
    BddAbove { d : ℕ | ∃ A : Matrix (Fin n) (Fin n₀) K,
      Module.finrank K (projPartialSpace k A P) = d } := by
  classical
  refine ⟨monomialCount n k, ?_⟩
  rintro d ⟨A, rfl⟩
  have hcoe : (linearSubst A '' (pderivSet k P : Set (MvPolynomial (Fin n) K))) =
      (((pderivSet k P).image (linearSubst A) : Finset (MvPolynomial (Fin n₀) K)) :
        Set (MvPolynomial (Fin n₀) K)) := by
    rw [Finset.coe_image]
  have hle : Module.finrank K (projPartialSpace k A P) ≤
      ((pderivSet k P).image (linearSubst A)).card := by
    rw [projPartialSpace, hcoe]
    exact finrank_span_finset_le_card (R := K) _
  exact hle.trans (Finset.card_image_le.trans (card_pderivSet_le k P))

theorem finrank_projPartialSpace_le_app {n : ℕ} (k n₀ : ℕ) (A : Matrix (Fin n) (Fin n₀) K)
    (P : MvPolynomial (Fin n) K) :
    Module.finrank K (projPartialSpace k A P) ≤ affineProjPartialDim k n₀ P :=
  le_csSup (bddAbove_projPartialDim k n₀ P) ⟨A, rfl⟩

theorem affineProjPartialDim_le_iff {n : ℕ} {k n₀ B : ℕ} {P : MvPolynomial (Fin n) K} :
    affineProjPartialDim k n₀ P ≤ B ↔
      ∀ A : Matrix (Fin n) (Fin n₀) K, Module.finrank K (projPartialSpace k A P) ≤ B := by
  constructor
  · intro h A
    exact (finrank_projPartialSpace_le_app k n₀ A P).trans h
  · intro h
    refine csSup_le ⟨Module.finrank K (projPartialSpace k (0 : Matrix (Fin n) (Fin n₀) K) P),
      0, rfl⟩ ?_
    rintro d ⟨A, rfl⟩
    exact h A

/-- The skewed partials complexity measure with respect to a distinguished variable set `Y`:
dimension of the span of `k`-th partial derivatives along `Y` evaluated at `Y = 0`. -/
noncomputable def skewedPartialDim {n : ℕ} (Y : Finset (Fin n)) (k : ℕ)
    (P : MvPolynomial (Fin n) K) : ℕ :=
  let zeroY : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
    aeval fun i => if i ∈ Y then (0 : MvPolynomial (Fin n) K) else X i
  let S : Set (MvPolynomial (Fin n) K) :=
    { q | ∃ X : Multiset (Fin n), Multiset.card X = k ∧ (∀ v ∈ X, v ∈ Y) ∧
      q = zeroY (pderivMultiset X P) }
  Module.finrank K (Submodule.span K S)

theorem skewedPartialDim_le_of_span_le {n : ℕ} (Y : Finset (Fin n)) (k : ℕ)
    (P : MvPolynomial (Fin n) K) {W : Submodule K (MvPolynomial (Fin n) K)}
    [FiniteDimensional K W]
    (hW : ∀ M : Multiset (Fin n), Multiset.card M = k → (∀ v ∈ M, v ∈ Y) →
      aeval (fun i => if i ∈ Y then (0 : MvPolynomial (Fin n) K) else X i)
        (pderivMultiset M P) ∈ W) :
    skewedPartialDim Y k P ≤ Module.finrank K W := by
  unfold skewedPartialDim
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro q ⟨M, hMk, hMY, rfl⟩
  exact hW M hMk hMY

private theorem finiteDimensional_sup {V : Type*} [AddCommGroup V] [Module K V]
    (U W : Submodule K V) [FiniteDimensional K U] [FiniteDimensional K W] :
    FiniteDimensional K ↥(U ⊔ W) := by
  let g : U × W →ₗ[K] V := U.subtype.coprod W.subtype
  have hrange : LinearMap.range g = U ⊔ W := by
    rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]
  have hfin : Module.Finite K (LinearMap.range g) := inferInstance
  rwa [hrange] at hfin

private theorem finrank_sup_le_add {V : Type*} [AddCommGroup V] [Module K V]
    (U W : Submodule K V) [FiniteDimensional K U] [FiniteDimensional K W] :
    Module.finrank K ↥(U ⊔ W) ≤ Module.finrank K U + Module.finrank K W :=
  Submodule.finrank_add_le_finrank_add_finrank U W

private theorem finiteDimensional_biSup {ι V : Type*} [AddCommGroup V] [Module K V]
    (s : Finset ι) (W : ι → Submodule K V) [∀ i, FiniteDimensional K (W i)] :
    FiniteDimensional K ↥(⨆ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), W i) = ⊥ := by simp
    rw [hbot]
    infer_instance
  | insert a s _ ih =>
    rw [Finset.iSup_insert]
    exact finiteDimensional_sup (W a) (⨆ i ∈ s, W i)

private theorem finrank_biSup_le_sum {ι V : Type*} [AddCommGroup V] [Module K V]
    (s : Finset ι) (W : ι → Submodule K V) [∀ i, FiniteDimensional K (W i)] :
    Module.finrank K ↥(⨆ i ∈ s, W i) ≤ ∑ i ∈ s, Module.finrank K (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), W i) = ⊥ := by simp
    rw [hbot, finrank_bot, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.iSup_insert]
    have : FiniteDimensional K ↥(⨆ i ∈ s, W i) := finiteDimensional_biSup s W
    exact (finrank_sup_le_add (W a) (⨆ i ∈ s, W i)).trans (Nat.add_le_add_left ih _)

/-- Submultiplicativity of span dimension under pointwise polynomial set multiplication:
`dim ⟨S · T⟩ ≤ dim ⟨S⟩ * dim ⟨T⟩`. -/
theorem finrank_span_polySetMul_le {σ : Type*} (S T : Finset (MvPolynomial σ K)) :
    Module.finrank K (Submodule.span K (polySetMul S T : Set (MvPolynomial σ K))) ≤
      Module.finrank K (Submodule.span K (S : Set (MvPolynomial σ K))) *
        Module.finrank K (Submodule.span K (T : Set (MvPolynomial σ K))) := by
  set U := Submodule.span K (S : Set (MvPolynomial σ K))
  set V := Submodule.span K (T : Set (MvPolynomial σ K))
  have hU : FiniteDimensional K U := FiniteDimensional.span_of_finite K S.finite_toSet
  have hV : FiniteDimensional K V := FiniteDimensional.span_of_finite K T.finite_toSet
  let b : U →ₗ[K] V →ₗ[K] MvPolynomial σ K :=
    LinearMap.mk₂ K (fun u v => (u : MvPolynomial σ K) * (v : MvPolynomial σ K))
      (fun u₁ u₂ v => add_mul _ _ _)
      (fun c u v => smul_mul_assoc c _ _)
      (fun u v₁ v₂ => mul_add _ _ _)
      (fun c u v => mul_smul_comm c _ _)
  let f : TensorProduct K U V →ₗ[K] MvPolynomial σ K := TensorProduct.lift b
  have hle : Submodule.span K (polySetMul S T : Set (MvPolynomial σ K)) ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    intro r hr
    rw [Finset.mem_coe, mem_polySetMul_iff] at hr
    obtain ⟨p, hp, q, hq, rfl⟩ := hr
    refine ⟨TensorProduct.tmul K ⟨p, Submodule.subset_span hp⟩ ⟨q, Submodule.subset_span hq⟩, ?_⟩
    simp [f, b]
  have hUV : FiniteDimensional K (TensorProduct K U V) := inferInstance
  have hrg : FiniteDimensional K (LinearMap.range f) := inferInstance
  calc Module.finrank K (Submodule.span K (polySetMul S T : Set (MvPolynomial σ K)))
      ≤ Module.finrank K (LinearMap.range f) := Submodule.finrank_mono hle
    _ ≤ Module.finrank K (TensorProduct K U V) := LinearMap.finrank_range_le f
    _ = Module.finrank K U * Module.finrank K V := Module.finrank_tensorProduct

/-- Subadditivity of `shiftedPartialDim` under linear combinations. -/
theorem shiftedPartialDim_linear_comb_le {n : ℕ} (k ℓ : ℕ) (c₁ c₂ : K)
    (P Q : MvPolynomial (Fin n) K) :
    shiftedPartialDim k ℓ (C c₁ * P + C c₂ * Q) ≤
      shiftedPartialDim k ℓ P + shiftedPartialDim k ℓ Q := by
  have : FiniteDimensional K (shiftedPartialSpace k ℓ P) :=
    finiteDimensional_shiftedPartialSpace k ℓ P
  have : FiniteDimensional K (shiftedPartialSpace k ℓ Q) :=
    finiteDimensional_shiftedPartialSpace k ℓ Q
  have hle : shiftedPartialSpace k ℓ (C c₁ * P + C c₂ * Q) ≤
      shiftedPartialSpace k ℓ P ⊔ shiftedPartialSpace k ℓ Q := by
    rw [shiftedPartialSpace_eq_span, Submodule.span_le]
    intro r hr
    rw [Finset.mem_coe, mem_polySetMul_iff] at hr
    obtain ⟨m, hm, d, hd, rfl⟩ := hr
    rw [mem_pderivSet_iff] at hd
    obtain ⟨X, hX, rfl⟩ := hd
    rw [map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, mul_add,
      mul_smul_comm, mul_smul_comm]
    refine Submodule.add_mem _ (Submodule.smul_mem _ c₁ ?_) (Submodule.smul_mem _ c₂ ?_)
    · exact Submodule.mem_sup_left (by
        rw [shiftedPartialSpace_eq_span]
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (mem_polySetMul_iff.mpr ⟨m, hm, pderivMultiset X P,
            mem_pderivSet_iff.mpr ⟨X, hX, rfl⟩, rfl⟩)))
    · exact Submodule.mem_sup_right (by
        rw [shiftedPartialSpace_eq_span]
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (mem_polySetMul_iff.mpr ⟨m, hm, pderivMultiset X Q,
            mem_pderivSet_iff.mpr ⟨X, hX, rfl⟩, rfl⟩)))
  simp only [shiftedPartialDim_eq_finrank]
  exact (Submodule.finrank_mono hle).trans (finrank_sup_le_add _ _)

theorem shiftedPartialDim_add_le {n : ℕ} (k ℓ : ℕ) (P Q : MvPolynomial (Fin n) K) :
    shiftedPartialDim k ℓ (P + Q) ≤ shiftedPartialDim k ℓ P + shiftedPartialDim k ℓ Q := by
  simpa using shiftedPartialDim_linear_comb_le k ℓ 1 1 P Q

theorem shiftedPartialDim_zero {n : ℕ} (k ℓ : ℕ) :
    shiftedPartialDim k ℓ (0 : MvPolynomial (Fin n) K) = 0 := by
  rw [shiftedPartialDim_eq_finrank, shiftedPartialSpace_eq_span]
  have hle : Submodule.span K (polySetMul (monomialSet K n ℓ)
      (pderivSet k (0 : MvPolynomial (Fin n) K)) : Set (MvPolynomial (Fin n) K)) ≤ ⊥ := by
    rw [Submodule.span_le]
    intro r hr
    rw [Finset.mem_coe, mem_polySetMul_iff] at hr
    obtain ⟨m, _, d, hd, rfl⟩ := hr
    rw [mem_pderivSet_iff] at hd
    obtain ⟨X, _, rfl⟩ := hd
    simp
  rw [le_bot_iff.mp hle, finrank_bot]

theorem shiftedPartialDim_sum_le {ι : Type*} {n : ℕ} (k ℓ : ℕ) (s : Finset ι)
    (P : ι → MvPolynomial (Fin n) K) :
    shiftedPartialDim k ℓ (∑ i ∈ s, P i) ≤ ∑ i ∈ s, shiftedPartialDim k ℓ (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shiftedPartialDim_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (shiftedPartialDim_add_le k ℓ _ _).trans (Nat.add_le_add_left ih _)

/-- Subadditivity of `affineProjPartialDim` under linear combinations. -/
theorem affineProjPartialDim_linear_comb_le {n : ℕ} (k n₀ : ℕ) (c₁ c₂ : K)
    (P Q : MvPolynomial (Fin n) K) :
    affineProjPartialDim k n₀ (C c₁ * P + C c₂ * Q) ≤
      affineProjPartialDim k n₀ P + affineProjPartialDim k n₀ Q := by
  rw [affineProjPartialDim_le_iff]
  intro A
  have : FiniteDimensional K (projPartialSpace k A P) :=
    finiteDimensional_projPartialSpace k A P
  have : FiniteDimensional K (projPartialSpace k A Q) :=
    finiteDimensional_projPartialSpace k A Q
  have hle : projPartialSpace k A (C c₁ * P + C c₂ * Q) ≤
      projPartialSpace k A P ⊔ projPartialSpace k A Q := by
    rw [projPartialSpace_eq_span, Submodule.span_le]
    rintro r ⟨d, hd, rfl⟩
    rw [Finset.mem_coe, mem_pderivSet_iff] at hd
    obtain ⟨X, hX, rfl⟩ := hd
    rw [map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, map_add, map_smul, map_smul]
    refine Submodule.add_mem _ (Submodule.smul_mem _ c₁ ?_) (Submodule.smul_mem _ c₂ ?_)
    · exact Submodule.mem_sup_left (by
        rw [projPartialSpace_eq_span]
        exact Submodule.subset_span
          ⟨pderivMultiset X P, Finset.mem_coe.mpr (mem_pderivSet_iff.mpr ⟨X, hX, rfl⟩), rfl⟩)
    · exact Submodule.mem_sup_right (by
        rw [projPartialSpace_eq_span]
        exact Submodule.subset_span
          ⟨pderivMultiset X Q, Finset.mem_coe.mpr (mem_pderivSet_iff.mpr ⟨X, hX, rfl⟩), rfl⟩)
  calc Module.finrank K (projPartialSpace k A (C c₁ * P + C c₂ * Q))
      ≤ Module.finrank K ↥(projPartialSpace k A P ⊔ projPartialSpace k A Q) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank K (projPartialSpace k A P) + Module.finrank K (projPartialSpace k A Q) :=
        finrank_sup_le_add _ _
    _ ≤ affineProjPartialDim k n₀ P + affineProjPartialDim k n₀ Q :=
        Nat.add_le_add (finrank_projPartialSpace_le_app k n₀ A P)
          (finrank_projPartialSpace_le_app k n₀ A Q)

theorem affineProjPartialDim_add_le {n : ℕ} (k n₀ : ℕ) (P Q : MvPolynomial (Fin n) K) :
    affineProjPartialDim k n₀ (P + Q) ≤
      affineProjPartialDim k n₀ P + affineProjPartialDim k n₀ Q := by
  simpa using affineProjPartialDim_linear_comb_le k n₀ 1 1 P Q

theorem affineProjPartialDim_zero {n : ℕ} (k n₀ : ℕ) :
    affineProjPartialDim k n₀ (0 : MvPolynomial (Fin n) K) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [affineProjPartialDim_le_iff]
  intro A
  have hle : projPartialSpace k A (0 : MvPolynomial (Fin n) K) ≤ ⊥ := by
    rw [projPartialSpace_eq_span, Submodule.span_le]
    rintro r ⟨d, hd, rfl⟩
    rw [Finset.mem_coe, mem_pderivSet_iff] at hd
    obtain ⟨X, _, rfl⟩ := hd
    simp
  rw [le_bot_iff.mp hle, finrank_bot]

theorem affineProjPartialDim_sum_le {ι : Type*} {n : ℕ} (k n₀ : ℕ) (s : Finset ι)
    (P : ι → MvPolynomial (Fin n) K) :
    affineProjPartialDim k n₀ (∑ i ∈ s, P i) ≤ ∑ i ∈ s, affineProjPartialDim k n₀ (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [affineProjPartialDim_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (affineProjPartialDim_add_le k n₀ _ _).trans (Nat.add_le_add_left ih _)

end ComplexityMeasures

/-! ### Structure of partial derivatives of products of homogeneous polynomials -/

section ProductDerivativeStructure

variable {K : Type*} [Field K] {n t k : ℕ}

/-- Linear trade-off inequality relating the split derivative order `k₀` and remaining degree `ℓ₀`
of a derivative allocation `ks` on a degree sequence `ds` to `residue k ds`. -/
theorem residue_linear_combination_bound {t k : ℕ} {ds ks : Fin t → ℕ}
    (hkd : k < ∑ i, ds i) (hks : ∑ i, ks i = k)
    (hkle : ∀ i, (∑ j, ds j) * ks i > k * ds i → ks i ≤ ds i) :
    let d := ∑ j, ds j
    let S := Finset.univ.filter fun i : Fin t => d * ks i ≤ k * ds i
    let k₀ := ∑ i ∈ S, ks i
    let ℓ₀ := ∑ i ∈ Sᶜ, (ds i - ks i)
    k₀ ≤ k ∧ ℓ₀ ≤ d - k ∧
      (k₀ : ℝ) + (k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ) ≤ (k : ℝ) - residue k ds := by
  classical
  dsimp only
  set d := ∑ j, ds j with hd_def
  set S := Finset.univ.filter fun i : Fin t => d * ks i ≤ k * ds i
  set k₀ := ∑ i ∈ S, ks i
  set ℓ₀ := ∑ i ∈ Sᶜ, (ds i - ks i)
  have hd_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le k) hkd
  have hdR_pos : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hdk_pos : 0 < d - k := Nat.sub_pos_of_lt hkd
  have hdkR_pos : (0 : ℝ) < (d - k : ℕ) := by exact_mod_cast hdk_pos
  have hle_S : ∀ i ∈ S, ks i ≤ ds i := by
    intro i hi
    have h1 : d * ks i ≤ k * ds i := (Finset.mem_filter.mp hi).2
    have h2 : k * ds i ≤ d * ds i := Nat.mul_le_mul_right _ hkd.le
    exact Nat.le_of_mul_le_mul_left (h1.trans h2) hd_pos
  have hle_Sc : ∀ i ∈ Sᶜ, ks i ≤ ds i := by
    intro i hi
    have hnot : ¬ (d * ks i ≤ k * ds i) := by
      simpa [S, Finset.mem_compl, Finset.mem_filter] using hi
    exact hkle i (Nat.lt_of_not_ge hnot)
  have hle_all : ∀ i : Fin t, ks i ≤ ds i := fun i =>
    if h : i ∈ S then hle_S i h else hle_Sc i (Finset.mem_compl.mpr h)
  have hk₀_le : k₀ ≤ k := by
    rw [← hks]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hℓ₀_le : ℓ₀ ≤ d - k := by
    have hsum_all : ∑ i : Fin t, (ds i - ks i) = d - k := by
      have h1 : ∑ i : Fin t, ((ds i - ks i) + ks i) = d := by
        calc ∑ i : Fin t, ((ds i - ks i) + ks i) = ∑ i : Fin t, ds i :=
              Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle_all i)
          _ = d := rfl
      rw [Finset.sum_add_distrib, hks] at h1
      omega
    rw [← hsum_all]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  refine ⟨hk₀_le, hℓ₀_le, ?_⟩
  have hres := residue_le_half_sum_abs k ds (fun i => (ks i : ℤ))
  have hk_split : (k : ℝ) - (k₀ : ℝ) = ∑ i ∈ Sᶜ, (ks i : ℝ) := by
    have h1 : k₀ + ∑ i ∈ Sᶜ, ks i = k := by
      rw [← hks]; exact Finset.sum_add_sum_compl S ks
    have h1R : (k₀ : ℝ) + ∑ i ∈ Sᶜ, (ks i : ℝ) = (k : ℝ) := by exact_mod_cast h1
    linarith
  have hℓ₀_cast : (ℓ₀ : ℝ) = ∑ i ∈ Sᶜ, ((ds i : ℝ) - (ks i : ℝ)) := by
    simp only [ℓ₀, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact Nat.cast_sub (hle_Sc i hi)
  have hdkR : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub hkd.le
  have hstep1 :
      (k : ℝ) - (k₀ : ℝ) - (k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ) =
        ((d : ℝ) / ((d - k : ℕ) : ℝ)) *
          ∑ i ∈ Sᶜ, ((ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)) := by
    rw [hk_split, hℓ₀_cast, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdkR]
    have hdk_ne : (d : ℝ) - (k : ℝ) ≠ 0 := by rw [← hdkR]; exact hdkR_pos.ne'
    field_simp [hdR_pos.ne', hdk_ne]
    ring
  have hSc_pos : ∀ i ∈ Sᶜ, 0 ≤ (ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ) := by
    intro i hi
    have hnot : ¬ (d * ks i ≤ k * ds i) := by
      simpa [S, Finset.mem_compl, Finset.mem_filter] using hi
    have hlt : k * ds i < d * ks i := Nat.lt_of_not_ge hnot
    have hltR : (k : ℝ) * (ds i : ℝ) < (d : ℝ) * (ks i : ℝ) := by exact_mod_cast hlt
    have hdiv : (k : ℝ) / (d : ℝ) * (ds i : ℝ) < (ks i : ℝ) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hdR_pos]; linarith
    linarith
  have hS_nonpos : ∀ i ∈ S, (ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ) ≤ 0 := by
    intro i hi
    have hle : d * ks i ≤ k * ds i := (Finset.mem_filter.mp hi).2
    have hleR : (d : ℝ) * (ks i : ℝ) ≤ (k : ℝ) * (ds i : ℝ) := by exact_mod_cast hle
    have hdiv : (ks i : ℝ) ≤ (k : ℝ) / (d : ℝ) * (ds i : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hdR_pos]; linarith
    linarith
  have hsum_zero : ∑ i : Fin t, ((ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ i : Fin t, (ks i : ℝ) = (k : ℝ) := by exact_mod_cast hks
    have h2 : ∑ i : Fin t, (ds i : ℝ) = (d : ℝ) := by exact_mod_cast hd_def.symm
    rw [h1, h2, div_mul_cancel₀ _ hdR_pos.ne', sub_self]
  have hhalf_abs :
      ∑ i ∈ Sᶜ, ((ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)) =
        (1 / 2 : ℝ) * ∑ i : Fin t, |(ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)| := by
    have hsplit :
        ∑ i ∈ S, ((ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)) +
          ∑ i ∈ Sᶜ, ((ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)) = 0 := by
      rw [Finset.sum_add_sum_compl, hsum_zero]
    have habs_split :
        ∑ i : Fin t, |(ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)| =
          ∑ i ∈ S, -((ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)) +
            ∑ i ∈ Sᶜ, ((ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)) := by
      rw [← Finset.sum_add_sum_compl S]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => abs_of_nonpos (hS_nonpos i hi)
      · refine Finset.sum_congr rfl fun i hi => abs_of_nonneg (hSc_pos i hi)
    rw [habs_split, Finset.sum_neg_distrib]
    linarith
  have hd_ge_dk : (1 : ℝ) ≤ (d : ℝ) / ((d - k : ℕ) : ℝ) := by
    rw [one_le_div hdkR_pos, hdkR]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsum_nonneg : 0 ≤ ∑ i ∈ Sᶜ, ((ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)) :=
    Finset.sum_nonneg hSc_pos
  have hge :
      (1 / 2 : ℝ) * ∑ i : Fin t, |(ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)| ≤
        (k : ℝ) - (k₀ : ℝ) - (k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ) := by
    rw [hstep1, ← hhalf_abs]
    nlinarith
  have hres' : residue k ds ≤
      (1 / 2 : ℝ) * ∑ i : Fin t, |(ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)| := by
    simpa [hd_def] using hres
  linarith

private noncomputable def largePartialMaps (k : ℕ) (ds : Fin t → ℕ)
    (A : Finset (Fin t)) (P : Finset (Fin k)) : Finset (Fin t → Finset (Fin k)) :=
  let _ := Classical.decEq (Fin t → Finset (Fin k))
  (Fintype.piFinset fun i : Fin t =>
    if i ∈ A then P.powerset.filter (fun s => k * ds i < (∑ j, ds j) * s.card) else {∅})

private noncomputable def polyR (k : ℕ) (ds : Fin t → ℕ) (Q : Fin t → MvPolynomial (Fin n) K)
    (μ : Fin k → Fin n) (S : Finset (Fin t)) (κtilde : Fin t → Finset (Fin k)) :
    MvPolynomial (Fin n) K :=
  let _ := Classical.decPred fun κ : Fin t → Finset (Fin k) =>
    IsFinsetPartition Finset.univ Finset.univ κ ∧
      (∀ i ∈ Sᶜ, κ i = κtilde i) ∧
      (∀ i ∈ S, (∑ j, ds j) * (κ i).card ≤ k * ds i)
  ∑ κ ∈ (Fintype.piFinset fun _ : Fin t => (Finset.univ : Finset (Fin k)).powerset).filter
      (fun κ =>
        IsFinsetPartition Finset.univ Finset.univ κ ∧
        (∀ i ∈ Sᶜ, κ i = κtilde i) ∧
        (∀ i ∈ S, (∑ j, ds j) * (κ i).card ≤ k * ds i)),
    ∏ i : Fin t, pderivMultiset ((κ i).val.map μ) (Q i)

private noncomputable def polyU (Q : Fin t → MvPolynomial (Fin n) K) (μ : Fin k → Fin n)
    (S : Finset (Fin t)) (κtilde : Fin t → Finset (Fin k)) :
    MvPolynomial (Fin n) K :=
  let P_S : Finset (Fin k) := Finset.univ \ Sᶜ.biUnion κtilde
  pderivMultiset (P_S.val.map μ) (∏ i ∈ S, Q i) *
    ∏ i ∈ Sᶜ, pderivMultiset ((κtilde i).val.map μ) (Q i)

private theorem pderiv_prod_eq_sum_polyR (ds : Fin t → ℕ) (Q : Fin t → MvPolynomial (Fin n) K)
    (μ : Fin k → Fin n) :
    pderivMultiset (Finset.univ.val.map μ) (∏ i : Fin t, Q i) =
      ∑ S : Finset (Fin t),
        ∑ κtilde ∈ largePartialMaps k ds Sᶜ Finset.univ,
          polyR k ds Q μ S κtilde := by
  classical
  rw [pderivMultiset_finset_prod_partitions Finset.univ μ Finset.univ Q]
  set d := ∑ j, ds j with hd_def
  let allParts := (Fintype.piFinset fun _ : Fin t => (Finset.univ : Finset (Fin k)).powerset).filter
    (IsFinsetPartition Finset.univ Finset.univ)
  let partOf : (Fin t → Finset (Fin k)) →
      Σ S : Finset (Fin t), Fin t → Finset (Fin k) :=
    fun κ =>
      let S := Finset.univ.filter fun i : Fin t => d * (κ i).card ≤ k * ds i
      ⟨S, fun i => if i ∈ Sᶜ then κ i else ∅⟩
  simp only [polyR, ← hd_def]
  have hrhs :
      ∑ S : Finset (Fin t), ∑ κtilde ∈ largePartialMaps k ds Sᶜ Finset.univ,
        ∑ κ ∈ (Fintype.piFinset fun _ : Fin t => (Finset.univ : Finset (Fin k)).powerset).filter
          (fun κ => IsFinsetPartition Finset.univ Finset.univ κ ∧
            (∀ i ∈ Sᶜ, κ i = κtilde i) ∧ (∀ i ∈ S, d * (κ i).card ≤ k * ds i)),
          ∏ i : Fin t, pderivMultiset ((κ i).val.map μ) (Q i) =
      ∑ κ ∈ allParts, ∏ i : Fin t, pderivMultiset ((κ i).val.map μ) (Q i) := by
    have hinner : ∀ S : Finset (Fin t), ∀ κtilde ∈ largePartialMaps k ds Sᶜ Finset.univ,
        (Fintype.piFinset fun _ : Fin t => (Finset.univ : Finset (Fin k)).powerset).filter
          (fun κ => IsFinsetPartition Finset.univ Finset.univ κ ∧
            (∀ i ∈ Sᶜ, κ i = κtilde i) ∧ (∀ i ∈ S, d * (κ i).card ≤ k * ds i)) =
        allParts.filter (fun κ => partOf κ = ⟨S, κtilde⟩) := by
      intro S κtilde hκt
      simp only [largePartialMaps, Fintype.mem_piFinset, ← hd_def] at hκt
      ext κ
      simp only [allParts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset]
      constructor
      · rintro ⟨hsub, hpart, hext, hle⟩
        refine ⟨⟨hsub, hpart⟩, ?_⟩
        have hS : Finset.univ.filter (fun i : Fin t => d * (κ i).card ≤ k * ds i) = S := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hi
            by_contra hni
            have hmem := hκt i
            have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hni
            simp only [hi', ↓reduceIte, Finset.mem_filter] at hmem
            rw [hext i hi'] at hi
            omega
          · exact hle i
        refine Sigma.ext hS ?_
        apply heq_of_eq
        funext i
        dsimp only [partOf]
        rw [hS]
        by_cases hi : i ∈ Sᶜ
        · simp only [hi, ↓reduceIte]; exact hext i hi
        · simp only [hi, ↓reduceIte]
          have hmem := hκt i
          simp only [hi, ↓reduceIte, Finset.mem_singleton] at hmem
          exact hmem.symm
      · rintro ⟨⟨hsub, hpart⟩, heq⟩
        have hS : Finset.univ.filter (fun i : Fin t => d * (κ i).card ≤ k * ds i) = S :=
          congrArg Sigma.fst heq
        have hfun : (fun i => if i ∈ Sᶜ then κ i else ∅) = κtilde := by
          have h2 := congrArg Sigma.snd heq
          dsimp only [partOf] at h2
          rw [hS] at h2
          exact h2
        refine ⟨hsub, hpart, ?_, ?_⟩
        · intro i hi
          have := congrFun hfun i
          simpa [hi] using this
        · intro i hi
          rw [← hS, Finset.mem_filter] at hi
          exact hi.2
    calc _ = ∑ S : Finset (Fin t), ∑ κtilde ∈ largePartialMaps k ds Sᶜ Finset.univ,
            ∑ κ ∈ allParts.filter (fun κ => partOf κ = ⟨S, κtilde⟩),
              ∏ i : Fin t, pderivMultiset ((κ i).val.map μ) (Q i) := by
            refine Finset.sum_congr rfl fun S _ =>
              Finset.sum_congr rfl fun κtilde hκt => by rw [hinner S κtilde hκt]
      _ = ∑ p ∈ (Finset.univ : Finset (Finset (Fin t))).sigma
              (fun S => largePartialMaps k ds Sᶜ Finset.univ),
            ∑ κ ∈ allParts.filter (fun κ => partOf κ = p),
              ∏ i : Fin t, pderivMultiset ((κ i).val.map μ) (Q i) := by
            rw [Finset.sum_sigma]
      _ = ∑ κ ∈ allParts, ∏ i : Fin t, pderivMultiset ((κ i).val.map μ) (Q i) := by
            refine Finset.sum_fiberwise_of_maps_to (fun κ _ => ?_) _
            rw [Finset.mem_sigma]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp only [largePartialMaps, partOf, Fintype.mem_piFinset]
            intro i
            by_cases hi : i ∈ (Finset.univ.filter fun j : Fin t => d * (κ j).card ≤ k * ds j)ᶜ
            · simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_powerset]
              refine ⟨Finset.subset_univ _, ?_⟩
              simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
                not_le] at hi
              exact hi
            · simp only [hi, ↓reduceIte, Finset.mem_singleton]
  exact hrhs.symm

private theorem polyR_eq_polyU_sub_sum (ds : Fin t → ℕ) (Q : Fin t → MvPolynomial (Fin n) K)
    (μ : Fin k → Fin n) (S : Finset (Fin t)) (κtilde : Fin t → Finset (Fin k))
    (_hκt : κtilde ∈ largePartialMaps k ds Sᶜ Finset.univ)
    (hdisj : (Sᶜ : Set (Fin t)).PairwiseDisjoint κtilde) :
    let P_S : Finset (Fin k) := Finset.univ \ Sᶜ.biUnion κtilde
    polyR k ds Q μ S κtilde =
      polyU Q μ S κtilde -
        ∑ T ∈ S.ssubsets,
          ∑ κ'' ∈ largePartialMaps k ds (S \ T) P_S,
            polyR k ds Q μ T (fun i => if i ∈ S \ T then κ'' i else κtilde i) := by
  classical
  dsimp only
  set d := ∑ j, ds j with hd_def
  set P_S : Finset (Fin k) := Finset.univ \ Sᶜ.biUnion κtilde
  suffices hU : polyU Q μ S κtilde =
      ∑ T ∈ S.powerset,
        ∑ κ'' ∈ largePartialMaps k ds (S \ T) P_S,
          polyR k ds Q μ T (fun i => if i ∈ S \ T then κ'' i else κtilde i) by
    have hsplit :
        ∑ T ∈ S.powerset,
          ∑ κ'' ∈ largePartialMaps k ds (S \ T) P_S,
            polyR k ds Q μ T (fun i => if i ∈ S \ T then κ'' i else κtilde i) =
        polyR k ds Q μ S κtilde +
          ∑ T ∈ S.ssubsets,
            ∑ κ'' ∈ largePartialMaps k ds (S \ T) P_S,
              polyR k ds Q μ T (fun i => if i ∈ S \ T then κ'' i else κtilde i) := by
      have hpow : S.powerset = insert S S.ssubsets := by
        ext T
        simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_ssubsets]
        exact ⟨fun h => eq_or_ssubset_of_subset h, fun h => h.elim (· ▸ subset_rfl) le_of_lt⟩
      have hnot : S ∉ S.ssubsets := by simp
      rw [hpow, Finset.sum_insert hnot]
      congr 1
      have huniq : largePartialMaps k ds (S \ S) P_S = {fun _ => ∅} := by
        ext κ''
        simp [largePartialMaps, funext_iff]
      rw [huniq, Finset.sum_singleton]
      simp
    rw [hU, hsplit]
    ring
  rw [polyU, pderivMultiset_finset_prod_partitions P_S μ S Q, Finset.sum_mul]
  let subParts := (Fintype.piFinset fun _ : Fin t => P_S.powerset).filter (IsFinsetPartition P_S S)
  let partOfSub : (Fin t → Finset (Fin k)) →
      Σ T : Finset (Fin t), Fin t → Finset (Fin k) :=
    fun κ' =>
      let T := S.filter fun i : Fin t => d * (κ' i).card ≤ k * ds i
      ⟨T, fun i => if i ∈ S \ T then κ' i else ∅⟩
  have hinner : ∀ T ∈ S.powerset, ∀ κ'' ∈ largePartialMaps k ds (S \ T) P_S,
      polyR k ds Q μ T (fun i => if i ∈ S \ T then κ'' i else κtilde i) =
      ∑ κ' ∈ subParts.filter (fun κ' => partOfSub κ' = ⟨T, κ''⟩),
        (∏ i ∈ S, pderivMultiset ((κ' i).val.map μ) (Q i)) *
          ∏ i ∈ Sᶜ, pderivMultiset ((κtilde i).val.map μ) (Q i) := by
    intro T hTS κ'' hκ''
    rw [Finset.mem_powerset] at hTS
    simp only [largePartialMaps, Fintype.mem_piFinset, ← hd_def] at hκ''
    rw [polyR]
    simp only [← hd_def]
    refine Finset.sum_nbij'
      (fun κ i => if i ∈ S then κ i else ∅)
      (fun κ' i => if i ∈ S then κ' i else κtilde i) ?_ ?_ ?_ ?_ ?_
    · intro κ hκ
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset] at hκ
      obtain ⟨_, ⟨_, hdisjκ, hunionκ⟩, hext, hle⟩ := hκ
      have hκ_on_Sc : ∀ i ∈ Sᶜ, κ i = κtilde i := by
        intro i hi
        have hiT : i ∈ Tᶜ := by
          simp only [Finset.mem_compl] at hi ⊢
          exact fun h => hi (hTS h)
        have hnotST : i ∉ S \ T := by
          simp only [Finset.mem_sdiff, Finset.mem_compl] at hi ⊢
          exact fun h => hi h.1
        simpa [hnotST] using hext i hiT
      have hκ_sub_PS : ∀ i ∈ S, κ i ⊆ P_S := by
        intro i hi x hx
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ x, ?_⟩
        rw [Finset.mem_biUnion]
        rintro ⟨j, hj, hxj⟩
        have hne : i ≠ j := fun h => Finset.mem_compl.mp hj (h ▸ hi)
        rw [← hκ_on_Sc j hj] at hxj
        exact Finset.disjoint_left.mp (hdisjκ (Finset.mem_univ i) (Finset.mem_univ j) hne) hx hxj
      have hpartSub : IsFinsetPartition P_S S (fun i => if i ∈ S then κ i else ∅) := by
        refine ⟨fun i hi => by simp [hi], ?_, ?_⟩
        · intro i hi j hj hij
          simp only [Finset.mem_coe] at hi hj
          change Disjoint (if i ∈ S then κ i else ∅) (if j ∈ S then κ j else ∅)
          simp only [hi, hj, ↓reduceIte]
          exact hdisjκ (Finset.mem_univ i) (Finset.mem_univ j) hij
        · ext x
          simp only [P_S, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, hxi⟩
            simp only [hi, ↓reduceIte] at hxi
            exact Finset.mem_biUnion.not.mp (Finset.mem_sdiff.mp (hκ_sub_PS i hi hxi)).2
          · intro hxnot
            have hxU : x ∈ (Finset.univ : Finset (Fin t)).biUnion κ := by
              rw [hunionκ]; exact Finset.mem_univ x
            obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxU
            have hiS : i ∈ S := by
              by_contra hni
              have hiSc : i ∈ Sᶜ := Finset.mem_compl.mpr hni
              exact hxnot ⟨i, hiSc, hκ_on_Sc i hiSc ▸ hxi⟩
            exact ⟨i, hiS, by simp [hiS, hxi]⟩
      have hT_eq : S.filter (fun i => d * (if i ∈ S then κ i else ∅).card ≤ k * ds i) = T := by
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hiS, hle'⟩
          simp only [hiS, ↓reduceIte] at hle'
          by_contra hiT
          have hiST : i ∈ S \ T := Finset.mem_sdiff.mpr ⟨hiS, hiT⟩
          have hiTc : i ∈ Tᶜ := Finset.mem_compl.mpr hiT
          have h1 := hext i hiTc
          simp only [hiST, ↓reduceIte] at h1
          have h2 := hκ'' i
          simp only [hiST, ↓reduceIte, Finset.mem_filter] at h2
          rw [h1] at hle'
          omega
        · intro hiT
          refine ⟨hTS hiT, ?_⟩
          simp only [hTS hiT, ↓reduceIte]
          exact hle i hiT
      simp only [subParts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset]
      refine ⟨⟨fun i => if hi : i ∈ S then by simp only [hi, ↓reduceIte]; exact hκ_sub_PS i hi
          else by simp only [hi, ↓reduceIte]; exact Finset.empty_subset _, hpartSub⟩, ?_⟩
      refine Sigma.ext hT_eq ?_
      apply heq_of_eq
      funext i
      dsimp only [partOfSub]
      rw [hT_eq]
      by_cases hi : i ∈ S \ T
      · have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
        have hiTc : i ∈ Tᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
        simp only [hi, hiS, ↓reduceIte]
        simpa [hi] using hext i hiTc
      · simp only [hi, ↓reduceIte]
        have h2 := hκ'' i
        simp only [hi, ↓reduceIte, Finset.mem_singleton] at h2
        exact h2.symm
    · intro κ' hκ'
      simp only [subParts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset] at hκ'
      obtain ⟨⟨hsub', ⟨hzero', hdisj', hunion'⟩⟩, heq⟩ := hκ'
      have hT_eq : S.filter (fun i => d * (κ' i).card ≤ k * ds i) = T := congrArg Sigma.fst heq
      have hfun : (fun i => if i ∈ S \ T then κ' i else ∅) = κ'' := by
        have h2 := congrArg Sigma.snd heq
        dsimp only [partOfSub] at h2
        rw [hT_eq] at h2
        exact h2
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset]
      refine ⟨fun _ => Finset.subset_univ _, ⟨fun _ h => absurd (Finset.mem_univ _) h, ?_, ?_⟩,
        ?_, ?_⟩
      · intro i _ j _ hij
        change Disjoint (if i ∈ S then κ' i else κtilde i) (if j ∈ S then κ' j else κtilde j)
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
        · simp only [hi, hj, ↓reduceIte]; exact hdisj' hi hj hij
        · simp only [hi, hj, ↓reduceIte]
          rw [Finset.disjoint_left]
          intro x hxi hxj
          have h1 := hsub' i hxi
          rw [Finset.mem_sdiff] at h1
          exact h1.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_compl.mpr hj, hxj⟩)
        · simp only [hi, hj, ↓reduceIte]
          rw [Finset.disjoint_left]
          intro x hxi hxj
          have h1 := hsub' j hxj
          rw [Finset.mem_sdiff] at h1
          exact h1.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_compl.mpr hi, hxi⟩)
        · simp only [hi, hj, ↓reduceIte]
          exact hdisj (by simpa using hi) (by simpa using hj) hij
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        by_cases hx : x ∈ Sᶜ.biUnion κtilde
        · obtain ⟨i, hiSc, hxi⟩ := Finset.mem_biUnion.mp hx
          have hni : i ∉ S := Finset.mem_compl.mp hiSc
          exact ⟨i, by simp [hni, hxi]⟩
        · have hxPS : x ∈ P_S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
          rw [← hunion', Finset.mem_biUnion] at hxPS
          obtain ⟨i, hiS, hxi⟩ := hxPS
          exact ⟨i, by simp [hiS, hxi]⟩
      · intro i hiTc
        by_cases hiS : i ∈ S
        · have hiST : i ∈ S \ T := Finset.mem_sdiff.mpr ⟨hiS, Finset.mem_compl.mp hiTc⟩
          simp only [hiS, hiST, ↓reduceIte]
          have := congrFun hfun i
          simpa [hiST] using this
        · have hnotST : i ∉ S \ T := fun h => hiS (Finset.mem_sdiff.mp h).1
          simp only [hiS, hnotST, ↓reduceIte]
      · intro i hiT
        simp only [hTS hiT, ↓reduceIte]
        rw [← hT_eq, Finset.mem_filter] at hiT
        exact hiT.2
    · intro κ hκ
      simp only [Finset.mem_filter] at hκ
      funext i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have hiTc : i ∈ Tᶜ := Finset.mem_compl.mpr fun h => hi (hTS h)
        have hnotST : i ∉ S \ T := fun h => hi (Finset.mem_sdiff.mp h).1
        simpa [hnotST] using (hκ.2.2.1 i hiTc).symm
    · intro κ' hκ'
      simp only [subParts, Finset.mem_filter] at hκ'
      funext i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, hκ'.1.2.1 i hi]
    · intro κ hκ
      simp only [Finset.mem_filter] at hκ
      rw [← Finset.prod_mul_prod_compl S]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by simp [hi]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hiTc : i ∈ Tᶜ := Finset.mem_compl.mpr fun h => (Finset.mem_compl.mp hi) (hTS h)
        have hnotST : i ∉ S \ T := fun h => (Finset.mem_compl.mp hi) (Finset.mem_sdiff.mp h).1
        have h1 := hκ.2.2.1 i hiTc
        simp only [hnotST, ↓reduceIte] at h1
        rw [h1]
  calc ∑ κ' ∈ subParts,
        (∏ i ∈ S, pderivMultiset ((κ' i).val.map μ) (Q i)) *
          ∏ i ∈ Sᶜ, pderivMultiset ((κtilde i).val.map μ) (Q i)
      = ∑ p ∈ S.powerset.sigma (fun T => largePartialMaps k ds (S \ T) P_S),
          ∑ κ' ∈ subParts.filter (fun κ' => partOfSub κ' = p),
            (∏ i ∈ S, pderivMultiset ((κ' i).val.map μ) (Q i)) *
              ∏ i ∈ Sᶜ, pderivMultiset ((κtilde i).val.map μ) (Q i) := by
          symm
          refine Finset.sum_fiberwise_of_maps_to (fun κ' hκ' => ?_) _
          simp only [subParts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset] at hκ'
          rw [Finset.mem_sigma]
          refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ S), ?_⟩
          simp only [largePartialMaps, partOfSub, Fintype.mem_piFinset]
          intro i
          by_cases hi : i ∈ S \ S.filter (fun j : Fin t => d * (κ' j).card ≤ k * ds j)
          · simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨hκ'.1 i, ?_⟩
            simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hi
            exact hi.2 hi.1
          · simp only [hi, ↓reduceIte, Finset.mem_singleton]
    _ = ∑ T ∈ S.powerset, ∑ κ'' ∈ largePartialMaps k ds (S \ T) P_S,
          ∑ κ' ∈ subParts.filter (fun κ' => partOfSub κ' = ⟨T, κ''⟩),
            (∏ i ∈ S, pderivMultiset ((κ' i).val.map μ) (Q i)) *
              ∏ i ∈ Sᶜ, pderivMultiset ((κtilde i).val.map μ) (Q i) := by
          rw [Finset.sum_sigma]
    _ = _ := by
          refine Finset.sum_congr rfl fun T hT =>
            Finset.sum_congr rfl fun κ'' hκ'' => (hinner T hT κ'' hκ'').symm

/-- Feasible parameter pairs `(k₀, ℓ₀)` for covering the `k`-th partial derivatives of a product
of homogeneous polynomials of degrees `ds`: `k₀ ≤ k`, `ℓ₀ ≤ d - k`, and
`k₀ + (k / (d - k)) * ℓ₀ ≤ k - residue k ds`. -/
@[expose]
def FeasibleShiftPair (k : ℕ) {t : ℕ} (ds : Fin t → ℕ) (k₀ ℓ₀ : ℕ) : Prop :=
  let d := ∑ j, ds j
  k₀ ≤ k ∧ ℓ₀ ≤ d - k ∧
    (k₀ : ℝ) + (k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ) ≤ (k : ℝ) - residue k ds

theorem feasibleShiftPair_zero {k t : ℕ} {ds : Fin t → ℕ} (hkd : k < ∑ j, ds j) :
    FeasibleShiftPair k ds 0 0 := by
  have hd : 0 < ∑ j, ds j := lt_of_le_of_lt (Nat.zero_le k) hkd
  refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
  have hres := residue_le_half_k k ds hd
  simp only [Nat.cast_zero, mul_zero, add_zero]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Covering subspace generated by shifted partial spaces of subproducts at feasible pairs. -/
noncomputable def productDerivCoverSpace (k : ℕ) (ds : Fin t → ℕ)
    (Q : Fin t → MvPolynomial (Fin n) K) : Submodule K (MvPolynomial (Fin n) K) :=
  ⨆ (S : Finset (Fin t)),
    ⨆ (p : { p : ℕ × ℕ // FeasibleShiftPair k ds p.1 p.2 }),
      shiftedPartialSpace p.1.1 p.1.2 (∏ i ∈ S, Q i)

/-- Structural containment for the partial-derivative space of a product of homogeneous
polynomials: for homogeneous `Q₁, …, Qₜ` of degrees `ds` with `k < ∑ ds`, the span of `∂^k (∏ Qᵢ)`
lies inside `productDerivCoverSpace k ds Q`. -/
theorem span_pderivSet_prod_le {ds : Fin t → ℕ} {Q : Fin t → MvPolynomial (Fin n) K}
    (hQ : ∀ i, (Q i).IsHomogeneous (ds i)) (hkd : k < ∑ j, ds j) :
    Submodule.span K (pderivSet k (∏ i : Fin t, Q i) : Set (MvPolynomial (Fin n) K)) ≤
      productDerivCoverSpace k ds Q := by
  classical
  set d := ∑ j, ds j with hd_def
  set V := productDerivCoverSpace k ds Q
  have hR_mem : ∀ (m : ℕ) (μ : Fin k → Fin n) (S : Finset (Fin t)), S.card = m →
      ∀ κtilde ∈ largePartialMaps k ds Sᶜ Finset.univ,
        polyR k ds Q μ S κtilde ∈ V := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro μ S hSm κtilde hκt
      by_cases hnonempty : ∃ κ : Fin t → Finset (Fin k),
          IsFinsetPartition Finset.univ Finset.univ κ ∧
          (∀ i ∈ Sᶜ, κ i = κtilde i) ∧
          (∀ i ∈ S, d * (κ i).card ≤ k * ds i)
      · obtain ⟨κ₀, hpart₀, hext₀, hle₀⟩ := hnonempty
        have hdisj : (Sᶜ : Set (Fin t)).PairwiseDisjoint κtilde := by
          intro i hi j hj hij
          have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr (by simpa using hi)
          have hj' : j ∈ Sᶜ := Finset.mem_compl.mpr (by simpa using hj)
          change Disjoint (κtilde i) (κtilde j)
          rw [← hext₀ i hi', ← hext₀ j hj']
          exact hpart₀.2.1 (Finset.mem_univ i) (Finset.mem_univ j) hij
        rw [polyR_eq_polyU_sub_sum ds Q μ S κtilde hκt hdisj]
        refine Submodule.sub_mem V ?_ (Submodule.sum_mem V fun T hT =>
          Submodule.sum_mem V fun κ'' hκ'' => ?_)
        · set P_S : Finset (Fin k) := Finset.univ \ Sᶜ.biUnion κtilde
          have hPS_eq : P_S = S.biUnion κ₀ := by
            ext x
            simp only [P_S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
            constructor
            · intro hnot
              have hx : x ∈ (Finset.univ : Finset (Fin t)).biUnion κ₀ := by
                rw [hpart₀.2.2]; exact Finset.mem_univ x
              obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
              have hiS : i ∈ S := by
                by_contra hni
                exact hnot ⟨i, Finset.mem_compl.mpr hni, hext₀ i (Finset.mem_compl.mpr hni) ▸ hxi⟩
              exact ⟨i, hiS, hxi⟩
            · rintro ⟨i, hiS, hxi⟩ ⟨j, hjSc, hxj⟩
              have hij : i ≠ j := fun h => (Finset.mem_compl.mp hjSc) (h ▸ hiS)
              rw [← hext₀ j hjSc] at hxj
              exact Finset.disjoint_left.mp (hpart₀.2.1 (Finset.mem_univ i) (Finset.mem_univ j) hij)
                hxi hxj
          by_cases hgt : ∃ i ∈ Sᶜ, ds i < (κtilde i).card
          · obtain ⟨i, hiSc, hlt⟩ := hgt
            have hzero : pderivMultiset ((κtilde i).val.map μ) (Q i) = 0 :=
              pderivMultiset_eq_zero_of_card_gt (hQ i) (by simpa using hlt)
            have hprod0 : ∏ j ∈ Sᶜ, pderivMultiset ((κtilde j).val.map μ) (Q j) = 0 :=
              Finset.prod_eq_zero hiSc hzero
            rw [polyU, hprod0, mul_zero]
            exact Submodule.zero_mem V
          · push Not at hgt
            have hks_sum : ∑ i : Fin t, (κ₀ i).card = k := by
              have hcard := Finset.card_biUnion (s := (Finset.univ : Finset (Fin t))) (t := κ₀)
                (fun i _ j _ hij => hpart₀.2.1 (Finset.mem_univ i) (Finset.mem_univ j) hij)
              rw [hpart₀.2.2, Finset.card_univ, Fintype.card_fin] at hcard
              exact hcard.symm
            have hS_eq : Finset.univ.filter (fun i : Fin t => d * (κ₀ i).card ≤ k * ds i) = S := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hle
                by_contra hni
                have hiSc : i ∈ Sᶜ := Finset.mem_compl.mpr hni
                have hm := (Fintype.mem_piFinset.mp hκt) i
                simp only [hiSc, ↓reduceIte, Finset.mem_filter, ← hd_def] at hm
                rw [hext₀ i hiSc] at hle
                omega
              · exact hle₀ i
            have hkle : ∀ i : Fin t, d * (κ₀ i).card > k * ds i → (κ₀ i).card ≤ ds i := by
              intro i hi
              have hiSc : i ∈ Sᶜ := by
                rw [Finset.mem_compl]
                intro hiS
                have := hle₀ i hiS
                omega
              rw [hext₀ i hiSc]
              exact hgt i hiSc
            have hfeas := residue_linear_combination_bound hkd hks_sum hkle
            dsimp only at hfeas
            rw [← hd_def, hS_eq] at hfeas
            set k₀ := ∑ i ∈ S, (κ₀ i).card
            set ℓ₀ := ∑ i ∈ Sᶜ, (ds i - (κ₀ i).card)
            have hfeas' : FeasibleShiftPair k ds k₀ ℓ₀ := hfeas
            have hk₀_eq : P_S.card = k₀ := by
              rw [hPS_eq]
              exact Finset.card_biUnion fun i hi j hj hij =>
                hpart₀.2.1 (Finset.mem_univ i) (Finset.mem_univ j) hij
            have hhom_tail :
                (∏ i ∈ Sᶜ, pderivMultiset ((κtilde i).val.map μ) (Q i)).IsHomogeneous ℓ₀ := by
              have hℓ₀' : ℓ₀ = ∑ i ∈ Sᶜ, (ds i - ((κtilde i).val.map μ).card) := by
                refine Finset.sum_congr rfl fun i hi => by
                  rw [Multiset.card_map, Finset.card_def, hext₀ i hi]
              rw [hℓ₀']
              exact IsHomogeneous.prod Sᶜ _ _ fun i _ =>
                isHomogeneous_pderivMultiset _ (hQ i)
            have hmem_sp : polyU Q μ S κtilde ∈ shiftedPartialSpace k₀ ℓ₀ (∏ i ∈ S, Q i) := by
              rw [polyU, mul_comm, shiftedPartialSpace_eq_span]
              set tail := ∏ i ∈ Sᶜ, pderivMultiset ((κtilde i).val.map μ) (Q i)
              set head := pderivMultiset (P_S.val.map μ) (∏ i ∈ S, Q i)
              rw [tail.as_sum, Finset.sum_mul]
              refine Submodule.sum_mem _ fun m hm => ?_
              have hmdeg : m.degree = ℓ₀ := by
                simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
                  hhom_tail (mem_support_iff.mp hm)
              have hterm : monomial m (tail.coeff m) * head =
                  tail.coeff m • (monomial m (1 : K) * head) := by
                rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
              rw [hterm]
              refine Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr ?_))
              rw [mem_polySetMul_iff]
              refine ⟨monomial m 1, mem_monomialSet_iff.mpr ⟨m, hmdeg, rfl⟩, head, ?_, rfl⟩
              rw [mem_pderivSet_iff]
              exact ⟨P_S.val.map μ, by rw [Multiset.card_map, ← Finset.card_def, hk₀_eq], rfl⟩
            exact Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem ⟨(k₀, ℓ₀), hfeas'⟩ hmem_sp)
        · have hTlt : T.card < m := hSm ▸ Finset.card_lt_card (Finset.mem_ssubsets.mp hT)
          have hTS : T ⊆ S := (Finset.mem_ssubsets.mp hT).1
          refine ih T.card hTlt μ T rfl _ ?_
          simp only [largePartialMaps, Fintype.mem_piFinset] at hκt hκ'' ⊢
          intro i
          by_cases hiTc : i ∈ Tᶜ
          · simp only [hiTc, ↓reduceIte]
            by_cases hiST : i ∈ S \ T
            · simp only [hiST, ↓reduceIte]
              have hm := hκ'' i
              simp only [hiST, ↓reduceIte, Finset.mem_filter, Finset.mem_powerset] at hm
              rw [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨Finset.subset_univ _, hm.2⟩
            · simp only [hiST, ↓reduceIte]
              have hiSc : i ∈ Sᶜ := by
                rw [Finset.mem_compl]
                intro hiS
                exact hiST (Finset.mem_sdiff.mpr ⟨hiS, Finset.mem_compl.mp hiTc⟩)
              have hm := hκt i
              simp only [hiSc, ↓reduceIte] at hm
              exact hm
          · simp only [hiTc, ↓reduceIte]
            have hiT : i ∈ T := Finset.notMem_compl.mp hiTc
            have hnotST : i ∉ S \ T := fun h => (Finset.mem_sdiff.mp h).2 hiT
            have hnotSc : i ∉ Sᶜ := fun h => (Finset.mem_compl.mp h) (hTS hiT)
            simp only [hnotST, ↓reduceIte]
            have hm := hκt i
            simp only [hnotSc, ↓reduceIte] at hm
            exact hm
      · have hempty :
            (Fintype.piFinset fun _ : Fin t => (Finset.univ : Finset (Fin k)).powerset).filter
              (fun κ => IsFinsetPartition Finset.univ Finset.univ κ ∧
                (∀ i ∈ Sᶜ, κ i = κtilde i) ∧ (∀ i ∈ S, d * (κ i).card ≤ k * ds i)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro κ hκ
          rw [Finset.mem_filter] at hκ
          exact hnonempty ⟨κ, hκ.2⟩
        rw [polyR]
        simp only [← hd_def]
        rw [hempty, Finset.sum_empty]
        exact Submodule.zero_mem V
  rw [Submodule.span_le]
  intro q hq
  rw [Finset.mem_coe, mem_pderivSet_iff] at hq
  obtain ⟨X, hXcard, rfl⟩ := hq
  obtain ⟨l, rfl⟩ : ∃ l : List (Fin n), (l : Multiset (Fin n)) = X := Quotient.exists_rep X
  have hlen : l.length = k := hXcard
  let μ : Fin k → Fin n := fun i => l.get (i.cast hlen.symm)
  have hmap : Finset.univ.val.map μ = (l : Multiset (Fin n)) := by
    have h1 : (Finset.univ : Finset (Fin k)).val = Multiset.ofList (List.finRange k) := rfl
    rw [h1, Multiset.map_coe, ← List.ofFn_eq_map]
    congr 1
    exact List.ext_get (by simp [hlen]) fun i _ _ => by simp [μ]
  rw [← hmap, pderiv_prod_eq_sum_polyR ds Q μ]
  exact Submodule.sum_mem V fun S _ => Submodule.sum_mem V fun κtilde hκt =>
    hR_mem S.card μ S rfl κtilde hκt

/-- The finite set of all feasible `(k₀, ℓ₀)` parameter pairs. -/
noncomputable def feasibleShiftFinset (k : ℕ) {t : ℕ} (ds : Fin t → ℕ) : Finset (ℕ × ℕ) :=
  let _ := Classical.decPred fun p : ℕ × ℕ => FeasibleShiftPair k ds p.1 p.2
  ((Finset.range (k + 1)) ×ˢ (Finset.range ((∑ j, ds j) - k + 1))).filter
    fun p => FeasibleShiftPair k ds p.1 p.2

theorem mem_feasibleShiftFinset_iff {k t : ℕ} {ds : Fin t → ℕ} {p : ℕ × ℕ} :
    p ∈ feasibleShiftFinset k ds ↔ FeasibleShiftPair k ds p.1 p.2 := by
  classical
  simp only [feasibleShiftFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff]
  constructor
  · exact And.right
  · intro h; exact ⟨⟨h.1, h.2.1⟩, h⟩

theorem card_feasibleShiftFinset_le {k t : ℕ} {ds : Fin t → ℕ} (hd2 : 2 ≤ ∑ j, ds j)
    (hkd : k < ∑ j, ds j) :
    (feasibleShiftFinset k ds).card ≤ (∑ j, ds j) ^ 2 := by
  classical
  set d := ∑ j, ds j with hd_def
  have hle : (feasibleShiftFinset k ds).card ≤ (k + 1) * (d - k + 1) := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp [Finset.card_product, ← hd_def]
  refine hle.trans ?_
  have h1 : 4 * ((k + 1) * (d - k + 1)) ≤ (d + 2) ^ 2 := by
    zify [hkd.le]
    nlinarith [sq_nonneg ((d : ℤ) - 2 * (k : ℤ))]
  have h2 : (d + 2) ^ 2 ≤ 4 * d ^ 2 := by nlinarith
  omega

private theorem shiftedPartialSpace_le_of_span_pderiv_le {n k ℓ : ℕ} {P : MvPolynomial (Fin n) K}
    {W : Submodule K (MvPolynomial (Fin n) K)}
    (hW : Submodule.span K (pderivSet k P : Set (MvPolynomial (Fin n) K)) ≤ W) :
    shiftedPartialSpace k ℓ P ≤
      ⨆ m ∈ monomialSet K n ℓ, W.map (LinearMap.mulLeft K m) := by
  rw [shiftedPartialSpace_eq_span, Submodule.span_le]
  intro r hr
  rw [Finset.mem_coe, mem_polySetMul_iff] at hr
  obtain ⟨m, hm, q, hq, rfl⟩ := hr
  exact Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm
    ⟨q, hW (Submodule.subset_span hq), rfl⟩)

/-- Upper bound on `shiftedPartialDim` of a product of homogeneous polynomials in terms of feasible
shift pairs. -/
theorem shiftedPartialDim_prod_le {ds : Fin t → ℕ} {Q : Fin t → MvPolynomial (Fin n) K}
    (hQ : ∀ i, (Q i).IsHomogeneous (ds i)) (hd : 1 ≤ ∑ j, ds j) (hkd : k < ∑ j, ds j) (ℓ : ℕ) :
    shiftedPartialDim k ℓ (∏ i : Fin t, Q i) ≤
      2 ^ t * (∑ j, ds j) ^ 2 *
        (feasibleShiftFinset k ds).sup
          (fun p => monomialCount n p.1 * monomialCount n (p.2 + ℓ)) := by
  classical
  set d := ∑ j, ds j with hd_def
  set Mmax := (feasibleShiftFinset k ds).sup
    (fun p => monomialCount n p.1 * monomialCount n (p.2 + ℓ))
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have h00 : (0, 0) ∈ feasibleShiftFinset 0 ds :=
      mem_feasibleShiftFinset_iff.mpr (feasibleShiftPair_zero hkd)
    have hM0 : monomialCount n 0 * monomialCount n (0 + ℓ) ≤ Mmax :=
      Finset.le_sup (f := fun p : ℕ × ℕ => monomialCount n p.1 * monomialCount n (p.2 + ℓ)) h00
    have hsp0 : shiftedPartialDim 0 ℓ (∏ i : Fin t, Q i) ≤ monomialCount n ℓ := by
      rw [shiftedPartialDim_eq_finrank, shiftedPartialSpace_eq_span]
      have hcard : (polySetMul (monomialSet K n ℓ) (pderivSet 0 (∏ i : Fin t, Q i))).card ≤
          monomialCount n ℓ := by
        calc (polySetMul (monomialSet K n ℓ) (pderivSet 0 (∏ i : Fin t, Q i))).card
            ≤ (monomialSet K n ℓ).card * (pderivSet 0 (∏ i : Fin t, Q i)).card :=
              card_polySetMul_le _ _
          _ ≤ monomialCount n ℓ * monomialCount n 0 :=
              Nat.mul_le_mul (card_monomialSet n ℓ).le (card_pderivSet_le 0 _)
          _ = monomialCount n ℓ := by simp
      exact (finrank_span_finset_le_card (R := K) _).trans hcard
    have h1 : 1 ≤ 2 ^ t * d ^ 2 := Nat.mul_pos (Nat.two_pow_pos t) (by positivity)
    calc shiftedPartialDim 0 ℓ (∏ i : Fin t, Q i)
        ≤ monomialCount n ℓ := hsp0
      _ = monomialCount n 0 * monomialCount n (0 + ℓ) := by simp
      _ ≤ Mmax := hM0
      _ ≤ 2 ^ t * d ^ 2 * Mmax := Nat.le_mul_of_pos_left Mmax h1
  · have hd2 : 2 ≤ d := by omega
    let cover : Submodule K (MvPolynomial (Fin n) K) :=
      ⨆ S ∈ (Finset.univ : Finset (Finset (Fin t))),
        ⨆ p ∈ feasibleShiftFinset k ds,
          shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i)
    have hle_cover : shiftedPartialSpace k ℓ (∏ i : Fin t, Q i) ≤ cover := by
      have hpd := span_pderivSet_prod_le hQ hkd
      refine (shiftedPartialSpace_le_of_span_pderiv_le hpd).trans ?_
      rw [iSup_le_iff]
      intro m
      rw [iSup_le_iff]
      intro hm
      rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun S => iSup_le fun p => ?_
      rw [← Submodule.map_le_iff_le_comap, shiftedPartialSpace_eq_span, Submodule.map_span,
        Submodule.span_le]
      rintro r ⟨x, hx, rfl⟩
      rw [Finset.mem_coe, mem_polySetMul_iff] at hx
      obtain ⟨m₀, hm₀, q, hq, rfl⟩ := hx
      obtain ⟨em, hem, rfl⟩ := mem_monomialSet_iff.mp hm
      obtain ⟨em₀, hem₀, rfl⟩ := mem_monomialSet_iff.mp hm₀
      have hmul : LinearMap.mulLeft K (monomial em (1 : K)) (monomial em₀ 1 * q) =
          monomial (em₀ + em) 1 * q := by
        simp only [LinearMap.mulLeft_apply, ← mul_assoc, monomial_mul_monomial, mul_one, add_comm]
      rw [hmul]
      refine Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem (Finset.mem_univ S)
        (Submodule.mem_iSup_of_mem p.1
          (Submodule.mem_iSup_of_mem (mem_feasibleShiftFinset_iff.mpr p.2) ?_)))
      rw [shiftedPartialSpace_eq_span]
      refine Submodule.subset_span (Finset.mem_coe.mpr (mem_polySetMul_iff.mpr ?_))
      exact ⟨monomial (em₀ + em) 1,
        mem_monomialSet_iff.mpr ⟨em₀ + em, by rw [map_add, hem₀, hem], rfl⟩,
        q, hq, rfl⟩
    have hpiece : ∀ (S : Finset (Fin t)) (p : ℕ × ℕ),
        Module.finrank K (shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i)) ≤
          monomialCount n p.1 * monomialCount n (p.2 + ℓ) := by
      intro S p
      have h1 := finrank_span_polySetMul_le (monomialSet K n (p.2 + ℓ))
        (pderivSet p.1 (∏ i ∈ S, Q i))
      have h2 : Module.finrank K
          (Submodule.span K (monomialSet K n (p.2 + ℓ) : Set (MvPolynomial (Fin n) K))) ≤
            monomialCount n (p.2 + ℓ) :=
        (finrank_span_finset_le_card (R := K) _).trans (card_monomialSet n (p.2 + ℓ)).le
      have h3 : Module.finrank K
          (Submodule.span K (pderivSet p.1 (∏ i ∈ S, Q i) : Set (MvPolynomial (Fin n) K))) ≤
            monomialCount n p.1 :=
        (finrank_span_finset_le_card (R := K) _).trans (card_pderivSet_le p.1 _)
      rw [shiftedPartialSpace_eq_span]
      exact (h1.trans (Nat.mul_le_mul h2 h3)).trans_eq (Nat.mul_comm _ _)
    have hfd_piece : ∀ (S : Finset (Fin t)) (p : ℕ × ℕ),
        FiniteDimensional K (shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i)) :=
      fun S p => finiteDimensional_shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i)
    have hfd_inner : ∀ S : Finset (Fin t),
        FiniteDimensional K ↥(⨆ p ∈ feasibleShiftFinset k ds,
          shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i)) :=
      fun S => finiteDimensional_biSup (feasibleShiftFinset k ds)
        (fun p => shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i))
    have : FiniteDimensional K cover :=
      finiteDimensional_biSup (Finset.univ : Finset (Finset (Fin t)))
        (fun S => ⨆ p ∈ feasibleShiftFinset k ds,
          shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i))
    rw [shiftedPartialDim_eq_finrank]
    calc Module.finrank K (shiftedPartialSpace k ℓ (∏ i : Fin t, Q i))
        ≤ Module.finrank K cover := Submodule.finrank_mono hle_cover
      _ ≤ ∑ S : Finset (Fin t), Module.finrank K ↥(⨆ p ∈ feasibleShiftFinset k ds,
            shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i)) :=
          finrank_biSup_le_sum Finset.univ _
      _ ≤ ∑ S : Finset (Fin t), ∑ p ∈ feasibleShiftFinset k ds,
            Module.finrank K (shiftedPartialSpace p.1 (p.2 + ℓ) (∏ i ∈ S, Q i)) :=
          Finset.sum_le_sum fun S _ => finrank_biSup_le_sum (feasibleShiftFinset k ds) _
      _ ≤ ∑ _S : Finset (Fin t), ∑ _p ∈ feasibleShiftFinset k ds, Mmax :=
          Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun p hp =>
            (hpiece S p).trans (Finset.le_sup (f := fun p : ℕ × ℕ =>
              monomialCount n p.1 * monomialCount n (p.2 + ℓ)) hp)
      _ = 2 ^ t * (feasibleShiftFinset k ds).card * Mmax := by
          simp [Fintype.card_finset, mul_assoc]
      _ ≤ 2 ^ t * d ^ 2 * Mmax :=
          Nat.mul_le_mul_right Mmax
            (Nat.mul_le_mul_left (2 ^ t) (card_feasibleShiftFinset_le hd2 hkd))

/-- Upper bound on `affineProjPartialDim` of a product of homogeneous polynomials in terms of
feasible shift pairs. -/
theorem affineProjPartialDim_prod_le {ds : Fin t → ℕ} {Q : Fin t → MvPolynomial (Fin n) K}
    (hQ : ∀ i, (Q i).IsHomogeneous (ds i)) (hd : 1 ≤ ∑ j, ds j) (hkd : k < ∑ j, ds j) (n₀ : ℕ) :
    affineProjPartialDim k n₀ (∏ i : Fin t, Q i) ≤
      2 ^ t * (∑ j, ds j) ^ 2 *
        (feasibleShiftFinset k ds).sup
          (fun p => monomialCount n p.1 * monomialCount n₀ p.2) := by
  classical
  set d := ∑ j, ds j with hd_def
  set Mmax := (feasibleShiftFinset k ds).sup
    (fun p => monomialCount n p.1 * monomialCount n₀ p.2)
  rw [affineProjPartialDim_le_iff]
  intro A
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have h00 : (0, 0) ∈ feasibleShiftFinset 0 ds :=
      mem_feasibleShiftFinset_iff.mpr (feasibleShiftPair_zero hkd)
    have hM0 : monomialCount n 0 * monomialCount n₀ 0 ≤ Mmax :=
      Finset.le_sup (f := fun p : ℕ × ℕ => monomialCount n p.1 * monomialCount n₀ p.2) h00
    have hle1 : Module.finrank K (projPartialSpace 0 A (∏ i : Fin t, Q i)) ≤ 1 := by
      have hcoe : (linearSubst A '' (pderivSet 0 (∏ i : Fin t, Q i) :
          Set (MvPolynomial (Fin n) K))) =
          (((pderivSet 0 (∏ i : Fin t, Q i)).image (linearSubst A) :
            Finset (MvPolynomial (Fin n₀) K)) : Set (MvPolynomial (Fin n₀) K)) := by
        rw [Finset.coe_image]
      rw [projPartialSpace_eq_span, hcoe]
      exact (finrank_span_finset_le_card (R := K) _).trans
        (Finset.card_image_le.trans ((card_pderivSet_le 0 _).trans (by simp)))
    have h1 : 1 ≤ 2 ^ t * d ^ 2 := Nat.mul_pos (Nat.two_pow_pos t) (by positivity)
    calc Module.finrank K (projPartialSpace 0 A (∏ i : Fin t, Q i))
        ≤ 1 := hle1
      _ = monomialCount n 0 * monomialCount n₀ 0 := by simp
      _ ≤ Mmax := hM0
      _ ≤ 2 ^ t * d ^ 2 * Mmax := Nat.le_mul_of_pos_left Mmax h1
  · have hd2 : 2 ≤ d := by omega
    let φ : MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n₀) K := (linearSubst A).toLinearMap
    let piece (S : Finset (Fin t)) (p : ℕ × ℕ) : Submodule K (MvPolynomial (Fin n₀) K) :=
      Submodule.span K (polySetMul (monomialSet K n₀ p.2)
        ((pderivSet p.1 (∏ i ∈ S, Q i)).image (linearSubst A)) : Set (MvPolynomial (Fin n₀) K))
    have hlin_hom : ∀ (m : MvPolynomial (Fin n) K) (ℓ₀ : ℕ),
        m ∈ monomialSet K n ℓ₀ →
        linearSubst A m ∈
          Submodule.span K (monomialSet K n₀ ℓ₀ : Set (MvPolynomial (Fin n₀) K)) := by
      intro m ℓ₀ hm
      obtain ⟨em, hem, rfl⟩ := mem_monomialSet_iff.mp hm
      have hhom_img : (linearSubst A (monomial em (1 : K))).IsHomogeneous ℓ₀ := by
        rw [linearSubst, aeval_monomial, algebraMap_eq, map_one, one_mul, ← hem,
          Finsupp.degree, Finsupp.prod]
        exact IsHomogeneous.prod em.support _ (fun i => em i) fun i _ => by
          have hlin1 :
              (∑ j : Fin n₀, C (A i j) * (X j : MvPolynomial (Fin n₀) K)).IsHomogeneous 1 :=
            IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X K j).C_mul _
          simpa [mul_one] using hlin1.pow (em i)
      rw [(linearSubst A (monomial em 1)).as_sum]
      refine Submodule.sum_mem _ fun m' hm' => ?_
      have hsm : monomial m' ((linearSubst A (monomial em 1)).coeff m') =
          (linearSubst A (monomial em 1)).coeff m' • monomial m' (1 : K) := by
        simp [smul_monomial]
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_coe.mpr
          (mem_monomialSet_iff.mpr ⟨m',
            by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
              hhom_img (mem_support_iff.mp hm'),
            rfl⟩)))
    have hle_cover : projPartialSpace k A (∏ i : Fin t, Q i) ≤
        ⨆ S ∈ (Finset.univ : Finset (Finset (Fin t))),
          ⨆ p ∈ feasibleShiftFinset k ds, piece S p := by
      have hmap : projPartialSpace k A (∏ i : Fin t, Q i) =
          (Submodule.span K (pderivSet k (∏ i : Fin t, Q i) : Set (MvPolynomial (Fin n) K))).map
            φ := by
        rw [projPartialSpace_eq_span, Submodule.map_span]
        rfl
      rw [hmap]
      refine (Submodule.map_mono (span_pderivSet_prod_le hQ hkd)).trans ?_
      rw [productDerivCoverSpace, Submodule.map_le_iff_le_comap]
      refine iSup_le fun S => iSup_le fun p => ?_
      rw [← Submodule.map_le_iff_le_comap, shiftedPartialSpace_eq_span, Submodule.map_span,
        Submodule.span_le]
      rintro r ⟨x, hx, rfl⟩
      rw [Finset.mem_coe, mem_polySetMul_iff] at hx
      obtain ⟨m, hm, q, hq, rfl⟩ := hx
      have h1 : linearSubst A (m * q) = linearSubst A m * linearSubst A q := map_mul _ _ _
      change linearSubst A (m * q) ∈ _
      rw [h1]
      refine Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem (Finset.mem_univ S)
        (Submodule.mem_iSup_of_mem p.1
          (Submodule.mem_iSup_of_mem (mem_feasibleShiftFinset_iff.mpr p.2) ?_)))
      have hm_span := hlin_hom m p.1.2 hm
      have hmul_mem :
          ∀ u ∈ Submodule.span K (monomialSet K n₀ p.1.2 : Set (MvPolynomial (Fin n₀) K)),
            u * linearSubst A q ∈ piece S p.1 := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem z hz =>
          refine Submodule.subset_span (Finset.mem_coe.mpr (mem_polySetMul_iff.mpr ?_))
          exact ⟨z, hz, linearSubst A q, Finset.mem_image_of_mem _ hq, rfl⟩
        | zero => simp
        | add z₁ z₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
        | smul c z _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
      exact hmul_mem _ hm_span
    have hpiece : ∀ (S : Finset (Fin t)) (p : ℕ × ℕ),
        Module.finrank K (piece S p) ≤ monomialCount n p.1 * monomialCount n₀ p.2 := by
      intro S p
      have h1 := finrank_span_polySetMul_le (monomialSet K n₀ p.2)
        ((pderivSet p.1 (∏ i ∈ S, Q i)).image (linearSubst A))
      have h2 : Module.finrank K
          (Submodule.span K (monomialSet K n₀ p.2 : Set (MvPolynomial (Fin n₀) K))) ≤
            monomialCount n₀ p.2 :=
        (finrank_span_finset_le_card (R := K) _).trans (card_monomialSet n₀ p.2).le
      have h3 : Module.finrank K
          (Submodule.span K (((pderivSet p.1 (∏ i ∈ S, Q i)).image (linearSubst A) :
            Finset (MvPolynomial (Fin n₀) K)) : Set (MvPolynomial (Fin n₀) K))) ≤
            monomialCount n p.1 :=
        (finrank_span_finset_le_card (R := K) _).trans
          (Finset.card_image_le.trans (card_pderivSet_le p.1 _))
      calc Module.finrank K (piece S p)
          ≤ monomialCount n₀ p.2 * monomialCount n p.1 := h1.trans (Nat.mul_le_mul h2 h3)
        _ = monomialCount n p.1 * monomialCount n₀ p.2 := Nat.mul_comm _ _
    have hfd_piece : ∀ S p, FiniteDimensional K (piece S p) :=
      fun _ _ => FiniteDimensional.span_of_finite K (polySetMul _ _).finite_toSet
    have hfd_inner : ∀ S : Finset (Fin t),
        FiniteDimensional K ↥(⨆ p ∈ feasibleShiftFinset k ds, piece S p) :=
      fun S => finiteDimensional_biSup (feasibleShiftFinset k ds) _
    have : FiniteDimensional K ↥(⨆ S ∈ (Finset.univ : Finset (Finset (Fin t))),
        ⨆ p ∈ feasibleShiftFinset k ds, piece S p) :=
      finiteDimensional_biSup (Finset.univ : Finset (Finset (Fin t))) _
    calc Module.finrank K (projPartialSpace k A (∏ i : Fin t, Q i))
        ≤ Module.finrank K ↥(⨆ S ∈ (Finset.univ : Finset (Finset (Fin t))),
            ⨆ p ∈ feasibleShiftFinset k ds, piece S p) :=
          Submodule.finrank_mono hle_cover
      _ ≤ ∑ S : Finset (Fin t),
            Module.finrank K ↥(⨆ p ∈ feasibleShiftFinset k ds, piece S p) :=
          finrank_biSup_le_sum Finset.univ _
      _ ≤ ∑ S : Finset (Fin t), ∑ p ∈ feasibleShiftFinset k ds, Module.finrank K (piece S p) :=
          Finset.sum_le_sum fun S _ => finrank_biSup_le_sum (feasibleShiftFinset k ds) _
      _ ≤ ∑ _S : Finset (Fin t), ∑ _p ∈ feasibleShiftFinset k ds, Mmax :=
          Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun p hp =>
            (hpiece S p).trans (Finset.le_sup (f := fun p : ℕ × ℕ =>
              monomialCount n p.1 * monomialCount n₀ p.2) hp)
      _ = 2 ^ t * (feasibleShiftFinset k ds).card * Mmax := by
          simp [Fintype.card_finset, mul_assoc]
      _ ≤ 2 ^ t * d ^ 2 * Mmax :=
          Nat.mul_le_mul_right Mmax
            (Nat.mul_le_mul_left (2 ^ t) (card_feasibleShiftFinset_le hd2 hkd))

end ProductDerivativeStructure

end CslibFrontier.Computability.Circuit.Arithmetic
