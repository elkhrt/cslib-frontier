/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDepthThreeHierarchy.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDepthThreeHierarchy.SumProduct
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDepthThreeHierarchy.DiagClosure
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDepthThreeHierarchy.ROABP
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDepthThreeHierarchy.DiDIL.AST
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDepthThreeHierarchy.DiDIL
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Border Complexity and Exponential Fan-In Hierarchy for Depth-Three Algebraic Circuits

This module establishes an unconditional exponential-gap top fan-in hierarchy for bounded-top-fan-in
border depth-three (`Σ^{[k]}ΠΣ`) algebraic circuits over arbitrary characteristic-zero fields,
together with its formal Laurent-series equivalence, trace-of-iterated-matrix-multiplication
corollary, padded Chow secant variety separation, and border-versus-exact sharpness witnesses.

## Main Results

* `coneSize_le_allPartialDerivDim`: For any nonzero multivariate polynomial `P` over a
  characteristic-zero field and base `D > P.totalDegree`, the downward cone size of the
  Kronecker-leading monomial of `P` is bounded above by the dimension of the all-order
  partial-derivative space of `P`.
* `allPartialDerivDim_diagCircuit_le` and `allPartialDerivDim_hasBorderDiag_le`: Any polynomial
  approximated by a border diagonal circuit of size `s` and exponent at most `E` has all-order
  partial-derivative dimension at most `s * (E + 1)`.
* `sumProdPoly_border_sigmaPiSigma_exp_lower_bound` and
  `sumProdPoly_laurent_sigmaPiSigma_exp_lower_bound`: For `1 ≤ k < d`, every border `Σ^{[k]}ΠΣ`
  circuit (equivalently, every Laurent-series approximating `Σ^{[k]}ΠΣ` circuit) of size `s`
  computing `∑_{i < k + 1} ∏_{j < d} X_{i, j}` satisfies
  `2 ^ (d + 1 - k) ≤ (2048 * s) ^ (72 * k * 7 ^ k)`.
* `border_depth3_exp_fanin_hierarchy`: Combines the linear-size top fan-in `k + 1` upper bound, the
  exponential top fan-in `k` border lower bound, and the unconditional super-polynomial separation
  between border top fan-in `k` and border top fan-in `k + 1` for every `k ≥ 1`.
* `trIMMPoly_border_sigmaPiSigma_exp_lower_bound`: Same exponential border lower bound for the
  trace of `d` generic `(k + 1) × (k + 1)` matrices.
* `padded_chow_secant_hierarchy`: Exponential separation for padded secant varieties of the Chow
  variety of completely reducible homogeneous forms.
* `border_depth3_separation_k1_rat` and `border_depth3_nonvacuity_summary_rat`: Concrete
  instantiations over `ℚ` demonstrating non-vacuity and sharpness.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.BorderDepthThree

open scoped BigOperators LaurentSeries
open MvPolynomial

/-! ## 1. Cone-Size Measure and Multilinear Cone Growth -/

/-- The coordinatewise downward cone `{β : Fin r →₀ ℕ | β ≤ α}` of a monomial exponent vector `α`,
carved out as a `Finset` inside `monomialsLe r (exponentWeight α)`. -/
noncomputable def coneSet {r : ℕ} (α : Fin r →₀ ℕ) : Finset (Fin r →₀ ℕ) :=
  (monomialsLe r (exponentWeight α)).filter fun β => ∀ i : Fin r, β i ≤ α i

/-- Membership characterization: `β ∈ coneSet α ↔ β ≤ α`. -/
theorem mem_coneSet {r : ℕ} {α β : Fin r →₀ ℕ} :
    β ∈ coneSet α ↔ β ≤ α := by
  change β ∈ coneSet α ↔ ∀ i : Fin r, β i ≤ α i
  simp only [coneSet, Finset.mem_filter, mem_monomialsLe]
  exact ⟨fun h => h.2, fun h => ⟨exponentWeight_le_of_le h, h⟩⟩

/-- Cone-size measure `#{β | β ≤ α}` of a monomial exponent vector `α`. -/
noncomputable def coneSize {r : ℕ} (α : Fin r →₀ ℕ) : ℕ :=
  (coneSet α).card

/-- Exact box-product formula `coneSize α = ∏_{i < r} (α_i + 1)`. -/
theorem coneSize_eq_prod {r : ℕ} (α : Fin r →₀ ℕ) :
    coneSize α = ∏ i : Fin r, (α i + 1) := by
  let Box := ∀ i : Fin r, Fin (α i + 1)
  have hCardBox : (Finset.univ : Finset Box).card = ∏ i : Fin r, (α i + 1) := by
    dsimp only [Box]
    simp [Finset.card_univ]
  rw [← hCardBox]
  symm
  refine Finset.card_bij
    (fun (f : Box) _ => Finsupp.equivFunOnFinite.symm fun i => (f i).val) ?_ ?_ ?_
  · intro f _
    rw [mem_coneSet]
    intro i
    simp only [equivFunOnFinite_symm_apply_fin]
    exact Nat.le_of_lt_succ (f i).isLt
  · intro f₁ _ f₂ _ hEq
    funext i
    apply Fin.ext
    have hi := congrArg (fun g : Fin r →₀ ℕ => g i) hEq
    simpa using hi
  · intro β hβ
    rw [mem_coneSet] at hβ
    refine ⟨fun i => ⟨β i, Nat.lt_succ_of_le (hβ i)⟩, Finset.mem_univ _, ?_⟩
    ext i
    simp

/-- Monotonicity of `coneSize` under monomial multiplication: `coneSize α ≤ coneSize (α + γ)`. -/
theorem coneSize_add_ge_left {r : ℕ} (α γ : Fin r →₀ ℕ) :
    coneSize α ≤ coneSize (α + γ) := by
  rw [coneSize_eq_prod, coneSize_eq_prod]
  exact Finset.prod_le_prod fun i _ => by
    simp only [Finsupp.add_apply]
    omega

/-- Multilinear indicator exponent vector `1_S : Fin r →₀ ℕ` of a variable subset `S ⊆ Fin r`. -/
noncomputable def multilinearExp {r : ℕ} (S : Finset (Fin r)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ S then 1 else 0

/-- `∏_{w ∈ S} X_w = monomial (multilinearExp S) 1`. -/
theorem mvPoly_prod_vars_eq_monomial {R : Type*} [CommSemiring R] {r : ℕ}
    (S : Finset (Fin r)) :
    (∏ w ∈ S, (MvPolynomial.X w : MvPolynomial (Fin r) R)) =
      MvPolynomial.monomial (multilinearExp S) 1 := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : multilinearExp (∅ : Finset (Fin r)) = 0 := by
      ext i; simp [multilinearExp]
    rw [Finset.prod_empty, h0, MvPolynomial.monomial_zero', MvPolynomial.C_1]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih]
    change MvPolynomial.monomial (Finsupp.single a 1) (1 : R) *
        MvPolynomial.monomial (multilinearExp s) 1 = _
    rw [MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun d => MvPolynomial.monomial d (1 : R)) ?_
    ext i
    simp only [Finsupp.add_apply, multilinearExp, equivFunOnFinite_symm_apply_fin,
      Finset.mem_insert]
    by_cases hia : i = a
    · subst hia
      simp [ha]
    · simp [hia]

/-- Exponential cone-size of a multilinear monomial: `coneSize (multilinearExp S) = 2 ^ |S|`. -/
theorem coneSize_multilinearExp_eq_two_pow {r : ℕ} (S : Finset (Fin r)) :
    coneSize (multilinearExp S) = 2 ^ S.card := by
  classical
  rw [coneSize_eq_prod]
  have hite : ∀ i : Fin r, multilinearExp S i + 1 = if i ∈ S then 2 else 1 := by
    intro i
    simp only [multilinearExp, equivFunOnFinite_symm_apply_fin]
    split_ifs <;> rfl
  simp_rw [hite]
  have hsub1 : (∏ i ∈ S, (if i ∈ S then (2 : ℕ) else 1)) =
      ∏ i ∈ (Finset.univ : Finset (Fin r)), (if i ∈ S then (2 : ℕ) else 1) :=
    Finset.prod_subset (Finset.subset_univ S) fun x _ hx => ite_eq_right hx
  have hsub2 : (∏ i ∈ S, (if i ∈ S then (2 : ℕ) else 1)) = ∏ _i ∈ S, (2 : ℕ) :=
    Finset.prod_congr rfl fun x hx => ite_eq_left hx
  rw [← hsub1, hsub2, Finset.prod_const]

/-! ## 2. All-Order Partial-Derivative Dimension and Border Semicontinuity -/

/-- Support exponent-weight bound under `iterPDeriv w`: every `β ∈ (iterPDeriv w P).support`
satisfies `exponentWeight β + w.length ≤ P.totalDegree`. -/
theorem iterPDeriv_support_weight_bound {R : Type*} [CommSemiring R] {r : ℕ}
    (P : MvPolynomial (Fin r) R) :
    ∀ (w : List (Fin r)) {β : Fin r →₀ ℕ},
      β ∈ (iterPDeriv w P).support →
      exponentWeight β + w.length ≤ P.totalDegree
  | [], β, hβ => by
    simp only [iterPDeriv_nil, List.length_nil, add_zero] at hβ ⊢
    exact exponentWeight_le_totalDegree hβ
  | i :: ws, β, hβ => by
    simp only [iterPDeriv_cons, List.length_cons] at hβ ⊢
    have hne : (MvPolynomial.pderiv i (iterPDeriv ws P)).coeff β ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hβ
    rw [MvPolynomial.coeff_pderiv] at hne
    have hne' : (iterPDeriv ws P).coeff (β + Finsupp.single i 1) ≠ 0 :=
      left_ne_zero_of_mul hne
    have hih := iterPDeriv_support_weight_bound P ws (MvPolynomial.mem_support_iff.mpr hne')
    rw [exponentWeight_add, exponentWeight_single] at hih
    omega

/-- Any partial derivative of order strictly exceeding `P.totalDegree` vanishes identically, and
every partial derivative `iterPDeriv w P` has `totalDegree ≤ P.totalDegree`. -/
theorem iterPDeriv_vanish_and_totalDegree_le {R : Type*} [CommSemiring R] {r : ℕ}
    (P : MvPolynomial (Fin r) R) (w : List (Fin r)) :
    (P.totalDegree < w.length → iterPDeriv w P = 0) ∧
    (iterPDeriv w P).totalDegree ≤ P.totalDegree := by
  refine ⟨fun hgt => ?_, ?_⟩
  · ext β
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra hne
    have hmem := MvPolynomial.mem_support_iff.mpr hne
    have hw := iterPDeriv_support_weight_bound P w hmem
    omega
  · rw [totalDegree_le_iff_exponentWeight]
    intro β hβ
    have hw := iterPDeriv_support_weight_bound P w hβ
    omega

/-- Finite index carrier of derivative words of length at most `d`:
`Σ m : Fin (d + 1), (Fin m.val → Fin r)`. -/
abbrev BoundedWord (r d : ℕ) : Type :=
  Σ m : Fin (d + 1), (Fin m.val → Fin r)

/-- All-order formal partial-derivative subspace
`span_K { iterPDeriv w P | w : List (Fin r) }`. -/
noncomputable def allPartialDerivSpan {K : Type*} [Field K] {r : ℕ}
    (P : MvPolynomial (Fin r) K) : Submodule K (MvPolynomial (Fin r) K) :=
  Submodule.span K (Set.range fun w : List (Fin r) => iterPDeriv w P)

/-- `allPartialDerivSpan P` coincides with the span over `BoundedWord r P.totalDegree`. -/
theorem allPartialDerivSpan_eq_boundedWord_span {K : Type*} [Field K] {r : ℕ}
    (P : MvPolynomial (Fin r) K) :
    allPartialDerivSpan P =
      Submodule.span K
        (Set.range fun bw : BoundedWord r P.totalDegree =>
          iterPDeriv (List.ofFn bw.2) P) := by
  apply le_antisymm
  · unfold allPartialDerivSpan
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    dsimp only
    by_cases hw : w.length ≤ P.totalDegree
    · let bw : BoundedWord r P.totalDegree :=
        ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, fun j => w[j.val]⟩
      refine Submodule.subset_span ⟨bw, ?_⟩
      dsimp only [bw]
      have hof : List.ofFn (fun j : Fin w.length => w[j.val]) = w :=
        List.ext_getElem (by simp) (by simp)
      rw [hof]
    · rw [(iterPDeriv_vanish_and_totalDegree_le P w).1 (Nat.lt_of_not_le hw)]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨bw, rfl⟩
    exact Submodule.subset_span ⟨List.ofFn bw.2, rfl⟩

instance finite_allPartialDerivSpan {K : Type*} [Field K] {r : ℕ}
    (P : MvPolynomial (Fin r) K) :
    Module.Finite K (allPartialDerivSpan P) := by
  rw [allPartialDerivSpan_eq_boundedWord_span P]
  exact Module.Finite.span_of_finite K (Set.finite_range _)

/-- Dimension of the all-order partial-derivative space of `P`. -/
noncomputable def allPartialDerivDim {K : Type*} [Field K] {r : ℕ}
    (P : MvPolynomial (Fin r) K) : ℕ :=
  Module.finrank K (allPartialDerivSpan P)

/-- Every `Q ∈ allPartialDerivSpan P` satisfies `Q.totalDegree ≤ P.totalDegree`. -/
theorem totalDegree_le_of_mem_allPartialDerivSpan {K : Type*} [Field K] {r : ℕ}
    {P Q : MvPolynomial (Fin r) K} (hQ : Q ∈ allPartialDerivSpan P) :
    Q.totalDegree ≤ P.totalDegree := by
  let degLeSub : Submodule K (MvPolynomial (Fin r) K) :=
    { carrier := { R | R.totalDegree ≤ P.totalDegree }
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => le_trans (MvPolynomial.totalDegree_add a b) (max_le ha hb)
      smul_mem' := fun c {a} ha => by
        have ha' : a.totalDegree ≤ P.totalDegree := ha
        change (c • a).totalDegree ≤ P.totalDegree
        rw [totalDegree_le_iff_exponentWeight] at ha' ⊢
        intro α hα
        rw [MvPolynomial.smul_eq_C_mul] at hα
        have hne := MvPolynomial.mem_support_iff.mp hα
        rw [MvPolynomial.coeff_C_mul] at hne
        exact ha' α (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)) }
  have hsub : allPartialDerivSpan P ≤ degLeSub := by
    unfold allPartialDerivSpan
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact (iterPDeriv_vanish_and_totalDegree_le P w).2
  exact hsub hQ

/-- Exact diagonal-circuit partial-derivative upper bound: over any field `K`, if
`D : DiagCircuit K r s` has `D.maxExp ≤ E`, then every partial derivative of `D.evalPoly` lies in
`span_K { (D.terms i).base.evalPoly ^ e | i : Fin s, e : Fin (E + 1) }`, and therefore
`allPartialDerivDim D.evalPoly ≤ s * (E + 1)`. -/
theorem allPartialDerivDim_diagCircuit_le {K : Type*} [Field K] {r s E : ℕ}
    (D : DiagCircuit K r s) (hExp : D.maxExp ≤ E) :
    allPartialDerivDim D.evalPoly ≤ s * (E + 1) := by
  classical
  let genDiag : Fin s × Fin (E + 1) → MvPolynomial (Fin r) K :=
    fun p => (D.terms p.1).base.evalPoly ^ p.2.val
  let S_fin : Finset (MvPolynomial (Fin r) K) := Finset.univ.image genDiag
  let W : Submodule K (MvPolynomial (Fin r) K) :=
    Submodule.span K (S_fin : Set (MvPolynomial (Fin r) K))
  have hMemGen : ∀ (i : Fin s) (e : ℕ) (he : e < E + 1),
      (D.terms i).base.evalPoly ^ e ∈ W := by
    intro i e he
    refine Submodule.subset_span ?_
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, ⟨e, he⟩), Finset.mem_univ _, rfl⟩)
  have hpderiv_pow_succ : ∀ (v : Fin r) (L : MvPolynomial (Fin r) K) (k : ℕ),
      MvPolynomial.pderiv v (L ^ (k + 1)) =
        MvPolynomial.C ((k + 1 : ℕ) : K) * (MvPolynomial.pderiv v L * L ^ k) := by
    intro v L k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ L (k + 1), Derivation.leibniz, ih]
      simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring
  have hW_pderiv : ∀ (v : Fin r) {Q : MvPolynomial (Fin r) K},
      Q ∈ W → MvPolynomial.pderiv v Q ∈ W := by
    intro v Q hQ
    have hmap : Submodule.map (MvPolynomial.pderiv v).toLinearMap W ≤ W := by
      dsimp only [W]
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, hmem, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨⟨i, ⟨e, he⟩⟩, _, rfl⟩
      dsimp only [genDiag]
      change MvPolynomial.pderiv v ((D.terms i).base.evalPoly ^ e) ∈ W
      cases e with
      | zero =>
        have h1 : (1 : MvPolynomial (Fin r) K) = MvPolynomial.C 1 :=
          (map_one MvPolynomial.C).symm
        rw [pow_zero, h1, MvPolynomial.pderiv_C]
        exact Submodule.zero_mem W
      | succ m =>
        rw [hpderiv_pow_succ, AffineForm.pderiv_evalPoly, ← mul_assoc, ← MvPolynomial.C_mul,
          ← MvPolynomial.smul_eq_C_mul]
        exact Submodule.smul_mem W _ (hMemGen i m (by omega))
    exact hmap ⟨Q, hQ, rfl⟩
  have hEvalMem : D.evalPoly ∈ W := by
    unfold DiagCircuit.evalPoly DiagTerm.evalPoly
    refine Submodule.sum_mem W fun i _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul]
    have hexp_i : (D.terms i).exp ≤ E := by
      refine le_trans ?_ hExp
      unfold DiagCircuit.maxExp
      exact Finset.le_sup (f := fun j : Fin s => (D.terms j).exp) (Finset.mem_univ i)
    exact Submodule.smul_mem W _ (hMemGen i (D.terms i).exp (by omega))
  have hIterMem : ∀ w : List (Fin r), iterPDeriv w D.evalPoly ∈ W := by
    intro w
    induction w with
    | nil => exact hEvalMem
    | cons v ws ih =>
      rw [iterPDeriv_cons]
      exact hW_pderiv v ih
  have hsub : allPartialDerivSpan D.evalPoly ≤ W := by
    unfold allPartialDerivSpan
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact hIterMem w
  have : Module.Finite K W := Module.Finite.span_of_finite K S_fin.finite_toSet
  calc
    allPartialDerivDim D.evalPoly
      ≤ Module.finrank K W := Submodule.finrank_mono hsub
    _ ≤ S_fin.card := by
        have hle := finrank_span_le_card (R := K) (S_fin : Set (MvPolynomial (Fin r) K))
        simpa [W] using hle
    _ ≤ (Finset.univ : Finset (Fin s × Fin (E + 1))).card := Finset.card_image_le
    _ = s * (E + 1) := by simp

/-- Border semicontinuity of all-order partial-derivative dimension: over any field `F`, if `P` is
approximated by a border diagonal circuit of size `s` and maximum exponent at most `E`, then
`allPartialDerivDim P ≤ s * (E + 1)`. -/
theorem allPartialDerivDim_hasBorderDiag_le.{u} {F : Type u} [Field F] {r s E : ℕ}
    {P : MvPolynomial (Fin r) F} (hBorder : HasBorderDiag F r s E P) :
    allPartialDerivDim P ≤ s * (E + 1) := by
  classical
  rcases hBorder with ⟨M, D, hExp, R, hD_eq⟩
  let q := s * (E + 1)
  by_contra hgt
  have hq1_le : q + 1 ≤ allPartialDerivDim P := by omega
  let Mons := { α : Fin r →₀ ℕ // α ∈ monomialsLe r P.totalDegree }
  let B_num := Fintype.card Mons
  let rowEquiv : Mons ≃ Fin B_num := Fintype.equivFin Mons
  let BW := BoundedWord r P.totalDegree
  let A_num := Fintype.card BW
  let colEquiv : BW ≃ Fin A_num := Fintype.equivFin BW
  let coeffProj : MvPolynomial (Fin r) F →ₗ[F] (Fin B_num → F) :=
    { toFun := fun Q u => Q.coeff (rowEquiv.symm u).1
      map_add' := fun Q₁ Q₂ => by funext u; simp
      map_smul' := fun c Q => by funext u; simp }
  let resProj : allPartialDerivSpan P →ₗ[F] (Fin B_num → F) :=
    coeffProj.domRestrict (allPartialDerivSpan P)
  have hResInj : Function.Injective resProj := by
    intro x₁ x₂ hEq
    have h0 : resProj (x₁ - x₂) = 0 := by rw [map_sub, hEq, sub_self]
    apply Subtype.ext
    rw [← sub_eq_zero]
    change (x₁ - x₂).1 = 0
    have hDeg : (x₁ - x₂).1.totalDegree ≤ P.totalDegree :=
      totalDegree_le_of_mem_allPartialDerivSpan (x₁ - x₂).2
    ext α
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hα : exponentWeight α ≤ P.totalDegree
    · have hmem : α ∈ monomialsLe r P.totalDegree := mem_monomialsLe.mpr hα
      let u := rowEquiv ⟨α, hmem⟩
      have hu := congrFun h0 u
      simpa [resProj, coeffProj, u] using hu
    · by_contra hne
      have hw := exponentWeight_le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      exact hα (le_trans hw hDeg)
  let M_mat : Matrix (Fin B_num) (Fin A_num) F :=
    Matrix.of fun u v =>
      (iterPDeriv (List.ofFn (colEquiv.symm v).2) P).coeff (rowEquiv.symm u).1
  have hRangeLe : LinearMap.range resProj ≤ LinearMap.range M_mat.mulVecLin := by
    have hDomEq : LinearMap.range resProj = Submodule.map coeffProj (allPartialDerivSpan P) := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map]
      exact ⟨fun ⟨⟨x, hx⟩, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩
    rw [hDomEq, allPartialDerivSpan_eq_boundedWord_span P, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨bw, rfl⟩, rfl⟩
    refine ⟨Pi.single (colEquiv bw) 1, ?_⟩
    funext u
    have hmul : (M_mat.mulVecLin (Pi.single (colEquiv bw) 1)) u = M_mat u (colEquiv bw) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmul]
    change M_mat u (colEquiv bw) = (iterPDeriv (List.ofFn bw.2) P).coeff (rowEquiv.symm u).1
    dsimp only [M_mat, Matrix.of_apply]
    rw [colEquiv.symm_apply_apply]
  have hRankGe : q + 1 ≤ M_mat.rank := by
    calc
      q + 1 ≤ allPartialDerivDim P := hq1_le
      _ = Module.finrank F (LinearMap.range resProj) :=
          (LinearMap.finrank_range_of_inj hResInj).symm
      _ ≤ Module.finrank F (LinearMap.range M_mat.mulVecLin) := Submodule.finrank_mono hRangeLe
      _ = M_mat.rank := rfl
  obtain ⟨rowIdx, colIdx, hDetF_ne⟩ := exists_submatrix_det_ne_zero_of_rank_ge M_mat hRankGe
  let α_fn : Fin (q + 1) → (Fin r →₀ ℕ) := fun u => (rowEquiv.symm (rowIdx u)).1
  let w_fn : Fin (q + 1) → List (Fin r) := fun v => List.ofFn (colEquiv.symm (colIdx v)).2
  have hpderiv_map : ∀ {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
      (i : Fin r) (Q : MvPolynomial (Fin r) A),
      MvPolynomial.pderiv i (MvPolynomial.map φ Q) =
        MvPolynomial.map φ (MvPolynomial.pderiv i Q) := by
    intro A B _ _ φ i Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, map_add]
    | mul_X p₁ w ih₁ =>
      rw [map_mul (MvPolynomial.map φ), MvPolynomial.map_X, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.map_X, ih₁, MvPolynomial.pderiv_X]
      by_cases hw : w = i
      · subst hw; simp
      · simp [Pi.single_eq_of_ne hw]
  have hiter_map : ∀ {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
      (w : List (Fin r)) (Q : MvPolynomial (Fin r) A),
      iterPDeriv w (MvPolynomial.map φ Q) = MvPolynomial.map φ (iterPDeriv w Q) := by
    intro A B _ _ φ w Q
    induction w with
    | nil => rfl
    | cons i ws ih =>
      rw [iterPDeriv_cons, iterPDeriv_cons, ih, hpderiv_map]
  have hpderiv_smul : ∀ (p : Polynomial F) (i : Fin r)
      (Q : MvPolynomial (Fin r) (Polynomial F)),
      MvPolynomial.pderiv i (p • Q) = p • MvPolynomial.pderiv i Q := by
    intro p i Q
    rw [MvPolynomial.smul_eq_C_mul, Derivation.leibniz, MvPolynomial.pderiv_C,
      smul_zero, add_zero, smul_eq_mul, ← MvPolynomial.smul_eq_C_mul]
  have hiter_smul : ∀ (p : Polynomial F) (w : List (Fin r))
      (Q : MvPolynomial (Fin r) (Polynomial F)),
      iterPDeriv w (p • Q) = p • iterPDeriv w Q := by
    intro p w Q
    induction w with
    | nil => rfl
    | cons i ws ih =>
      rw [iterPDeriv_cons, iterPDeriv_cons, ih, hpderiv_smul]
  have hIterDecomp : ∀ w : List (Fin r),
      iterPDeriv w D.evalPoly =
        (Polynomial.X ^ M : Polynomial F) • liftEps (iterPDeriv w P) +
          (Polynomial.X ^ (M + 1) : Polynomial F) • iterPDeriv w R := by
    intro w
    rw [hD_eq, iterPDeriv_add, hiter_smul, hiter_smul, liftEps, hiter_map Polynomial.C w P]
    rfl
  let N_poly : Matrix (Fin (q + 1)) (Fin (q + 1)) (Polynomial F) :=
    Matrix.of fun u v =>
      Polynomial.C ((iterPDeriv (w_fn v) P).coeff (α_fn u)) +
        Polynomial.X * (iterPDeriv (w_fn v) R).coeff (α_fn u)
  have hN_cc : N_poly.map Polynomial.constantCoeff = M_mat.submatrix rowIdx colIdx := by
    refine Matrix.ext fun u v => ?_
    simp [N_poly, M_mat, α_fn, w_fn]
  have hN_det_ne : N_poly.det ≠ 0 := by
    intro h0
    have hmap := RingHom.map_det Polynomial.constantCoeff N_poly
    have hmap_eq :
        Polynomial.constantCoeff.mapMatrix N_poly = N_poly.map Polynomial.constantCoeff :=
      Matrix.ext fun _ _ => rfl
    rw [h0, map_zero, hmap_eq, hN_cc] at hmap
    exact hDetF_ne hmap.symm
  let U_poly : Matrix (Fin (q + 1)) (Fin (q + 1)) (Polynomial F) :=
    (Polynomial.X ^ M : Polynomial F) • N_poly
  have hU_entry : ∀ u v : Fin (q + 1),
      U_poly u v = (iterPDeriv (w_fn v) D.evalPoly).coeff (α_fn u) := by
    intro u v
    rw [hIterDecomp (w_fn v), AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, liftEps, MvPolynomial.coeff_map]
    dsimp only [U_poly, N_poly, Matrix.smul_apply, Matrix.of_apply]
    simp only [smul_eq_mul, pow_succ]
    ring
  have hU_det_ne : U_poly.det ≠ 0 := by
    dsimp only [U_poly]
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ Polynomial.X_ne_zero)) hN_det_ne
  let K := FractionRing (Polynomial F)
  let ι : Polynomial F →+* K := algebraMap (Polynomial F) K
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial F) K
  let D_K : DiagCircuit K r s := D.mapRing ι
  rcases D.evalPoly_mapRing ι with ⟨hDK_exp, hDK_eval⟩
  let U_K : Matrix (Fin (q + 1)) (Fin (q + 1)) K := U_poly.map ι
  have hUK_det_ne : U_K.det ≠ 0 := by
    have hmap := (RingHom.map_det ι U_poly).symm
    have hmap_eq : ι.mapMatrix U_poly = U_K := Matrix.ext fun _ _ => rfl
    rw [hmap_eq] at hmap
    rw [hmap]
    intro h0
    exact hU_det_ne (hι_inj (h0.trans (map_zero ι).symm))
  have hUK_entry : ∀ u v : Fin (q + 1),
      U_K u v = (iterPDeriv (w_fn v) D_K.evalPoly).coeff (α_fn u) := by
    intro u v
    rw [hDK_eval, hiter_map ι (w_fn v) D.evalPoly, MvPolynomial.coeff_map, ← hU_entry u v]
    rfl
  let subFam : Fin (q + 1) → allPartialDerivSpan D_K.evalPoly :=
    fun v => ⟨iterPDeriv (w_fn v) D_K.evalPoly, Submodule.subset_span ⟨w_fn v, rfl⟩⟩
  have hLI_K : LinearIndependent K subFam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_val : (∑ v : Fin (q + 1), c v • iterPDeriv (w_fn v) D_K.evalPoly) = 0 := by
      have h1 := congrArg Subtype.val hc
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using h1
    have hMulVec0 : U_K.mulVec c = 0 := by
      funext u
      have hu := congrArg (fun p : MvPolynomial (Fin r) K => p.coeff (α_fn u)) hc_val
      rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hu
      simp only [MvPolynomial.coeff_smul, smul_eq_mul] at hu
      change (∑ v : Fin (q + 1), U_K u v * c v) = 0
      simpa only [hUK_entry, mul_comm] using hu
    intro v
    by_contra hcv
    have hc_ne : c ≠ 0 := fun h0 => hcv (congrFun h0 v)
    exact hUK_det_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, hMulVec0⟩)
  have hCardLe : q + 1 ≤ allPartialDerivDim D_K.evalPoly := by
    simpa [allPartialDerivDim] using hLI_K.fintype_card_le_finrank
  have hDK_ub : allPartialDerivDim D_K.evalPoly ≤ s * (E + 1) :=
    allPartialDerivDim_diagCircuit_le D_K (hDK_exp.trans_le hExp)
  omega

/-- Canonical derivative word `wordOfExp β : List (Fin r)` differentiating `β i` times with respect
to each coordinate `i ∈ List.finRange r`. -/
def wordOfExp {r : ℕ} (β : Fin r →₀ ℕ) : List (Fin r) :=
  (List.finRange r).flatMap fun i => List.replicate (β i) i

/-- Exact falling-factorial coefficient formula for `iterPDeriv (wordOfExp β) Q`:
`(iterPDeriv (wordOfExp β) Q).coeff γ =
  (∏_{i < r} (γ_i + β_i)^{\underline{β_i}}) * Q.coeff (γ + β)`. -/
theorem coeff_iterPDeriv_wordOfExp {R : Type*} [CommSemiring R] {r : ℕ}
    (β γ : Fin r →₀ ℕ) (Q : MvPolynomial (Fin r) R) :
    (iterPDeriv (wordOfExp β) Q).coeff γ =
      ((∏ i : Fin r, Nat.descFactorial (γ i + β i) (β i) : ℕ) : R) *
        Q.coeff (γ + β) := by
  have hAppend : ∀ (w₁ w₂ : List (Fin r)) (U : MvPolynomial (Fin r) R),
      iterPDeriv (w₁ ++ w₂) U = iterPDeriv w₁ (iterPDeriv w₂ U) := by
    intro w₁ w₂ U
    induction w₁ with
    | nil => rfl
    | cons i ws ih => simp [ih]
  have hRep : ∀ (i : Fin r) (m : ℕ) (δ : Fin r →₀ ℕ) (U : MvPolynomial (Fin r) R),
      (iterPDeriv (List.replicate m i) U).coeff δ =
        ((Nat.descFactorial (δ i + m) m : ℕ) : R) *
          U.coeff (δ + Finsupp.single i m) := by
    intro i m
    induction m with
    | zero =>
      intro δ U
      simp
    | succ m ih =>
      intro δ U
      rw [List.replicate_succ, iterPDeriv_cons, MvPolynomial.coeff_pderiv,
        ih, ← Nat.cast_add_one]
      have hAddSingle : (δ + Finsupp.single i 1) + Finsupp.single i m =
          δ + Finsupp.single i (m + 1) := by
        rw [add_assoc, ← Finsupp.single_add, add_comm 1 m]
      have hEvalI : ((δ + Finsupp.single i 1 : Fin r →₀ ℕ) i) + m = δ i + m + 1 := by
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      have hDesc : Nat.descFactorial (δ i + m + 1) m * (δ i + 1) =
          Nat.descFactorial (δ i + (m + 1)) (m + 1) := by
        have h1 := Nat.descFactorial_succ (δ i + m + 1) m
        have hsub : δ i + m + 1 - m = δ i + 1 := by omega
        have hadd : δ i + m + 1 = δ i + (m + 1) := by omega
        rw [hsub] at h1
        rw [← hadd, h1, mul_comm]
      rw [hAddSingle, hEvalI, mul_right_comm, ← Nat.cast_mul, hDesc]
  have hList : ∀ (L : List (Fin r)), L.Nodup →
      ∀ (δ : Fin r →₀ ℕ) (U : MvPolynomial (Fin r) R),
        (iterPDeriv (L.flatMap fun i => List.replicate (β i) i) U).coeff δ =
        (((L.map fun i => Nat.descFactorial (δ i + β i) (β i)).prod : ℕ) : R) *
          U.coeff (δ + (L.map fun i => Finsupp.single i (β i)).sum) := by
    intro L hNodup
    induction L with
    | nil =>
      intro δ U
      simp
    | cons i tl ih =>
      rcases List.nodup_cons.mp hNodup with ⟨hi_not_tl, htl_nodup⟩
      intro δ U
      rw [List.flatMap_cons, hAppend, hRep, ih htl_nodup]
      have hMapEq :
          (tl.map fun j => Nat.descFactorial ((δ + Finsupp.single i (β i)) j + β j) (β j)) =
          (tl.map fun j => Nat.descFactorial (δ j + β j) (β j)) := by
        refine List.map_congr_left fun j hj => ?_
        have hji : j ≠ i := fun h => hi_not_tl (h ▸ hj)
        simp [Finsupp.single_eq_of_ne hji]
      rw [hMapEq, List.map_cons, List.prod_cons, List.map_cons, List.sum_cons,
        ← add_assoc, ← mul_assoc, ← Nat.cast_mul]
  have hMain := hList (List.finRange r) (List.nodup_finRange r) γ Q
  have hHuniv : (List.finRange r).toFinset = (Finset.univ : Finset (Fin r)) := by
    ext i; simp
  have hProdEq :
      ((List.finRange r).map fun i => Nat.descFactorial (γ i + β i) (β i)).prod =
      ∏ i : Fin r, Nat.descFactorial (γ i + β i) (β i) := by
    rw [← hHuniv, List.prod_toFinset _ (List.nodup_finRange r)]
  have hSumEq : ((List.finRange r).map fun i => Finsupp.single i (β i)).sum = β := by
    rw [← List.sum_toFinset _ (List.nodup_finRange r), hHuniv]
    ext j
    have hFinSum : ∀ (T : Finset (Fin r)) (g : Fin r → (Fin r →₀ ℕ)),
        (∑ k ∈ T, g k) j = ∑ k ∈ T, g k j := by
      intro T g
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
    rw [hFinSum]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Finsupp.single_eq_of_ne (Ne.symm hkj)]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  dsimp only [wordOfExp]
  rw [hMain, hProdEq, hSumEq]

/-- Cone-size lower bound on all-order partial-derivative dimension: over any characteristic-zero
field, for every nonzero polynomial `P : MvPolynomial (Fin r) F` and base `D > P.totalDegree`,
`coneSize (kroneckerMaxExp D P) ≤ allPartialDerivDim P`. -/
theorem coneSize_le_allPartialDerivDim {F : Type*} [Field F] [CharZero F]
    {r D : ℕ} {P : MvPolynomial (Fin r) F} (hP : P ≠ 0) (hDeg : P.totalDegree < D) :
    coneSize (kroneckerMaxExp D P) ≤ allPartialDerivDim P := by
  classical
  rcases kroneckerMaxExp_spec hP hDeg with ⟨hMemStar, hMaxStar, _⟩
  let α_star := kroneckerMaxExp D P
  have hStarNz : P.coeff α_star ≠ 0 := MvPolynomial.mem_support_iff.mp hMemStar
  have hStarBnd : ∀ i : Fin r, α_star i < D := by
    intro i
    have hi_le : α_star i ≤ exponentWeight α_star := by
      unfold exponentWeight
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact lt_of_le_of_lt (le_trans hi_le (exponentWeight_le_totalDegree hMemStar)) hDeg
  let ConeSub := { β : Fin r →₀ ℕ // β ∈ coneSet α_star }
  let coneDeriv : ConeSub → allPartialDerivSpan P :=
    fun b => ⟨iterPDeriv (wordOfExp b.1) P, Submodule.subset_span ⟨wordOfExp b.1, rfl⟩⟩
  have hSubAdd : ∀ b : ConeSub, (α_star - b.1) + b.1 = α_star := by
    intro b
    have hb : b.1 ≤ α_star := mem_coneSet.mp b.2
    ext i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    exact Nat.sub_add_cancel (hb i)
  have hDiagNz : ∀ b : ConeSub, (coneDeriv b).1.coeff (α_star - b.1) ≠ 0 := by
    intro b
    dsimp only [coneDeriv]
    rw [coeff_iterPDeriv_wordOfExp, hSubAdd b]
    have hb : b.1 ≤ α_star := mem_coneSet.mp b.2
    have hProdPos :
        0 < ∏ i : Fin r, Nat.descFactorial ((α_star - b.1) i + b.1 i) (b.1 i) := by
      refine Finset.prod_pos fun i _ => ?_
      simp only [Finsupp.tsub_apply]
      rw [Nat.sub_add_cancel (hb i), Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos (hb i))
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hProdPos)) hStarNz
  have hAboveZero : ∀ (b : ConeSub) (γ : Fin r →₀ ℕ),
      kroneckerWeight D (α_star - b.1) < kroneckerWeight D γ →
      (coneDeriv b).1.coeff γ = 0 := by
    intro b γ hlt
    dsimp only [coneDeriv]
    rw [coeff_iterPDeriv_wordOfExp]
    have hNotMem : γ + b.1 ∉ P.support := by
      intro hmem
      have hle := hMaxStar (γ + b.1) hmem
      have hsum : kroneckerWeight D α_star =
          kroneckerWeight D (α_star - b.1) + kroneckerWeight D b.1 := by
        conv_lhs => rw [← hSubAdd b, kroneckerWeight_add]
      rw [kroneckerWeight_add] at hle
      dsimp only [α_star] at *
      omega
    rw [MvPolynomial.notMem_support_iff.mp hNotMem, mul_zero]
  have hDiffInj : ∀ b₁ b₂ : ConeSub,
      kroneckerWeight D (α_star - b₁.1) = kroneckerWeight D (α_star - b₂.1) → b₁ = b₂ := by
    intro b₁ b₂ hw
    have hb1 : ∀ i, (α_star - b₁.1) i < D := fun i => by
      simp only [Finsupp.tsub_apply]; exact lt_of_le_of_lt (Nat.sub_le _ _) (hStarBnd i)
    have hb2 : ∀ i, (α_star - b₂.1) i < D := fun i => by
      simp only [Finsupp.tsub_apply]; exact lt_of_le_of_lt (Nat.sub_le _ _) (hStarBnd i)
    have hEqDiff := kroneckerWeight_injective_on_bounded D hb1 hb2 hw
    apply Subtype.ext
    ext i
    have hi1 := (mem_coneSet.mp b₁.2) i
    have hi2 := (mem_coneSet.mp b₂.2) i
    have hsub_i := congrArg (fun f : Fin r →₀ ℕ => f i) hEqDiff
    simp only [Finsupp.tsub_apply] at hsub_i
    omega
  have hLI : LinearIndependent F coneDeriv := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hNotZero
    push Not at hNotZero
    rcases hNotZero with ⟨b₀, hb₀⟩
    let S_ne : Finset ConeSub := Finset.univ.filter fun b => c b ≠ 0
    have hSne : S_ne.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hb₀⟩⟩
    obtain ⟨b_max, hb_mem, hb_max⟩ :=
      Finset.exists_max_image S_ne (fun b => kroneckerWeight D (α_star - b.1)) hSne
    have hc_bmax : c b_max ≠ 0 := (Finset.mem_filter.mp hb_mem).2
    let γ_max := α_star - b_max.1
    have hCoeffZero := congrArg (fun x => x.1.coeff γ_max) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hCoeffZero
    rw [Finset.sum_eq_single b_max] at hCoeffZero
    · exact mul_ne_zero hc_bmax (hDiagNz b_max) hCoeffZero
    · intro b _ hb_ne
      by_cases hcb : c b = 0
      · rw [hcb, zero_mul]
      · have hmem_b : b ∈ S_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcb⟩
        have hle := hb_max b hmem_b
        have hne_w : kroneckerWeight D (α_star - b.1) ≠ kroneckerWeight D γ_max :=
          fun hw => hb_ne (hDiffInj b b_max hw)
        rw [hAboveZero b γ_max (by dsimp only [γ_max] at *; omega), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ b_max) hnot
  calc
    coneSize α_star
      = Fintype.card ConeSub := (Fintype.card_coe (coneSet α_star)).symm
    _ ≤ Module.finrank F (allPartialDerivSpan P) := hLI.fintype_card_le_finrank
    _ = allPartialDerivDim P := rfl

/-! ## 3. Exponential Border Depth-Three Fan-In Lower Bound and Hierarchy -/

/-- Exponential lower bound for border depth-three circuits with top fan-in `k`: over any
characteristic-zero field `F`, whenever `1 ≤ k < d` and `sumProdPoly F (k + 1) d` has a border
`Σ^{[k]}ΠΣ` circuit of size at most `s`, both
`2 ^ (d + 1 - k) ≤ (512 * (s + d + 4)) ^ (72 * k * 7 ^ k)` and
`2 ^ (d + 1 - k) ≤ (2048 * s) ^ (72 * k * 7 ^ k)` hold. -/
theorem sumProdPoly_border_sigmaPiSigma_exp_lower_bound {F : Type*} [Field F] [CharZero F]
    {k d s : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    (hBorder : HasBorderSigmaPiSigma F ((k + 1) * d) k s (sumProdPoly F (k + 1) d)) :
    2 ^ (d + 1 - k) ≤ (512 * (s + d + 4)) ^ (72 * k * 7 ^ k) ∧
    2 ^ (d + 1 - k) ≤ (2048 * s) ^ (72 * k * 7 ^ k) := by
  classical
  obtain ⟨r, S_final, sP, _sQ, EP, _EQ, P_lim, Q_lim,
    hCard, hQ_ne, hbP, _hbQ, hBndP, _hBndQ, hEqPQ⟩ :=
      didil_border_reduction hk hkd hBorder
  let U_mon : MvPolynomial (Fin r) F := ∏ w ∈ S_final, MvPolynomial.X w
  have hU_eq : U_mon = MvPolynomial.monomial (multilinearExp S_final) 1 :=
    mvPoly_prod_vars_eq_monomial S_final
  have hU_ne : U_mon ≠ 0 := by
    rw [hU_eq]
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin r) F => p.coeff (multilinearExp S_final)) h0
    rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hc
    exact one_ne_zero hc
  let D_kron := U_mon.totalDegree + Q_lim.totalDegree + 2
  have hU_deg : U_mon.totalDegree < D_kron := by omega
  rcases kroneckerMaxExp_mul hU_ne hQ_ne
      (by omega : U_mon.totalDegree + Q_lim.totalDegree < D_kron) with
    ⟨_hUQ_ne, hMaxMul⟩
  have hP_ne : P_lim ≠ 0 := by rwa [← hEqPQ]
  have hP_deg : P_lim.totalDegree < D_kron := by
    rw [← hEqPQ]
    exact lt_of_le_of_lt (MvPolynomial.totalDegree_mul U_mon Q_lim) (by omega)
  have hMaxU : kroneckerMaxExp D_kron U_mon = multilinearExp S_final := by
    rcases kroneckerMaxExp_spec hU_ne hU_deg with ⟨hMemU, _, _⟩
    rw [hU_eq] at hMemU
    have hNz := MvPolynomial.mem_support_iff.mp hMemU
    rw [MvPolynomial.coeff_monomial] at hNz
    by_contra hne
    rw [hU_eq] at hne
    rw [ite_eq_right (Ne.symm hne)] at hNz
    exact hNz rfl
  have hMaxP : kroneckerMaxExp D_kron P_lim =
      multilinearExp S_final + kroneckerMaxExp D_kron Q_lim := by
    rw [← hEqPQ]
    change kroneckerMaxExp D_kron (U_mon * Q_lim) = _
    rw [hMaxMul, hMaxU]
  have hBound1 : 2 ^ (d + 1 - k) ≤ (512 * (s + d + 4)) ^ (72 * k * 7 ^ k) := by
    calc
      2 ^ (d + 1 - k)
        ≤ 2 ^ S_final.card := Nat.pow_le_pow_right (by omega) hCard
      _ = coneSize (multilinearExp S_final) :=
          (coneSize_multilinearExp_eq_two_pow S_final).symm
      _ ≤ coneSize (multilinearExp S_final + kroneckerMaxExp D_kron Q_lim) :=
          coneSize_add_ge_left _ _
      _ = coneSize (kroneckerMaxExp D_kron P_lim) := by rw [← hMaxP]
      _ ≤ allPartialDerivDim P_lim :=
          coneSize_le_allPartialDerivDim hP_ne hP_deg
      _ ≤ sP * (EP + 1) := allPartialDerivDim_hasBorderDiag_le hbP
      _ ≤ (512 * (s + d + 4)) ^ (72 * k * 7 ^ k) := hBndP
  have hd_le_s : d ≤ s := by
    have hdeg_eq :=
      (sumProdPoly_ne_zero_and_totalDegree F (by omega : 1 ≤ k + 1) (by omega : 1 ≤ d)).2
    have hle := border_sigmaPiSigma_size_ge_totalDegree hBorder
    omega
  have hBaseLe : 512 * (s + d + 4) ≤ 2048 * s := by omega
  refine ⟨hBound1, le_trans hBound1 (Nat.pow_le_pow_left hBaseLe (72 * k * 7 ^ k))⟩

/-- Equivalent Laurent-series formulation of the exponential border depth-three lower bound,
phrased directly in terms of `Cslib.Circuits.Arithmetic.Approximates` over `F⸨X⸩`. -/
theorem sumProdPoly_laurent_sigmaPiSigma_exp_lower_bound {F : Type*} [Field F] [CharZero F]
    {k d s : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    (C : SigmaPiSigmaCircuit F⸨X⸩ ((k + 1) * d) k) (hSize : C.size ≤ s)
    (hApprox : Approximates C.evalPoly (sumProdPoly F (k + 1) d)) :
    2 ^ (d + 1 - k) ≤ (2048 * s) ^ (72 * k * 7 ^ k) := by
  have hBorder : HasBorderSigmaPiSigma F ((k + 1) * d) k s (sumProdPoly F (k + 1) d) :=
    hasBorderSigmaPiSigma_iff_laurentSeries.mpr ⟨C, hSize, hApprox⟩
  exact (sumProdPoly_border_sigmaPiSigma_exp_lower_bound hk hkd hBorder).2

/-- Pure arithmetic domination lemma: for every `C, M, k : ℕ`, there exists `d > k` such that
`C * d ^ M < 2 ^ (d + 1 - k)`. -/
theorem exists_deg_exp_dominates_poly (C M k : ℕ) :
    ∃ d : ℕ, k < d ∧ C * d ^ M < 2 ^ (d + 1 - k) := by
  have hlt_pow : ∀ n : ℕ, n < 2 ^ n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => rw [pow_succ]; have := Nat.one_le_pow n 2 (by omega); omega
  have hsq_le : ∀ u : ℕ, 4 ≤ u → u ^ 2 ≤ 2 ^ u := by
    intro u hu
    obtain ⟨t, rfl⟩ : ∃ t, u = t + 4 := ⟨u - 4, by omega⟩
    clear hu
    induction t with
    | zero => decide
    | succ t ih =>
      have hlin : 2 * (t + 4) + 1 ≤ (t + 4) ^ 2 := by nlinarith
      calc
        (t + 1 + 4) ^ 2 = (t + 4) ^ 2 + (2 * (t + 4) + 1) := by ring
        _ ≤ (t + 4) ^ 2 + (t + 4) ^ 2 := Nat.add_le_add_left hlin _
        _ = (t + 4) ^ 2 * 2 := by ring
        _ ≤ 2 ^ (t + 4) * 2 := Nat.mul_le_mul_right 2 ih
        _ = 2 ^ (t + 1 + 4) := by
            rw [show t + 1 + 4 = (t + 4) + 1 by omega, pow_succ 2 (t + 4)]
  let u := M + C + k + 4
  let d := 2 ^ u
  have hu4 : 4 ≤ u := by omega
  have hu_sq : u ^ 2 ≤ d := hsq_le u hu4
  have hexp_le : C + k + u * M < u ^ 2 := by
    dsimp only [u]
    nlinarith
  have hk_lt_d : k < d := by omega
  have hExpDom : C + u * M ≤ d + 1 - k := by omega
  refine ⟨d, hk_lt_d, ?_⟩
  have hC_lt : C < 2 ^ C := hlt_pow C
  have hdM_pos : 0 < d ^ M := pow_pos (by positivity : 0 < d) M
  calc
    C * d ^ M < 2 ^ C * d ^ M := Nat.mul_lt_mul_of_pos_right hC_lt hdM_pos
    _ = 2 ^ C * (2 ^ u) ^ M := rfl
    _ = 2 ^ C * 2 ^ (u * M) := by rw [← pow_mul]
    _ = 2 ^ (C + u * M) := (pow_add 2 C (u * M)).symm
    _ ≤ 2 ^ (d + 1 - k) := Nat.pow_le_pow_right (by omega) hExpDom

/-- **Exponential-Gap Fan-In Hierarchy for Border Depth-Three Algebraic Circuits**:
over any characteristic-zero field `F`:
1. For all `k, d : ℕ`, `sumProdPoly F (k + 1) d` has a border `Σ^{[k+1]}ΠΣ` circuit of linear
   size `(k + 1) * d`.
2. For all `1 ≤ k < d` and `s : ℕ`, any border `Σ^{[k]}ΠΣ` circuit of size at most `s` computing
   `sumProdPoly F (k + 1) d` satisfies `2 ^ (d + 1 - k) ≤ (2048 * s) ^ (72 * k * 7 ^ k)`.
3. For every `k ≥ 1` and every polynomial `p : Polynomial ℕ`, there exists `d > k` such that
   `sumProdPoly F (k + 1) d` has a size-`((k + 1) * d)` border `Σ^{[k+1]}ΠΣ` circuit yet has no
   border `Σ^{[k]}ΠΣ` circuit of size at most `p.eval ((k + 1) * d)`. -/
theorem border_depth3_exp_fanin_hierarchy (F : Type*) [Field F] [CharZero F] :
    (∀ k d : ℕ,
      HasBorderSigmaPiSigma F ((k + 1) * d) (k + 1) ((k + 1) * d) (sumProdPoly F (k + 1) d)) ∧
    (∀ {k d s : ℕ}, 1 ≤ k → k < d →
      HasBorderSigmaPiSigma F ((k + 1) * d) k s (sumProdPoly F (k + 1) d) →
      2 ^ (d + 1 - k) ≤ (2048 * s) ^ (72 * k * 7 ^ k)) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (p : Polynomial ℕ),
      ∃ d : ℕ, k < d ∧
        HasBorderSigmaPiSigma F ((k + 1) * d) (k + 1) ((k + 1) * d) (sumProdPoly F (k + 1) d) ∧
        ¬HasBorderSigmaPiSigma F ((k + 1) * d) k (p.eval ((k + 1) * d))
          (sumProdPoly F (k + 1) d)) := by
  refine ⟨sumProdPoly_hasBorderSigmaPiSigma_succ F,
    fun hk hkd hB => (sumProdPoly_border_sigmaPiSigma_exp_lower_bound hk hkd hB).2, ?_⟩
  intro k hk p
  let deg_p := p.natDegree
  let C_p := (∑ i ∈ Finset.range (deg_p + 1), p.coeff i) + 1
  have hp_le : ∀ n : ℕ, 1 ≤ n → p.eval n ≤ C_p * n ^ deg_p := by
    intro n hn1
    rw [Polynomial.eval_eq_sum_range]
    calc
      (∑ i ∈ Finset.range (deg_p + 1), p.coeff i * n ^ i)
        ≤ ∑ i ∈ Finset.range (deg_p + 1), p.coeff i * n ^ deg_p := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ deg_p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 hi_le)
      _ = (∑ i ∈ Finset.range (deg_p + 1), p.coeff i) * n ^ deg_p :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ C_p * n ^ deg_p := Nat.mul_le_mul_right _ (Nat.le_succ _)
  let E_k := 72 * k * 7 ^ k
  let A := 2048 * C_p * (k + 1) ^ deg_p
  obtain ⟨d, hkd, hDom⟩ := exists_deg_exp_dominates_poly (A ^ E_k) (deg_p * E_k) k
  refine ⟨d, hkd, sumProdPoly_hasBorderSigmaPiSigma_succ F k d, ?_⟩
  intro hB
  have hLb := (sumProdPoly_border_sigmaPiSigma_exp_lower_bound hk hkd hB).2
  have hn1 : 1 ≤ (k + 1) * d := Nat.mul_pos (by omega) (by omega)
  have hBase : 2048 * p.eval ((k + 1) * d) ≤ A * d ^ deg_p := by
    calc
      2048 * p.eval ((k + 1) * d)
        ≤ 2048 * (C_p * ((k + 1) * d) ^ deg_p) := Nat.mul_le_mul_left 2048 (hp_le _ hn1)
      _ = (2048 * C_p * (k + 1) ^ deg_p) * d ^ deg_p := by rw [mul_pow]; ring
  have hPowLe : (2048 * p.eval ((k + 1) * d)) ^ E_k ≤ A ^ E_k * d ^ (deg_p * E_k) := by
    calc
      (2048 * p.eval ((k + 1) * d)) ^ E_k
        ≤ (A * d ^ deg_p) ^ E_k := Nat.pow_le_pow_left hBase E_k
      _ = A ^ E_k * d ^ (deg_p * E_k) := by rw [mul_pow, ← pow_mul]
  have hLt : (2048 * p.eval ((k + 1) * d)) ^ E_k < 2 ^ (d + 1 - k) :=
    lt_of_le_of_lt hPowLe hDom
  exact Nat.not_le_of_gt hLt hLb

/-- Exponential border depth-three lower bound for the trace of iterated matrix multiplication
`tr(M_0 M_1 ... M_{d-1})` of `d` generic `(k + 1) × (k + 1)` matrices. -/
theorem trIMMPoly_border_sigmaPiSigma_exp_lower_bound {F : Type*} [Field F] [CharZero F]
    {k d s : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    (hBorder : HasBorderSigmaPiSigma F (d * ((k + 1) * (k + 1))) k s (trIMMPoly F (k + 1) d)) :
    2 ^ (d + 1 - k) ≤ (2048 * s) ^ (72 * k * 7 ^ k) := by
  have hSP := sumProdPoly_border_of_trIMMPoly_border hBorder
  exact (sumProdPoly_border_sigmaPiSigma_exp_lower_bound hk hkd hSP).2

/-! ## 4. Padded Chow Secant Variety Separation -/

/-- Homogenizing padding map `padWithX0 e f(X_1, ..., X_n) = X_0^e * f(X_1, ..., X_n)` into
`F[X_0, X_1, ..., X_n]`. -/
noncomputable def padWithX0 {R : Type*} [CommSemiring R] {n : ℕ}
    (e : ℕ) (f : MvPolynomial (Fin n) R) : MvPolynomial (Fin (n + 1)) R :=
  (MvPolynomial.X 0) ^ e * MvPolynomial.rename Fin.succ f

/-- Membership of `X_0^{s - d} * f` in the `k`-th border secant variety of the degree-`s` Chow
variety: `d ≤ s` and `X_0^{s - d} * f` is `ε`-approximated by a homogeneous `Σ^{[k]}Π^{[s]}Σ`
circuit in `n + 1` variables. -/
def InBorderPaddedChowSecant (F : Type*) [CommSemiring F] (n k s d : ℕ)
    (f : MvPolynomial (Fin n) F) : Prop :=
  d ≤ s ∧
  ∃ (M : ℕ) (C : SigmaPiSigmaCircuit (Polynomial F) (n + 1) k),
    C.IsHomogeneousCircuit ∧
    (∀ i : Fin k, (C.terms i).fanin = s) ∧
    BorderApproximatesAt C.evalPoly (padWithX0 (s - d) f) M

/-- Dehomogenization at `X_0 = 1`: `InBorderPaddedChowSecant F n k s d f` implies
`HasBorderSigmaPiSigma F n k (k * s) f`. -/
theorem inBorderPaddedChowSecant_imp_hasBorderSigmaPiSigma {F : Type*} [CommRing F]
    {n k s d : ℕ} {f : MvPolynomial (Fin n) F}
    (hChow : InBorderPaddedChowSecant F n k s d f) :
    HasBorderSigmaPiSigma F n k (k * s) f := by
  rcases hChow with ⟨_hds, M, C, _hHom, hFan, rem, hApprox⟩
  let dehomForm : AffineForm (Polynomial F) (n + 1) → AffineForm (Polynomial F) n :=
    fun L => { constCoeff := L.constCoeff + L.linCoeff 0, linCoeff := fun u => L.linCoeff u.succ }
  let dehomCirc : SigmaPiSigmaCircuit (Polynomial F) n k :=
    { terms := fun i =>
        { scale := (C.terms i).scale
          fanin := (C.terms i).fanin
          factors := fun j => dehomForm ((C.terms i).factors j) } }
  let ψ_dehom : MvPolynomial (Fin (n + 1)) (Polynomial F) →ₐ[Polynomial F]
      MvPolynomial (Fin n) (Polynomial F) :=
    MvPolynomial.aeval (Fin.cons 1 MvPolynomial.X)
  have hψ_C : ∀ p : Polynomial F, ψ_dehom (MvPolynomial.C p) = MvPolynomial.C p := by
    intro p; dsimp only [ψ_dehom]; rw [MvPolynomial.aeval_C]; rfl
  have hFormEq : ∀ L : AffineForm (Polynomial F) (n + 1),
      (dehomForm L).evalPoly = ψ_dehom L.evalPoly := by
    intro L
    unfold dehomForm AffineForm.evalPoly
    rw [MvPolynomial.C_add, add_assoc, Fin.sum_univ_succ, map_add, map_add, hψ_C,
      map_mul, hψ_C, show ψ_dehom (MvPolynomial.X 0) = 1 by simp [ψ_dehom], mul_one, map_sum]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun u _ => ?_))
    rw [map_mul, hψ_C,
      show ψ_dehom (MvPolynomial.X u.succ) = MvPolynomial.X u by simp [ψ_dehom]]
  have hCircEq : dehomCirc.evalPoly = ψ_dehom C.evalPoly := by
    unfold dehomCirc SigmaPiSigmaCircuit.evalPoly PiSigmaGate.evalPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul ψ_dehom, map_prod ψ_dehom]
    exact congrArg₂ (· * ·) (hψ_C _).symm (Finset.prod_congr rfl fun j _ => hFormEq _)
  have hDehomRen : ∀ g : MvPolynomial (Fin n) F,
      ψ_dehom (MvPolynomial.map Polynomial.C (MvPolynomial.rename Fin.succ g)) =
        MvPolynomial.map Polynomial.C g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.rename_C, MvPolynomial.map_C, MvPolynomial.map_C, hψ_C]
    | add p q ihp ihq =>
      rw [map_add, map_add, map_add, ihp, ihq, map_add]
    | mul_X p u ihp =>
      rw [map_mul (MvPolynomial.rename Fin.succ), map_mul (MvPolynomial.map Polynomial.C),
        map_mul ψ_dehom, ihp, MvPolynomial.rename_X, MvPolynomial.map_X,
        map_mul (MvPolynomial.map Polynomial.C), MvPolynomial.map_X]
      refine congrArg₂ (· * ·) rfl ?_
      simp [ψ_dehom]
  have hPadDehom : ψ_dehom (liftEps (padWithX0 (s - d) f)) = liftEps f := by
    unfold padWithX0 liftEps
    rw [map_mul (MvPolynomial.map Polynomial.C), map_pow, MvPolynomial.map_X,
      map_mul ψ_dehom, map_pow]
    have hX0 : ψ_dehom (MvPolynomial.X 0) = 1 := by simp [ψ_dehom]
    rw [hX0, one_pow, one_mul]
    exact hDehomRen f
  have hSize : dehomCirc.size ≤ k * s := by
    unfold dehomCirc SigmaPiSigmaCircuit.size
    dsimp only
    simp_rw [hFan]
    simp
  refine ⟨M, dehomCirc, hSize, ψ_dehom rem, ?_⟩
  have hImg := congrArg ψ_dehom hApprox
  rw [← hCircEq, map_add, map_smul, map_smul, hPadDehom] at hImg
  exact hImg

/-- Padded Chow secant variety hierarchy: over any characteristic-zero field `F`, for `1 ≤ k < d`,
the degree-`d` homogeneous polynomial `sumProdPoly F (k + 1) d` belongs to
`InBorderPaddedChowSecant F ((k + 1) * d) (k + 1) d d`, yet every `s` with
`InBorderPaddedChowSecant F ((k + 1) * d) k s d (sumProdPoly F (k + 1) d)` satisfies
`2 ^ (d + 1 - k) ≤ (2048 * (k * s)) ^ (72 * k * 7 ^ k)`. -/
theorem padded_chow_secant_hierarchy {F : Type*} [Field F] [CharZero F]
    {k d : ℕ} (hk : 1 ≤ k) (hkd : k < d) :
    MvPolynomial.IsHomogeneous (sumProdPoly F (k + 1) d) d ∧
    InBorderPaddedChowSecant F ((k + 1) * d) (k + 1) d d (sumProdPoly F (k + 1) d) ∧
    (∀ s : ℕ,
      InBorderPaddedChowSecant F ((k + 1) * d) k s d (sumProdPoly F (k + 1) d) →
      2 ^ (d + 1 - k) ≤ (2048 * (k * s)) ^ (72 * k * 7 ^ k)) := by
  refine ⟨sumProdPoly_isHomogeneous F (k + 1) d, ?_, fun s hChow =>
    (sumProdPoly_border_sigmaPiSigma_exp_lower_bound hk hkd
      (inBorderPaddedChowSecant_imp_hasBorderSigmaPiSigma hChow)).2⟩
  refine ⟨le_rfl, 0,
    { terms := fun i =>
        { scale := 1
          fanin := d
          factors := fun j =>
            { constCoeff := 0
              linCoeff := Fin.cons 0 fun u =>
                if u = varIdx (k + 1) d i j then 1 else 0 } } },
    ?_, fun _ => rfl, 0, ?_⟩
  · intro i
    right
    dsimp only
    exact ⟨by omega, fun _ => rfl⟩
  · rw [Nat.sub_self, pow_zero, one_smul, smul_zero, add_zero]
    unfold padWithX0 liftEps SigmaPiSigmaCircuit.evalPoly PiSigmaGate.evalPoly
      sumProdPoly blockMonomial
    rw [pow_zero, one_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_one, one_mul, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold AffineForm.evalPoly
    rw [Fin.sum_univ_succ]
    simp only [map_zero, zero_add, Fin.cons_zero, zero_mul, Fin.cons_succ,
      MvPolynomial.rename_X, MvPolynomial.map_X]
    rw [Finset.sum_eq_single (varIdx (k + 1) d i j)]
    · simp
    · intro u _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-! ## 5. Concrete Non-Vacuity and Sharpness Witnesses over `ℚ` -/

/-- Concrete `k = 1` super-polynomial border depth-three separation over `ℚ`: for every polynomial
size bound `p : Polynomial ℕ`, there exists `d > 1` such that `sumProdPoly ℚ 2 d` has a linear-size
border `Σ^{[2]}ΠΣ` circuit of size `2 * d` but no border `Σ^{[1]}ΠΣ` circuit of size
`p.eval (2 * d)`. -/
theorem border_depth3_separation_k1_rat (p : Polynomial ℕ) :
    ∃ d : ℕ, 1 < d ∧
      HasBorderSigmaPiSigma ℚ (2 * d) 2 (2 * d) (sumProdPoly ℚ 2 d) ∧
      ¬HasBorderSigmaPiSigma ℚ (2 * d) 1 (p.eval (2 * d)) (sumProdPoly ℚ 2 d) :=
  (border_depth3_exp_fanin_hierarchy ℚ).2.2 1 le_rfl p

/-- Combined non-vacuity and sharpness witness over `ℚ`:
1. Unconditional top fan-in hierarchy for every `k ≥ 1`.
2. Sharpness at degree `d = 2`: `sumProdPoly ℚ r 2` has a border `Σ^{[2]}ΠΣ` circuit of linear
   size `3 * r` for arbitrary `r` (no fan-in hierarchy at degree `2`).
3. Strict border-versus-exact Waring rank separation on `biniCubic ℚ = X₀ X₁²`.
4. Exact closure of bounded-width border ROABPs (`HasBorderARO ↔ HasARO`). -/
theorem border_depth3_nonvacuity_summary_rat :
    (∀ (k : ℕ), 1 ≤ k → ∀ (p : Polynomial ℕ),
      ∃ d : ℕ, k < d ∧
        HasBorderSigmaPiSigma ℚ ((k + 1) * d) (k + 1) ((k + 1) * d) (sumProdPoly ℚ (k + 1) d) ∧
        ¬HasBorderSigmaPiSigma ℚ ((k + 1) * d) k (p.eval ((k + 1) * d))
          (sumProdPoly ℚ (k + 1) d)) ∧
    (∀ r : ℕ, HasBorderSigmaPiSigma ℚ (r * 2) 2 (3 * r) (sumProdPoly ℚ r 2)) ∧
    (HasBorderDiag ℚ 2 2 3 (biniCubic ℚ) ∧
      ¬∃ (c₁ α₁ β₁ c₂ α₂ β₂ : ℚ),
        c₁ • (α₁ • (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) + β₁ • MvPolynomial.X 1) ^ 3 +
        c₂ • (α₂ • MvPolynomial.X 0 + β₂ • MvPolynomial.X 1) ^ 3 = biniCubic ℚ) ∧
    (∀ {n w d : ℕ} {f : MvPolynomial (Fin n) ℚ},
      HasBorderARO ℚ n w d f ↔ HasARO ℚ n w d f) :=
  ⟨(border_depth3_exp_fanin_hierarchy ℚ).2.2,
    fun r => (innerProduct_border_fanin2_linear_size ℚ r).2.2,
    ⟨biniCubic_hasBorderDiag_two ℚ, biniCubic_not_waring_rank_two⟩,
    fun {_ _ _ f} => hasBorderARO_iff_hasARO f⟩

end Cslib.Circuits.Arithmetic.BorderDepthThree
