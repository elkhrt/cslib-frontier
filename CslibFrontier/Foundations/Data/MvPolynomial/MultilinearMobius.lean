module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Boolean-Cube Möbius Inversion for Multilinear Polynomials

This module establishes exact coefficient recovery and non-vanishing on the Boolean hypercube
`{0, 1}^n` for multilinear multivariate polynomials over an arbitrary field `F` (of any
characteristic).

## Main definitions

* `CslibFrontier.Foundations.Data.MvPolynomial.IsMultilinearPoly`: predicate that every variable
  has individual degree at most `1`.
* `CslibFrontier.Foundations.Data.MvPolynomial.booleanIndicator`: Boolean indicator vector
  `1_T ∈ {0, 1}^n` of a subset `T ⊆ Fin n`.
* `CslibFrontier.Foundations.Data.MvPolynomial.subsetMonom`: square-free monomial exponent
  corresponding to a subset `S ⊆ Fin n`.
* `CslibFrontier.Foundations.Data.MvPolynomial.multilinearMobiusCoeff`: alternating Möbius
  inversion sum recovering the coefficient of `∏_{j ∈ S} X_j` from evaluations on `{0, 1}^n`.

## Main results

* `CslibFrontier.Foundations.Data.MvPolynomial.multilinearMobiusCoeff_eq_coeff`: for any
  multilinear polynomial `f ∈ F[X_0, ..., X_{n-1}]` over any field `F`,
  `multilinearMobiusCoeff (fun T ↦ eval (booleanIndicator T) f) S = f.coeff (subsetMonom S)`.
* `CslibFrontier.Foundations.Data.MvPolynomial.exists_bool_eval_ne_zero_of_isMultilinear`: every
  nonzero multilinear polynomial over any field evaluates to a nonzero scalar at some point in
  `{0, 1}^n`.
-/

public section

namespace CslibFrontier.Foundations.Data.MvPolynomial

open Finset _root_.MvPolynomial

section MultilinearMobius

variable {F : Type*} [Field F] {n : ℕ}

/-- A multivariate polynomial is multilinear if every variable has individual degree at most `1`. -/
@[expose]
def IsMultilinearPoly {σ : Type*} (f : MvPolynomial σ F) : Prop :=
  ∀ i : σ, f.degreeOf i ≤ 1

/-- Boolean indicator vector `1_T ∈ {0, 1}^n` of a subset `T ⊆ Fin n`. -/
def booleanIndicator (T : Finset (Fin n)) : Fin n → F :=
  fun j ↦ if j ∈ T then 1 else 0

/-- Monomial exponent `e_S = ∑_{j ∈ S} single j 1 : Fin n →₀ ℕ` of a subset `S ⊆ Fin n`. -/
noncomputable def subsetMonom (S : Finset (Fin n)) : Fin n →₀ ℕ :=
  S.sum fun j ↦ Finsupp.single j 1

theorem subsetMonom_apply (S : Finset (Fin n)) (j : Fin n) :
    subsetMonom S j = if j ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [subsetMonom]
  | insert a s ha ih =>
    simp only [subsetMonom, Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert]
    rw [← subsetMonom, ih]
    by_cases hja : a = j
    · subst hja; simp [ha]
    · simp [hja, Ne.symm hja]

theorem subsetMonom_support (S : Finset (Fin n)) : (subsetMonom S).support = S := by
  ext j
  simp only [Finsupp.mem_support_iff, subsetMonom_apply]
  by_cases hj : j ∈ S <;> simp [hj]

theorem subsetMonom_sum (S : Finset (Fin n)) : (subsetMonom S).sum (fun _ e ↦ e) = S.card := by
  rw [Finsupp.sum, subsetMonom_support]
  calc ∑ j ∈ S, subsetMonom S j
      = ∑ _j ∈ S, 1 := Finset.sum_congr rfl fun j hj ↦ by simp [subsetMonom_apply, hj]
    _ = S.card := by simp

theorem eq_subsetMonom_of_le_one {m : Fin n →₀ ℕ} (hm : ∀ j : Fin n, m j ≤ 1) :
    m = subsetMonom m.support := by
  ext j
  rw [subsetMonom_apply]
  by_cases hj : j ∈ m.support
  · have h1 := hm j; have h2 := Finsupp.mem_support_iff.mp hj; simp only [hj, ↓reduceIte]; omega
  · simp only [hj, ↓reduceIte]; exact Finsupp.notMem_support_iff.mp hj

private theorem eval_booleanIndicator_monomial {m : Fin n →₀ ℕ} (c : F) (T : Finset (Fin n)) :
    eval (booleanIndicator (F := F) T) (monomial m c) = if m.support ⊆ T then c else 0 := by
  classical
  rw [MvPolynomial.eval_monomial]
  by_cases hsub : m.support ⊆ T
  · simp only [hsub, ↓reduceIte]
    have hp : (m.prod fun j e ↦ booleanIndicator (F := F) T j ^ e) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp only [booleanIndicator, hsub hj, ↓reduceIte, one_pow]
    rw [hp, mul_one]
  · simp only [hsub, ↓reduceIte]
    obtain ⟨j, hj, hjT⟩ := Finset.not_subset.mp hsub
    have hp : (m.prod fun t e ↦ booleanIndicator (F := F) T t ^ e) = 0 :=
      Finset.prod_eq_zero hj (by
        simp only [booleanIndicator, hjT, ↓reduceIte, zero_pow (Finsupp.mem_support_iff.mp hj)])
    rw [hp, mul_zero]

private theorem alternating_sum_powerset (D : Finset (Fin n)) :
    ∑ R ∈ D.powerset, (-1 : F) ^ (D.card - R.card) = if D = ∅ then 1 else 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert a D' ha ih =>
    have hne : insert a D' ≠ ∅ := Finset.insert_ne_empty a D'
    simp only [hne, ↓reduceIte]
    rw [Finset.powerset_insert]
    have hdisj : Disjoint D'.powerset (D'.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro R h1 h2
      obtain ⟨R', _, rfl⟩ := Finset.mem_image.mp h2
      exact ha (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a R'))
    rw [Finset.sum_union hdisj, Finset.sum_image (fun R₁ hR₁ R₂ hR₂ hEq ↦ by
      have ha1 : a ∉ R₁ := fun h ↦ ha (Finset.mem_powerset.mp hR₁ h)
      have ha2 : a ∉ R₂ := fun h ↦ ha (Finset.mem_powerset.mp hR₂ h)
      have := congrArg (fun s ↦ s.erase a) hEq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this)]
    have h1 : ∑ R ∈ D'.powerset, (-1 : F) ^ ((insert a D').card - R.card) =
        -(∑ R ∈ D'.powerset, (-1 : F) ^ (D'.card - R.card)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun R hR ↦ ?_
      have hle : R.card ≤ D'.card := Finset.card_le_card (Finset.mem_powerset.mp hR)
      rw [Finset.card_insert_of_notMem ha, show D'.card + 1 - R.card = (D'.card - R.card) + 1 by
        omega, pow_succ]
      ring
    have h2 : ∑ R ∈ D'.powerset, (-1 : F) ^ ((insert a D').card - (insert a R).card) =
        ∑ R ∈ D'.powerset, (-1 : F) ^ (D'.card - R.card) := by
      refine Finset.sum_congr rfl fun R hR ↦ ?_
      have haR : a ∉ R := fun h ↦ ha (Finset.mem_powerset.mp hR h)
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haR,
        Nat.add_sub_add_right]
    rw [h1, h2, neg_add_cancel]

/-- Möbius-inversion formula recovering the coefficient of `∏_{j ∈ S} X_j` of a multilinear
polynomial from its Boolean-cube evaluations `vals T = f(1_T)` (`T ⊆ S`). -/
def multilinearMobiusCoeff (vals : Finset (Fin n) → F) (S : Finset (Fin n)) : F :=
  ∑ T ∈ S.powerset, (-1 : F) ^ (S.card - T.card) * vals T

/-- Exact coefficient recovery on `{0, 1}^n` for every multilinear polynomial over an arbitrary
field `F`. -/
theorem multilinearMobiusCoeff_eq_coeff {f : MvPolynomial (Fin n) F} (hml : IsMultilinearPoly f)
    (vals : Finset (Fin n) → F) (S : Finset (Fin n))
    (hvals : ∀ T ⊆ S, vals T = eval (booleanIndicator (F := F) T) f) :
    multilinearMobiusCoeff vals S = f.coeff (subsetMonom S) := by
  classical
  have h1 : multilinearMobiusCoeff vals S =
      ∑ T ∈ S.powerset, (-1 : F) ^ (S.card - T.card) * eval (booleanIndicator (F := F) T) f :=
    Finset.sum_congr rfl fun T hT ↦ by rw [hvals T (Finset.mem_powerset.mp hT)]
  rw [h1]
  have h2 : ∑ T ∈ S.powerset, (-1 : F) ^ (S.card - T.card) * eval (booleanIndicator (F := F) T) f =
      ∑ m ∈ f.support,
        (∑ T ∈ S.powerset, (-1 : F) ^ (S.card - T.card) *
          (if m.support ⊆ T then f.coeff m else 0)) := by
    trans ∑ T ∈ S.powerset, ∑ m ∈ f.support,
        (-1 : F) ^ (S.card - T.card) * (if m.support ⊆ T then f.coeff m else 0)
    · refine Finset.sum_congr rfl fun T _ ↦ ?_
      conv_lhs => rw [f.as_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [eval_booleanIndicator_monomial]
    · exact Finset.sum_comm
  rw [h2]
  have hinner (m : Fin n →₀ ℕ) (hm : m ∈ f.support) :
      (∑ T ∈ S.powerset, (-1 : F) ^ (S.card - T.card) *
        (if m.support ⊆ T then f.coeff m else 0)) =
        if m = subsetMonom S then f.coeff m else 0 := by
    have hml_m : ∀ j : Fin n, m j ≤ 1 := fun j ↦ by
      have hj := hml j; rw [MvPolynomial.degreeOf_eq_sup] at hj
      exact (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s j) hm).trans hj
    have hm_eq : m = subsetMonom m.support := eq_subsetMonom_of_le_one hml_m
    by_cases hsub : m.support ⊆ S
    · let D : Finset (Fin n) := S \ m.support
      have hfilt : ∑ T ∈ S.powerset, (-1 : F) ^ (S.card - T.card) *
            (if m.support ⊆ T then f.coeff m else 0) =
          (∑ T ∈ S.powerset.filter (fun T ↦ m.support ⊆ T), (-1 : F) ^ (S.card - T.card)) *
            f.coeff m := by
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        split_ifs <;> simp
      rw [hfilt]
      have hbij : ∑ T ∈ S.powerset.filter (fun T ↦ m.support ⊆ T), (-1 : F) ^ (S.card - T.card) =
          ∑ R ∈ D.powerset, (-1 : F) ^ (D.card - R.card) := by
        refine Finset.sum_bij (fun T _ ↦ T \ m.support) ?_ ?_ ?_ ?_
        · intro T hT
          have hTS := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hTS Finset.Subset.rfl)
        · intro T₁ hT₁ T₂ hT₂ hEq
          have h1 := (Finset.mem_filter.mp hT₁).2
          have h2 := (Finset.mem_filter.mp hT₂).2
          rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, hEq]
        · intro R hR
          have hRD := Finset.mem_powerset.mp hR
          have hdisj : Disjoint m.support R :=
            Finset.disjoint_left.mpr fun x hx hxR ↦ (Finset.mem_sdiff.mp (hRD hxR)).2 hx
          refine ⟨m.support ∪ R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.union_subset hsub (hRD.trans Finset.sdiff_subset)), Finset.subset_union_left⟩,
            ?_⟩
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hnot⟩ ↦ h.resolve_left hnot,
            fun hxR ↦ ⟨Or.inr hxR, fun hx ↦ Finset.disjoint_left.mp hdisj hx hxR⟩⟩
        · intro T hT
          have hTS := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
          have hmT := (Finset.mem_filter.mp hT).2
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_sdiff_of_subset hmT]
          have hle1 := Finset.card_le_card hsub
          have hle2 := Finset.card_le_card hmT
          have hle3 := Finset.card_le_card hTS
          congr 1; omega
      rw [hbij, alternating_sum_powerset D]
      have hD_iff : D = ∅ ↔ m = subsetMonom S := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        constructor
        · intro hSm
          have hsup : m.support = S := Finset.Subset.antisymm hsub hSm
          rw [hm_eq, hsup]
        · intro hEq; rw [hEq, subsetMonom_support]
      by_cases hEq : m = subsetMonom S
      · simp [hD_iff.mpr hEq, hEq]
      · simp [mt hD_iff.mp hEq, hEq]
    · have hne : m ≠ subsetMonom S := fun h ↦ hsub (by rw [h, subsetMonom_support])
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hnot : ¬ m.support ⊆ T := fun h ↦ hsub (h.trans (Finset.mem_powerset.mp hT))
      simp [hnot]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  by_cases hm : subsetMonom S ∈ f.support
  · simp [hm]
  · simp [hm, MvPolynomial.notMem_support_iff.mp hm]

/-- Every nonzero multilinear polynomial over any field evaluates to a nonzero scalar at some
Boolean vector `x ∈ {0, 1}^n`. -/
theorem exists_bool_eval_ne_zero_of_isMultilinear {f : MvPolynomial (Fin n) F}
    (hml : IsMultilinearPoly f) (hf : f ≠ 0) :
    ∃ x : Fin n → F, (∀ j : Fin n, x j = 0 ∨ x j = 1) ∧ eval x f ≠ 0 := by
  classical
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image f.support (fun m ↦ m.support.card) hne
  let x : Fin n → F := fun j ↦ if j ∈ m₀.support then 1 else 0
  have hml_le (m : Fin n →₀ ℕ) (hm : m ∈ f.support) (j : Fin n) : m j ≤ 1 := by
    have h1 := hml j; rw [MvPolynomial.degreeOf_eq_sup] at h1
    exact (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s j) hm).trans h1
  refine ⟨x, fun j ↦ by by_cases h : j ∈ m₀.support <;> simp only [x, h, ↓reduceIte, or_true,
      true_or], ?_⟩
  rw [f.as_sum, map_sum, Finset.sum_eq_single m₀]
  · rw [MvPolynomial.eval_monomial]
    have hp : (m₀.prod fun j e ↦ x j ^ e) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp only [x, hj, ↓reduceIte, one_pow]
    rw [hp, mul_one]; exact MvPolynomial.mem_support_iff.mp hm₀
  · intro m hm hne_m
    rw [MvPolynomial.eval_monomial]
    have hnsup : ¬ m.support ⊆ m₀.support := by
      intro hsub
      have hcard : m.support.card = m₀.support.card :=
        le_antisymm (Finset.card_le_card hsub) (hmin m hm)
      have heq_sup : m.support = m₀.support :=
        Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      apply hne_m; ext j
      have h1 := hml_le m hm j; have h2 := hml_le m₀ hm₀ j
      by_cases hj : j ∈ m.support
      · have hj0 : j ∈ m₀.support := heq_sup ▸ hj
        have := Finsupp.mem_support_iff.mp hj; have := Finsupp.mem_support_iff.mp hj0; omega
      · have hj0 : j ∉ m₀.support := heq_sup ▸ hj
        rw [Finsupp.notMem_support_iff.mp hj, Finsupp.notMem_support_iff.mp hj0]
    obtain ⟨j, hj, hj0⟩ := Finset.not_subset.mp hnsup
    have hprod0 : (m.prod fun t e ↦ x t ^ e) = 0 :=
      Finset.prod_eq_zero hj (by simp only [x, hj0, ↓reduceIte,
        zero_pow (Finsupp.mem_support_iff.mp hj)])
    rw [hprod0, mul_zero]
  · intro h; exact absurd hm₀ h

end MultilinearMobius

end CslibFrontier.Foundations.Data.MvPolynomial
