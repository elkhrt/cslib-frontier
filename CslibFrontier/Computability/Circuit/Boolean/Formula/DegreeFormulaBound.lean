/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Foundations.BooleanAnalysis.Degree

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Granularity and Formula Size Bounds from Real Degree

Proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the Fourier
granularity theorem for low-degree Boolean functions (every Fourier coefficient of a degree-`d`
Boolean function is an integer multiple of `2⁻ᵈ`), the resulting `4⁻ᵈ` lower bound on the
top-degree Fourier tail, and an exponential-in-`d` De Morgan formula size upper bound `d * 64^d`
via Möbius expansion modulo `2` and balanced binary parity trees.

## Main definitions

None (uses `Cslib.BitString.totalDegree`, `Cslib.BitString.fourierCoeff`, and
`Cslib.Circuits.Boolean.formulaSize`).

## Main results

- `CslibFrontier.Circuits.Boolean.fourierCoeff_eq_int_div_two_pow`: every Fourier coefficient of a
  Boolean function `f` of real degree `d` is an integer multiple of `2⁻ᵈ`.
- `CslibFrontier.Circuits.Boolean.inv_four_pow_le_fourierTail_of_totalDegree`: for every
  non-constant
  Boolean function `f` of real degree `d ≥ 1`, `4⁻ᵈ ≤ ∑_{|S| ≥ d} f̂(S)²`.
- `CslibFrontier.Circuits.Boolean.formulaSize_le_of_totalDegree`: every Boolean function `f` of real
  degree `d` satisfies `formulaSize f ≤ d * 64^d` (and `0` when `d = 0`).
-/

public section

namespace CslibFrontier.Circuits.Boolean

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators

/-! ### 1. Möbius Inversion and Fourier Granularity -/

section FourierGranularity

private theorem sum_powerset_neg_one_pow {α R : Type*} [DecidableEq α] [CommRing R]
    (U : Finset α) :
    ∑ B ∈ U.powerset, (-1 : R) ^ B.card = if U = ∅ then 1 else 0 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hterm : ∀ x ∈ s.powerset,
            (-1 : R) ^ (insert a x).card = -((-1 : R) ^ x.card) := by
          intro x hx
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.card_insert_of_notMem hax, pow_succ]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, add_neg_cancel,
          ite_eq_right_iff.mpr fun h => (Finset.insert_ne_empty a s h).elim]
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using congrArg (·.erase a) hxy
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))

private def indBit {n : ℕ} (A : Finset (Fin n)) : BitString n :=
  fun i => decide (i ∈ A)

private def mobiusCoeff {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) : ℤ :=
  ∑ A ∈ S.powerset, (-1 : ℤ) ^ (S.card - A.card) * (if f (indBit A) then 1 else 0)

private theorem monomial_indBit {n : ℕ} {R : Type*} [CommRing R] (U A : Finset (Fin n)) :
    monomial R U (indBit A) = if U ⊆ A then 1 else 0 := by
  rw [monomial_apply]
  congr 1
  simp [indBit, Finset.subset_iff]

private theorem sum_filter_subset_neg_one_pow {n : ℕ} {R : Type*} [CommRing R]
    (U S : Finset (Fin n)) (hUS : U ⊆ S) :
    ∑ A ∈ S.powerset.filter (fun A => U ⊆ A), (-1 : R) ^ (S.card - A.card) =
      if U = S then 1 else 0 := by
  have hbij : ∑ A ∈ S.powerset.filter (fun A => U ⊆ A), (-1 : R) ^ (S.card - A.card) =
      ∑ B ∈ (S \ U).powerset, (-1 : R) ^ B.card := by
    refine Finset.sum_bij (fun A _ => S \ A) ?_ ?_ ?_ ?_
    · intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAS, hUA⟩
      rw [Finset.mem_powerset]
      intro i hi
      rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiA⟩
      exact Finset.mem_sdiff.mpr ⟨hiS, fun hiU => hiA (hUA hiU)⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      have h1 : A₁ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₁).1
      have h2 : A₂ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₂).1
      rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
    · intro B hB
      have hBSU : B ⊆ S \ U := Finset.mem_powerset.mp hB
      have hBS : B ⊆ S := hBSU.trans Finset.sdiff_subset
      refine ⟨S \ B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩, ?_⟩
      · intro i hiU
        exact Finset.mem_sdiff.mpr ⟨hUS hiU, fun hiB => (Finset.mem_sdiff.mp (hBSU hiB)).2 hiU⟩
      · exact Finset.sdiff_sdiff_eq_self hBS
    · intro A hA
      have hAS : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      rw [Finset.card_sdiff_of_subset hAS]
  rw [hbij, sum_powerset_neg_one_pow]
  by_cases heq : U = S
  · subst heq; simp
  · have hne : S \ U ≠ ∅ := by
      intro hempty
      have hSU : S ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact heq (Finset.Subset.antisymm hUS hSU)
    simp [heq, hne]

private theorem sum_mobiusCoeff_mul_ind_int {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    ∑ S : Finset (Fin n),
      mobiusCoeff f S * (if ∀ i ∈ S, x i = true then (1 : ℤ) else 0) =
        if f x then 1 else 0 := by
  let X : Finset (Fin n) := Finset.univ.filter (fun i => x i = true)
  have hxX : indBit X = x := by
    funext i
    simp [indBit, X]
  have hsub : ∀ S : Finset (Fin n), (∀ i ∈ S, x i = true) ↔ S ⊆ X := by
    intro S
    simp [X, Finset.subset_iff]
  have h1 : ∑ S : Finset (Fin n),
      mobiusCoeff f S * (if ∀ i ∈ S, x i = true then (1 : ℤ) else 0) =
      ∑ S ∈ X.powerset, mobiusCoeff f S := by
    trans ∑ S : Finset (Fin n), if S ∈ X.powerset then mobiusCoeff f S else 0
    · refine Finset.sum_congr rfl fun S _ => ?_
      simp [Finset.mem_powerset, hsub S]
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp
  rw [h1]
  simp only [mobiusCoeff]
  trans ∑ S ∈ X.powerset, ∑ A ∈ X.powerset,
      if A ⊆ S then (-1 : ℤ) ^ (S.card - A.card) * (if f (indBit A) then 1 else 0) else 0
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hSX : S ⊆ X := Finset.mem_powerset.mp hS
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext A
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hAS => ⟨hAS.trans hSX, hAS⟩, fun h => h.2⟩
  · rw [Finset.sum_comm]
    trans ∑ A ∈ X.powerset, (if f (indBit A) then (1 : ℤ) else 0) *
        (∑ S ∈ X.powerset.filter (fun S => A ⊆ S), (-1 : ℤ) ^ (S.card - A.card))
    · refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => by ring
    · have hinner : ∀ A ∈ X.powerset,
          (if f (indBit A) then (1 : ℤ) else 0) *
            (∑ S ∈ X.powerset.filter (fun S => A ⊆ S), (-1 : ℤ) ^ (S.card - A.card)) =
          if A = X then (if f (indBit X) then 1 else 0) else 0 := by
        intro A hA
        have hAX : A ⊆ X := Finset.mem_powerset.mp hA
        have hbij : ∑ S ∈ X.powerset.filter (fun S => A ⊆ S), (-1 : ℤ) ^ (S.card - A.card) =
            ∑ B ∈ (X \ A).powerset, (-1 : ℤ) ^ B.card := by
          refine Finset.sum_bij (fun S _ => S \ A) ?_ ?_ ?_ ?_
          · intro S hS
            rcases Finset.mem_filter.mp hS with ⟨hSX, _⟩
            exact Finset.mem_powerset.mpr
              (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSX) (Finset.Subset.refl A))
          · intro S₁ hS₁ S₂ hS₂ heq
            have h1 : A ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
            have h2 : A ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
            rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
          · intro B hB
            have hBXA : B ⊆ X \ A := Finset.mem_powerset.mp hB
            have hBX : B ⊆ X := hBXA.trans Finset.sdiff_subset
            have hdisj : Disjoint B A :=
              Finset.disjoint_of_subset_left hBXA disjoint_sdiff_self_left
            refine ⟨B ∪ A, Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.union_subset hBX hAX), Finset.subset_union_right⟩,
              ?_⟩
            exact Finset.union_sdiff_cancel_right hdisj
          · intro S hS
            rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hS).2]
        rw [hbij, sum_powerset_neg_one_pow]
        by_cases hAeq : A = X
        · subst hAeq; simp
        · have hne : X \ A ≠ ∅ := fun he =>
            hAeq (Finset.Subset.antisymm hAX (Finset.sdiff_eq_empty_iff_subset.mp he))
          simp [hAeq, hne]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      simp [hxX]

private theorem sum_mobiusCoeff_mul_monomial_real {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) :
    ∑ S : Finset (Fin n), (mobiusCoeff f S : ℝ) * monomial ℝ S x = bitVal ℝ (f x) := by
  have hint := sum_mobiusCoeff_mul_ind_int f x
  have hcast : ((∑ S : Finset (Fin n),
      mobiusCoeff f S * (if ∀ i ∈ S, x i = true then (1 : ℤ) else 0) : ℤ) : ℝ) =
      ((if f x then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast hint
  rw [Int.cast_sum] at hcast
  convert hcast using 1
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [Int.cast_mul, monomial_apply]
    split_ifs <;> simp
  · cases f x <;> simp

private theorem mobius_unique_real {n : ℕ} (α : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) *
      (∑ U : Finset (Fin n), α U * monomial ℝ U (indBit A)) = α S := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ U : Finset (Fin n),
      ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) * (α U * monomial ℝ U (indBit A)) =
        if U = S then α S else 0 := by
    intro U
    simp_rw [monomial_indBit]
    by_cases hUS : U ⊆ S
    · trans α U * ∑ A ∈ S.powerset.filter (fun A => U ⊆ A), (-1 : ℝ) ^ (S.card - A.card)
      · rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
      · rw [sum_filter_subset_neg_one_pow U S hUS]
        split_ifs with h
        · subst h; ring
        · ring
    · have hne : U ≠ S := fun h => hUS (h ▸ Finset.Subset.refl U)
      rw [ite_eq_right_iff.mpr fun h => (hne h).elim]
      refine Finset.sum_eq_zero fun A hA => ?_
      have hAS : A ⊆ S := Finset.mem_powerset.mp hA
      have hnot : ¬ U ⊆ A := fun hUA => hUS (hUA.trans hAS)
      simp [hnot]
  rw [Finset.sum_congr rfl fun U _ => hterm U]
  simp

private theorem chi_eq_sum_monomial {n : ℕ} (T : Finset (Fin n)) (x : BitString n) :
    chi ℝ T x = ∑ S ∈ T.powerset, (-2 : ℝ) ^ S.card * monomial ℝ S x := by
  have hchi : chi ℝ T x = ∏ i ∈ T, ((-2 : ℝ) * bitVal ℝ (x i) + 1) := by
    rw [chi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [neg_one_pow_toNat_eq_one_sub_two_mul_bitVal]
    ring
  rw [hchi, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
  rfl

private theorem monomial_eq_sum_chi {n : ℕ} (S : Finset (Fin n)) (x : BitString n) :
    monomial ℝ S x = (1 / 2 : ℝ) ^ S.card *
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * chi ℝ T x := by
  have hmon : monomial ℝ S x = ∏ i ∈ S, ((1 / 2 : ℝ) * ((-1 : ℝ) * signVal (x i) + 1)) := by
    rw [monomial]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [signVal_eq_one_sub_two_mul_bitVal]
    ring
  rw [hmon, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_add]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  rw [chi]
  refine Finset.prod_congr rfl fun i _ => signVal_eq_neg_one_pow (x i)

private theorem mobiusCoeff_eq_sum_fourierCoeff {n : ℕ} (f : BooleanFunction n)
    {S : Finset (Fin n)} (hS : S ≠ ∅) :
    (mobiusCoeff f S : ℝ) = -(1 / 2 : ℝ) * (-2 : ℝ) ^ S.card *
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => S ⊆ T),
        fourierCoeff (fun x => signVal (f x)) T := by
  let α : Finset (Fin n) → ℝ := fun U =>
    (if U = ∅ then (1 / 2 : ℝ) else 0) -
      (1 / 2 : ℝ) * (-2 : ℝ) ^ U.card *
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => U ⊆ T),
          fourierCoeff (fun x => signVal (f x)) T
  have hrep : ∀ x : BitString n,
      bitVal ℝ (f x) = ∑ U : Finset (Fin n), α U * monomial ℝ U x := by
    intro x
    have hbit : bitVal ℝ (f x) = (1 / 2 : ℝ) - (1 / 2 : ℝ) * signVal (f x) := by
      rw [signVal_eq_one_sub_two_mul_bitVal]; ring
    rw [hbit, ← sum_fourierCoeff_mul_chi (fun y => signVal (f y)) x]
    have hexp : ∑ T : Finset (Fin n), fourierCoeff (fun y => signVal (f y)) T * chi ℝ T x =
        ∑ U : Finset (Fin n),
          ((-2 : ℝ) ^ U.card *
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => U ⊆ T),
              fourierCoeff (fun y => signVal (f y)) T) * monomial ℝ U x := by
      simp_rw [chi_eq_sum_monomial, Finset.mul_sum]
      trans ∑ T : Finset (Fin n), ∑ U : Finset (Fin n),
          if U ⊆ T then fourierCoeff (fun y => signVal (f y)) T *
            ((-2 : ℝ) ^ U.card * monomial ℝ U x) else 0
      · refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext U; simp [Finset.mem_powerset]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ => by ring
    rw [hexp, Finset.mul_sum]
    have hsplit : ∑ U : Finset (Fin n), α U * monomial ℝ U x =
        (∑ U : Finset (Fin n), (if U = ∅ then (1 / 2 : ℝ) else 0) * monomial ℝ U x) -
        (∑ U : Finset (Fin n), (1 / 2 : ℝ) *
          (((-2 : ℝ) ^ U.card *
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => U ⊆ T),
              fourierCoeff (fun y => signVal (f y)) T) * monomial ℝ U x)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun U _ => by simp only [α]; ring
    rw [hsplit]
    have hconst : ∑ U : Finset (Fin n), (if U = ∅ then (1 / 2 : ℝ) else 0) * monomial ℝ U x =
        1 / 2 := by
      simp [monomial_empty]
    rw [hconst]
  have hmob : (mobiusCoeff f S : ℝ) =
      ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) * bitVal ℝ (f (indBit A)) := by
    simp only [mobiusCoeff, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    refine Finset.sum_congr rfl fun A _ => ?_
    cases f (indBit A) <;> simp
  rw [hmob]
  simp_rw [hrep]
  rw [mobius_unique_real α S]
  simp only [α, hS, ↓reduceIte, zero_sub]
  ring

private theorem exists_fourierCoeff_ne_zero_of_mobiusCoeff_ne_zero {n : ℕ} (f : BooleanFunction n)
    {S : Finset (Fin n)} (hS : S ≠ ∅) (hM : mobiusCoeff f S ≠ 0) :
    ∃ T : Finset (Fin n), S ⊆ T ∧ fourierCoeff (fun x => signVal (f x)) T ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hreal := mobiusCoeff_eq_sum_fourierCoeff f hS
  have hzero : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => S ⊆ T),
      fourierCoeff (fun x => signVal (f x)) T = 0 :=
    Finset.sum_eq_zero fun T hT => hnone T (Finset.mem_filter.mp hT).2
  rw [hzero, mul_zero] at hreal
  exact hM (Int.cast_eq_zero.mp hreal)

private theorem mobiusCoeff_eq_zero_of_totalDegree_lt {n : ℕ} (f : BooleanFunction n)
    {S : Finset (Fin n)} (hS : totalDegree (fun x => signVal (f x)) < S.card) :
    mobiusCoeff f S = 0 := by
  have hSne : S ≠ ∅ := by
    intro h; subst h; simp at hS
  by_contra hne
  rcases exists_fourierCoeff_ne_zero_of_mobiusCoeff_ne_zero f hSne hne with ⟨T, hST, hTne⟩
  have hTle : T.card ≤ totalDegree (fun x => signVal (f x)) :=
    card_le_totalDegree_of_fourierCoeff_ne_zero hTne
  have hSle : S.card ≤ T.card := Finset.card_le_card hST
  omega

/-- **Fourier granularity**: for every Boolean function `f : {0, 1}^n → {0, 1}` of real degree
`d = totalDegree (signVal ∘ f)`, every Fourier coefficient `f̂(U)` is an integer multiple of
`2⁻ᵈ`. -/
theorem fourierCoeff_eq_int_div_two_pow {n : ℕ} (f : BooleanFunction n) (U : Finset (Fin n)) :
    ∃ k : ℤ, fourierCoeff (fun x => signVal (f x)) U =
      (k : ℝ) / (2 : ℝ) ^ totalDegree (fun x => signVal (f x)) := by
  set d := totalDegree (fun x => signVal (f x))
  have hsign : (fun x : BitString n => signVal (f x)) =
      fun x => (1 : ℝ) - 2 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
        (mobiusCoeff f S : ℝ) * monomial ℝ S x := by
    funext x
    rw [signVal_eq_one_sub_two_mul_bitVal, ← sum_mobiusCoeff_mul_monomial_real f x]
    congr 2
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
    have hgt : d < S.card := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact hnot
    simp [mobiusCoeff_eq_zero_of_totalDegree_lt f hgt]
  have hfc_mon : ∀ S : Finset (Fin n),
      fourierCoeff (monomial ℝ S) U =
        if U ⊆ S then (-1 : ℝ) ^ U.card * (1 / 2 : ℝ) ^ S.card else 0 := by
    intro S
    have hfun : monomial ℝ S = fun x =>
        (1 / 2 : ℝ) ^ S.card * ∑ T : Finset (Fin n),
          (if T ⊆ S then (-1 : ℝ) ^ T.card else 0) * chi ℝ T x := by
      funext x
      rw [monomial_eq_sum_chi]
      congr 1
      simp only [ite_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T; simp [Finset.mem_powerset]
    rw [hfun, fourierCoeff_const_mul, fourierCoeff_sum_mul_chi]
    split_ifs <;> ring
  have hfc_sum : fourierCoeff
      (fun x => ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
        (mobiusCoeff f S : ℝ) * monomial ℝ S x) U =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
        (mobiusCoeff f S : ℝ) * fourierCoeff (monomial ℝ S) U := by
    trans fourierCoeff (fun x => ∑ S : Finset (Fin n),
        (if S.card ≤ d then (mobiusCoeff f S : ℝ) else 0) * monomial ℝ S x) U
    · congr 1; funext x
      simp only [ite_mul, zero_mul, ← Finset.sum_filter]
    · rw [fourierCoeff_sum_mul]
      simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  have hfc : fourierCoeff (fun x => signVal (f x)) U =
      (if U = ∅ then (1 : ℝ) else 0) -
        2 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
          (mobiusCoeff f S : ℝ) *
            (if U ⊆ S then (-1 : ℝ) ^ U.card * (1 / 2 : ℝ) ^ S.card else 0) := by
    rw [hsign, fourierCoeff_sub, fourierCoeff_const, fourierCoeff_const_mul, hfc_sum]
    simp_rw [hfc_mon]
  let k : ℤ := (if U = ∅ then (2 : ℤ) ^ d else 0) -
      2 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
        mobiusCoeff f S * (if U ⊆ S then (-1 : ℤ) ^ U.card * (2 : ℤ) ^ (d - S.card) else 0)
  refine ⟨k, ?_⟩
  have h2pos : (2 : ℝ) ^ d ≠ 0 := by positivity
  rw [eq_div_iff h2pos, hfc]
  have hcast : (k : ℝ) = (if U = ∅ then (2 : ℝ) ^ d else 0) -
      2 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
        (mobiusCoeff f S : ℝ) *
          (if U ⊆ S then (-1 : ℝ) ^ U.card * (2 : ℝ) ^ (d - S.card) else 0) := by
    simp only [k, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
    congr 1
    · split_ifs <;> simp
    · congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      congr 1
      split_ifs <;> simp
  rw [hcast, sub_mul, mul_assoc 2, Finset.sum_mul]
  congr 1
  · split_ifs <;> ring
  · congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSd : S.card ≤ d := (Finset.mem_filter.mp hS).2
    by_cases hUS : U ⊆ S
    · simp only [hUS, ↓reduceIte]
      have hpow : (1 / 2 : ℝ) ^ S.card * (2 : ℝ) ^ d = (2 : ℝ) ^ (d - S.card) := by
        have hdecomp : d = (d - S.card) + S.card := (Nat.sub_add_cancel hSd).symm
        conv_lhs => rw [hdecomp, pow_add]
        rw [one_div, inv_pow]
        have hne : (2 : ℝ) ^ S.card ≠ 0 := by positivity
        field_simp [hne]
      calc (mobiusCoeff f S : ℝ) * ((-1 : ℝ) ^ U.card * (1 / 2 : ℝ) ^ S.card) * (2 : ℝ) ^ d
          = (mobiusCoeff f S : ℝ) * ((-1 : ℝ) ^ U.card * ((1 / 2 : ℝ) ^ S.card * (2 : ℝ) ^ d)) := by
            ring
        _ = (mobiusCoeff f S : ℝ) * ((-1 : ℝ) ^ U.card * (2 : ℝ) ^ (d - S.card)) := by rw [hpow]
    · simp [hUS]

private theorem inv_four_pow_le_fourierCoeff_sq {n : ℕ} (f : BooleanFunction n)
    {U : Finset (Fin n)} (hU : fourierCoeff (fun x => signVal (f x)) U ≠ 0) :
    1 / (4 : ℝ) ^ totalDegree (fun x => signVal (f x)) ≤
      fourierCoeff (fun x => signVal (f x)) U ^ 2 := by
  set d := totalDegree (fun x => signVal (f x))
  rcases fourierCoeff_eq_int_div_two_pow f U with ⟨k, hk⟩
  have hk_ne : k ≠ 0 := by
    intro h0; subst h0; rw [Int.cast_zero, zero_div] at hk; exact hU hk
  have hk_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ k ^ 2 := by
      rcases lt_or_gt_of_ne hk_ne with h | h <;> nlinarith
    exact_mod_cast h1
  rw [hk, div_pow, show ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d by
    rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num]
  exact div_le_div_of_nonneg_right hk_sq (by positivity)

private theorem card_fourierSupport_le {n : ℕ} (f : BooleanFunction n) :
    (Finset.univ.filter (fun U : Finset (Fin n) =>
      fourierCoeff (fun x => signVal (f x)) U ≠ 0)).card ≤
        4 ^ totalDegree (fun x => signVal (f x)) := by
  set d := totalDegree (fun x => signVal (f x))
  set supp := Finset.univ.filter (fun U : Finset (Fin n) =>
    fourierCoeff (fun x => signVal (f x)) U ≠ 0)
  have hsum : (supp.card : ℝ) * (1 / (4 : ℝ) ^ d) ≤ 1 := by
    calc (supp.card : ℝ) * (1 / (4 : ℝ) ^ d)
        = ∑ _U ∈ supp, (1 / (4 : ℝ) ^ d) := by simp
      _ ≤ ∑ U ∈ supp, fourierCoeff (fun x => signVal (f x)) U ^ 2 :=
          Finset.sum_le_sum fun U hU =>
            inv_four_pow_le_fourierCoeff_sq f (Finset.mem_filter.mp hU).2
      _ ≤ ∑ U : Finset (Fin n), fourierCoeff (fun x => signVal (f x)) U ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = 1 := sum_fourierCoeff_sq_signVal f
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
  have hreal : (supp.card : ℝ) ≤ (4 : ℝ) ^ d := by
    have hmul := mul_le_mul_of_nonneg_right hsum h4pos.le
    have hne : (4 : ℝ) ^ d ≠ 0 := h4pos.ne'
    have hcancel : (supp.card : ℝ) * (1 / (4 : ℝ) ^ d) * (4 : ℝ) ^ d = (supp.card : ℝ) := by
      field_simp [hne]
    linarith
  exact_mod_cast hreal

/-- For every non-constant Boolean function `f` of real degree `d ≥ 1`, its Fourier tail weight
at degree at least `d` is at least `4⁻ᵈ`. -/
theorem inv_four_pow_le_fourierTail_of_totalDegree {n : ℕ} (f : BooleanFunction n)
    (hd : 1 ≤ totalDegree (fun x => signVal (f x))) :
    1 / (4 : ℝ) ^ totalDegree (fun x => signVal (f x)) ≤
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
        totalDegree (fun x => signVal (f x)) ≤ S.card),
        fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
  set d := totalDegree (fun x => signVal (f x))
  rcases exists_card_eq_totalDegree_fourierCoeff_ne_zero (f := fun x => signVal (f x))
    (by omega) with ⟨S, hScard, hSne⟩
  have hSmem : S ∈ Finset.univ.filter (fun T : Finset (Fin n) => d ≤ T.card) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ S, by omega⟩
  exact le_trans (inv_four_pow_le_fourierCoeff_sq f hSne)
    (Finset.single_le_sum (fun T _ => sq_nonneg _) hSmem)

end FourierGranularity

/-! ### 2. De Morgan Formula Size Bound from Real Degree -/

section DegreeFormulaBound

private noncomputable def andFinset {n : ℕ} (S : Finset (Fin n)) : Formula signature n :=
  S.toList.foldr (fun i acc => Formula.and (Formula.input i) acc) (Formula.const true)

private theorem eval_andFinset {n : ℕ} (S : Finset (Fin n)) (x : BitString n) :
    (andFinset S).eval interpretation x = decide (∀ i ∈ S, x i = true) := by
  have hfold : ∀ l : List (Fin n),
      (l.foldr (fun i acc => Formula.and (Formula.input i) acc) (Formula.const true)).eval
        interpretation x = decide (∀ i ∈ l, x i = true) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons, Formula.eval_and, Formula.eval_input, ih]
      by_cases ha : x a = true <;> by_cases hl : ∀ i ∈ l, x i = true <;> simp [ha, hl]
  rw [andFinset, hfold]
  congr 1
  simp only [Finset.mem_toList]

private theorem leafSize_andFinset {n : ℕ} (S : Finset (Fin n)) :
    (andFinset S).leafSize = S.card := by
  have hfold : ∀ l : List (Fin n),
      (l.foldr (fun i acc => Formula.and (Formula.input i) acc) (Formula.const true)).leafSize =
        l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons, Formula.leafSize_and, Formula.leafSize_input, ih,
        List.length_cons]
      omega
  rw [andFinset, hfold, Finset.length_toList]

private def xorFormula {n : ℕ} (F G : Formula signature n) : Formula signature n :=
  (F.and G.not).or (F.not.and G)

private theorem eval_xorFormula {n : ℕ} (F G : Formula signature n) (x : BitString n) :
    (xorFormula F G).eval interpretation x =
      xor (F.eval interpretation x) (G.eval interpretation x) := by
  simp only [xorFormula, Formula.eval_or, Formula.eval_and, Formula.eval_not]
  cases F.eval interpretation x <;> cases G.eval interpretation x <;> rfl

private theorem leafSize_xorFormula {n : ℕ} (F G : Formula signature n) :
    (xorFormula F G).leafSize = 2 * F.leafSize + 2 * G.leafSize := by
  simp only [xorFormula, Formula.leafSize_or, Formula.leafSize_and, Formula.leafSize_not]
  omega

private def balancedXor {n : ℕ} : List (Formula signature n) → Formula signature n
  | [] => Formula.const false
  | [F] => F
  | F :: G :: rest =>
      let m := (F :: G :: rest).length / 2
      xorFormula (balancedXor ((F :: G :: rest).take m)) (balancedXor ((F :: G :: rest).drop m))
termination_by l => l.length
decreasing_by
  · simp only [List.length_take, List.length_cons]; omega
  · simp only [List.length_drop, List.length_cons]; omega

private theorem eval_balancedXor {n : ℕ} (l : List (Formula signature n)) (x : BitString n) :
    (balancedXor l).eval interpretation x =
      l.foldr (fun F acc => xor (F.eval interpretation x) acc) false := by
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | ind k ih =>
    match l with
    | [] => simp [balancedXor]
    | [F] => simp [balancedXor]
    | F :: G :: rest =>
      have ht_lt : ((F :: G :: rest).take ((F :: G :: rest).length / 2)).length < k := by
        simp only [List.length_take, List.length_cons] at hlen ⊢; omega
      have hd_lt : ((F :: G :: rest).drop ((F :: G :: rest).length / 2)).length < k := by
        simp only [List.length_drop, List.length_cons] at hlen ⊢; omega
      have hfold_append : ∀ a b : List (Formula signature n),
          (a ++ b).foldr (fun H acc => xor (H.eval interpretation x) acc) false =
            xor (a.foldr (fun H acc => xor (H.eval interpretation x) acc) false)
                (b.foldr (fun H acc => xor (H.eval interpretation x) acc) false) := by
        intro a b
        induction a with
        | nil => simp
        | cons h t iha =>
          simp only [List.cons_append, List.foldr_cons, iha, Bool.xor_assoc]
      have heq_unfold : balancedXor (F :: G :: rest) =
          xorFormula (balancedXor ((F :: G :: rest).take ((F :: G :: rest).length / 2)))
            (balancedXor ((F :: G :: rest).drop ((F :: G :: rest).length / 2))) := by
        rw [balancedXor]
      rw [heq_unfold, eval_xorFormula, ih _ ht_lt _ rfl, ih _ hd_lt _ rfl,
        ← hfold_append, List.take_append_drop]

private theorem leafSize_balancedXor_le {n : ℕ} :
    ∀ (k d : ℕ) (l : List (Formula signature n)),
      l.length ≤ 2 ^ k →
      (∀ F ∈ l, F.leafSize ≤ d) →
      (balancedXor l).leafSize ≤ 4 ^ k * d
  | 0, d, l, hlen, hsz => by
    match l with
    | [] => simp [balancedXor]
    | [F] =>
      simpa [balancedXor] using hsz F (List.mem_cons_self ..)
    | F :: G :: rest =>
      simp at hlen
  | k + 1, d, l, hlen, hsz => by
    match l with
    | [] => simp [balancedXor]
    | [F] =>
      have h1 : F.leafSize ≤ d := hsz F (List.mem_cons_self ..)
      have h4 : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      simpa [balancedXor] using le_trans h1 (Nat.le_mul_of_pos_left d h4)
    | F :: G :: rest =>
      have heq_unfold : balancedXor (F :: G :: rest) =
          xorFormula (balancedXor ((F :: G :: rest).take ((F :: G :: rest).length / 2)))
            (balancedXor ((F :: G :: rest).drop ((F :: G :: rest).length / 2))) := by
        rw [balancedXor]
      rw [heq_unfold, leafSize_xorFormula]
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      have ht_len : ((F :: G :: rest).take ((F :: G :: rest).length / 2)).length ≤ 2 ^ k := by
        rw [List.length_take]; omega
      have hd_len : ((F :: G :: rest).drop ((F :: G :: rest).length / 2)).length ≤ 2 ^ k := by
        rw [List.length_drop]; omega
      have ht_sz : ∀ H ∈ (F :: G :: rest).take ((F :: G :: rest).length / 2), H.leafSize ≤ d :=
        fun H hH => hsz H (List.mem_of_mem_take hH)
      have hd_sz : ∀ H ∈ (F :: G :: rest).drop ((F :: G :: rest).length / 2), H.leafSize ≤ d :=
        fun H hH => hsz H (List.mem_of_mem_drop hH)
      have h1 := leafSize_balancedXor_le k d _ ht_len ht_sz
      have h2 := leafSize_balancedXor_le k d _ hd_len hd_sz
      have h4pow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ, mul_comm]
      calc 2 * (balancedXor ((F :: G :: rest).take ((F :: G :: rest).length / 2))).leafSize +
            2 * (balancedXor ((F :: G :: rest).drop ((F :: G :: rest).length / 2))).leafSize
          ≤ 2 * (4 ^ k * d) + 2 * (4 ^ k * d) := by omega
        _ = 4 ^ (k + 1) * d := by rw [h4pow]; ring

private theorem decide_odd_add_three_of_even (a b c : ℤ) (hc : Even c) :
    decide (Odd (a + (b + c))) = xor (decide (Odd a)) (decide (Odd b)) := by
  rcases hc with ⟨r, hr⟩
  by_cases ha : Odd a <;> by_cases hb : Odd b
  · have hnot : ¬ Odd (a + (b + c)) := by
      rcases ha with ⟨x, hx⟩; rcases hb with ⟨y, hy⟩; rintro ⟨z, hz⟩; omega
    simp only [ha, hb, hnot, decide_true, decide_false, Bool.xor_true, Bool.not_true]
  · have hodd : Odd (a + (b + c)) := by
      rcases ha with ⟨x, hx⟩
      rcases Int.even_or_odd b with ⟨y, hy⟩ | ho
      · exact ⟨x + y + r, by omega⟩
      · exact (hb ho).elim
    simp only [ha, hb, hodd, decide_true, decide_false, Bool.xor_false]
  · have hodd : Odd (a + (b + c)) := by
      rcases hb with ⟨y, hy⟩
      rcases Int.even_or_odd a with ⟨x, hx⟩ | ho
      · exact ⟨x + y + r, by omega⟩
      · exact (ha ho).elim
    simp only [ha, hb, hodd, decide_true, decide_false, Bool.false_xor]
  · have hnot : ¬ Odd (a + (b + c)) := by
      rcases Int.even_or_odd a with ⟨x, hx⟩ | ho
      · rcases Int.even_or_odd b with ⟨y, hy⟩ | ho2
        · rintro ⟨z, hz⟩; omega
        · exact (hb ho2).elim
      · exact (ha ho).elim
    simp only [ha, hb, hnot, decide_false, Bool.false_xor]

private theorem decide_odd_sum_eq_foldr {α : Type*} (l : List α) (h : α → ℤ) :
    decide (Odd (l.map h).sum) = l.foldr (fun a acc => xor (decide (Odd (h a))) acc) false := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, ← ih]
    simpa [add_zero] using decide_odd_add_three_of_even (h a) (l.map h).sum 0 ⟨0, rfl⟩

private theorem decide_odd_finset_sum {α : Type*} (s : Finset α) (h : α → ℤ) :
    decide (Odd (∑ a ∈ s, h a)) =
      s.toList.foldr (fun a acc => xor (decide (Odd (h a))) acc) false := by
  rw [← decide_odd_sum_eq_foldr]
  congr 2
  have h1 : (s.toList.map h).sum = (s.val.map h).sum := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  exact h1.symm

/-- **Degree-to-formula-size upper bound**: every Boolean function `f : {0, 1}^n → {0, 1}` of real
degree `d = totalDegree (signVal ∘ f)` has De Morgan formula leaf size at most `d * 64^d` (in
particular `0` when `d = 0`). -/
theorem formulaSize_le_of_totalDegree {n : ℕ} (f : BooleanFunction n) :
    formulaSize f ≤
      totalDegree (fun x => signVal (f x)) * 64 ^ totalDegree (fun x => signVal (f x)) := by
  set d := totalDegree (fun x => signVal (f x))
  by_cases hd0 : d = 0
  · rw [hd0, zero_mul]
    have hfc0 : ∀ S : Finset (Fin n), S ≠ ∅ → fourierCoeff (fun x => signVal (f x)) S = 0 := by
      intro S hSne
      have hgt : d < S.card := by
        rw [hd0]; exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
      exact (totalDegree_le_iff_fourierCoeff_eq_zero.mp le_rfl) S hgt
    have hconst : ∀ x : BitString n, f x = f (fun _ => false) := by
      intro x
      have hsign : signVal (f x) = signVal (f (fun _ => false)) := by
        rw [← sum_fourierCoeff_mul_chi (fun y => signVal (f y)) x,
          ← sum_fourierCoeff_mul_chi (fun y => signVal (f y)) (fun _ => false)]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S = ∅
        · subst hS; simp
        · simp [hfc0 S hS]
      cases h1 : f x <;> cases h2 : f (fun _ => false)
      · rfl
      · rw [h1, h2, signVal_false, signVal_true] at hsign; norm_num at hsign
      · rw [h1, h2, signVal_true, signVal_false] at hsign; norm_num at hsign
      · rfl
    have hfun : f = fun _ => f (fun _ => false) := funext hconst
    rw [hfun, formulaSize_const]
  · set supp := Finset.univ.filter (fun U : Finset (Fin n) =>
      fourierCoeff (fun x => signVal (f x)) U ≠ 0)
    set M := Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ Odd (mobiusCoeff f S))
    have hM_sub : M ⊆ supp.biUnion Finset.powerset := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨_, hSne, hodd⟩
      have hne : mobiusCoeff f S ≠ 0 := by
        rintro h0; rw [h0] at hodd; rcases hodd with ⟨k, hk⟩; omega
      rcases exists_fourierCoeff_ne_zero_of_mobiusCoeff_ne_zero f hSne hne with ⟨T, hST, hTne⟩
      exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTne⟩,
        Finset.mem_powerset.mpr hST⟩
    have hM_card : M.card ≤ 2 ^ (3 * d) := by
      calc M.card ≤ (supp.biUnion Finset.powerset).card := Finset.card_le_card hM_sub
        _ ≤ ∑ T ∈ supp, T.powerset.card := Finset.card_biUnion_le
        _ = ∑ T ∈ supp, 2 ^ T.card := by simp only [Finset.card_powerset]
        _ ≤ ∑ _T ∈ supp, 2 ^ d := Finset.sum_le_sum fun T hT =>
            Nat.pow_le_pow_right (by omega)
              (card_le_totalDegree_of_fourierCoeff_ne_zero (Finset.mem_filter.mp hT).2)
        _ = supp.card * 2 ^ d := by simp
        _ ≤ 4 ^ d * 2 ^ d := Nat.mul_le_mul_right _ (card_fourierSupport_le f)
        _ = 2 ^ (3 * d) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
            congr 1; omega
    have hM_deg : ∀ S ∈ M, S.card ≤ d := by
      intro S hS
      rcases Finset.mem_biUnion.mp (hM_sub hS) with ⟨T, hT, hST⟩
      exact le_trans (Finset.card_le_card (Finset.mem_powerset.mp hST))
        (card_le_totalDegree_of_fourierCoeff_ne_zero (Finset.mem_filter.mp hT).2)
    let L : List (Formula signature n) := M.toList.map andFinset
    let F0 : Formula signature n := balancedXor L
    let F : Formula signature n := if Odd (mobiusCoeff f ∅) then F0.not else F0
    have hF_size : F.leafSize ≤ d * 64 ^ d := by
      have hL_len : L.length ≤ 2 ^ (3 * d) := by
        simpa [L, Finset.length_toList] using hM_card
      have hL_sz : ∀ G ∈ L, G.leafSize ≤ d := by
        intro G hG
        rcases List.mem_map.mp hG with ⟨S, hS, rfl⟩
        rw [leafSize_andFinset]
        exact hM_deg S (Finset.mem_toList.mp hS)
      have hF0 := leafSize_balancedXor_le (3 * d) d L hL_len hL_sz
      have hpow : 4 ^ (3 * d) = 64 ^ d := by rw [pow_mul]; norm_num
      have hF_eq : F.leafSize = F0.leafSize := by
        dsimp only [F]
        split_ifs <;> simp
      rw [hF_eq, mul_comm d (64 ^ d), ← hpow]
      exact hF0
    have hF_comp : F.Computes interpretation f := by
      intro x
      have hint := sum_mobiusCoeff_mul_ind_int f x
      have hfx_odd : f x = decide (Odd (if f x then (1 : ℤ) else 0)) := by
        cases f x <;> simp
      rw [hfx_odd, ← hint]
      have hsplit : ∑ S : Finset (Fin n),
          mobiusCoeff f S * (if ∀ i ∈ S, x i = true then (1 : ℤ) else 0) =
          mobiusCoeff f ∅ +
            ∑ S ∈ Finset.univ.erase ∅,
              mobiusCoeff f S * (if ∀ i ∈ S, x i = true then (1 : ℤ) else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
        simp
      rw [hsplit]
      have hM_sub_er : M ⊆ Finset.univ.erase ∅ := by
        intro S hS
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hS).2.1, Finset.mem_univ S⟩
      have hrest_even : Even (∑ S ∈ (Finset.univ.erase ∅) \ M,
          mobiusCoeff f S * (if ∀ i ∈ S, x i = true then (1 : ℤ) else 0)) := by
        refine Finset.even_sum _ fun S hS => ?_
        rcases Finset.mem_sdiff.mp hS with ⟨hSer, hSnotM⟩
        have hSne : S ≠ ∅ := (Finset.mem_erase.mp hSer).1
        have hnotOdd : ¬ Odd (mobiusCoeff f S) := fun ho =>
          hSnotM (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSne, ho⟩)
        rcases Int.even_or_odd (mobiusCoeff f S) with heven | hodd
        · exact heven.mul_right _
        · exact (hnotOdd hodd).elim
      have hsum_eq : ∑ S ∈ Finset.univ.erase ∅,
          mobiusCoeff f S * (if ∀ i ∈ S, x i = true then (1 : ℤ) else 0) =
          (∑ S ∈ M, mobiusCoeff f S * (if ∀ i ∈ S, x i = true then (1 : ℤ) else 0)) +
          (∑ S ∈ (Finset.univ.erase ∅) \ M,
            mobiusCoeff f S * (if ∀ i ∈ S, x i = true then (1 : ℤ) else 0)) :=
        (Finset.sum_sdiff hM_sub_er).symm.trans (add_comm _ _)
      rw [hsum_eq, decide_odd_add_three_of_even _ _ _ hrest_even, decide_odd_finset_sum]
      have hF0_eval : F0.eval interpretation x =
          M.toList.foldr (fun S acc =>
            xor (decide (Odd (mobiusCoeff f S *
              (if ∀ i ∈ S, x i = true then (1 : ℤ) else 0)))) acc) false := by
        dsimp only [F0, L]
        rw [eval_balancedXor, List.foldr_map]
        have hcong : ∀ l : List (Finset (Fin n)), (∀ S ∈ l, Odd (mobiusCoeff f S)) →
            l.foldr (fun S acc => xor ((andFinset S).eval interpretation x) acc) false =
            l.foldr (fun S acc => xor (decide (Odd (mobiusCoeff f S *
              (if ∀ i ∈ S, x i = true then (1 : ℤ) else 0)))) acc) false := by
          intro l hl
          induction l with
          | nil => rfl
          | cons S tl ihtl =>
            rw [List.foldr_cons, List.foldr_cons, eval_andFinset,
              ihtl fun T hT => hl T (List.mem_cons_of_mem _ hT)]
            congr 1
            have hSodd : Odd (mobiusCoeff f S) := hl S (List.mem_cons_self ..)
            by_cases hall : ∀ i ∈ S, x i = true
            · have hone : Odd (mobiusCoeff f S * if ∀ i ∈ S, x i = true then (1 : ℤ) else 0) := by
                rw [ite_eq_left_iff.mpr fun h => (h hall).elim, mul_one]; exact hSodd
              rw [decide_eq_true_iff.mpr hall, decide_eq_true_iff.mpr hone]
            · have hzero :
                  ¬ Odd (mobiusCoeff f S * if ∀ i ∈ S, x i = true then (1 : ℤ) else 0) := by
                rw [ite_eq_right_iff.mpr fun h => (hall h).elim, mul_zero]
                rintro ⟨r, hr⟩; omega
              rw [decide_eq_false_iff_not.mpr hall, decide_eq_false_iff_not.mpr hzero]
        exact hcong M.toList fun S hS => (Finset.mem_filter.mp (Finset.mem_toList.mp hS)).2.2
      dsimp only [F]
      by_cases h0 : Odd (mobiusCoeff f ∅)
      · simp [h0, Formula.eval_not, hF0_eval]
      · simp [h0, hF0_eval]
    exact le_trans (formulaSize_le hF_comp) hF_size

end DegreeFormulaBound

end CslibFrontier.Circuits.Boolean
