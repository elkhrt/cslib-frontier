module

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum

/-!
# Multilinear Möbius inversion and degree characterization on the Boolean cube

Every integer-valued function `g : (ι → Bool) → ℤ` on a finite Boolean cube admits a unique
multilinear polynomial expansion `g(x) = ∑ S, c_S ∏_{i ∈ S} x_i` over `ℤ`, whose coefficients are
given explicitly by subset Möbius inversion (`mobiusCoeff`). This module establishes the exact
inversion identity, uniqueness of multilinear coefficients over any commutative ring, and a
complete characterization of `Cslib.BitString.lowDegree` and `Cslib.BitString.totalDegree` in terms
of vanishing of Möbius coefficients.

## Main definitions

* `Cslib.BitString.indicatorBits`: indicator bit-string of a `Finset ι`.
* `Cslib.BitString.mobiusCoeff`: exact Möbius-inversion multilinear coefficient of
  `g : (ι → Bool) → ℤ` on a finite subset `S : Finset ι`.

## Main results

* `Cslib.BitString.sum_mobiusCoeff_mul_monomial`: exact multilinear expansion over `ℤ`.
* `Cslib.BitString.multilinear_coeff_unique`: uniqueness of multilinear coefficients over any
  commutative ring `R`.
* `Cslib.BitString.mem_lowDegree_iff_mobiusCoeff_eq_zero`: membership in `lowDegree ℝ ι D` is
  equivalent to vanishing of `mobiusCoeff` on all sets of cardinality `> D`.
* `Cslib.BitString.totalDegree_le_iff_mobiusCoeff_eq_zero`,
  `Cslib.BitString.exists_card_eq_totalDegree_mobiusCoeff_ne_zero`: characterization of
  `totalDegree` for integer-valued functions on the Boolean cube.
-/

public section

namespace Cslib.BitString

open Finset Cslib

/-- The indicator bit-string of a finite subset `T : Finset ι`. -/
@[expose] def indicatorBits {ι : Type*} [DecidableEq ι] (T : Finset ι) : ι → Bool :=
  fun i => decide (i ∈ T)

theorem monomial_indicatorBits {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (S T : Finset ι) :
    monomial R S (indicatorBits T) = if S ⊆ T then 1 else 0 := by
  rw [monomial_apply]
  simp only [indicatorBits, decide_eq_true_eq]
  rfl

/-- The Möbius-inversion multilinear coefficient of `g : (ι → Bool) → ℤ` on subset `S`. -/
@[expose] def mobiusCoeff {ι : Type*} [DecidableEq ι] (g : (ι → Bool) → ℤ) (S : Finset ι) : ℤ :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * g (indicatorBits T)

private theorem sum_neg_one_pow_subset {ι : Type*} [DecidableEq ι] {T X : Finset ι}
    (hTX : T ⊆ X) :
    ∑ S ∈ X.powerset.filter (fun S => T ⊆ S), (-1 : ℤ) ^ (S.card - T.card) =
      if T = X then 1 else 0 := by
  have hbij : ∑ S ∈ X.powerset.filter (fun S => T ⊆ S), (-1 : ℤ) ^ (S.card - T.card) =
      ∑ D ∈ (X \ T).powerset, (-1 : ℤ) ^ D.card := by
    refine Finset.sum_nbij' (fun S => S \ T) (fun D => D ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hS.1 Subset.rfl
    · intro D hD
      rw [Finset.mem_powerset] at hD
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset (hD.trans Finset.sdiff_subset) hTX, Finset.subset_union_right⟩
    · intro S hS
      rw [Finset.mem_filter] at hS
      exact Finset.sdiff_union_of_subset hS.2
    · intro D hD
      rw [Finset.mem_powerset] at hD
      exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hD
        disjoint_sdiff_self_left)
    · intro S hS
      rw [Finset.mem_filter] at hS
      rw [Finset.card_sdiff_of_subset hS.2]
  rw [hbij]
  have hpow : ∑ D ∈ (X \ T).powerset, (-1 : ℤ) ^ D.card = ((-1 : ℤ) + 1) ^ (X \ T).card := by
    rw [Finset.sum_powerset, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcongr : ∑ D ∈ (X \ T).powersetCard k, (-1 : ℤ) ^ D.card =
        ∑ _D ∈ (X \ T).powersetCard k, (-1 : ℤ) ^ k :=
      Finset.sum_congr rfl fun D hD => by rw [(Finset.mem_powersetCard.mp hD).2]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, one_pow, mul_one,
      mul_comm]
  rw [hpow]
  have hzero : ((-1 : ℤ) + 1) = 0 := by norm_num
  rw [hzero]
  by_cases h : T = X
  · subst h
    simp
  · have hne : (X \ T).card ≠ 0 := by
      rw [Finset.card_ne_zero, Finset.sdiff_nonempty]
      intro hXT
      exact h (Finset.Subset.antisymm hTX hXT)
    simp [zero_pow hne, h]

/-- Every integer-valued function on a finite Boolean cube equals its multilinear Möbius
expansion. -/
theorem sum_mobiusCoeff_mul_monomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℤ) (x : ι → Bool) :
    ∑ S : Finset ι, mobiusCoeff g S * monomial ℤ S x = g x := by
  set X : Finset ι := Finset.univ.filter fun i => x i = true
  have hx : x = indicatorBits X := by
    funext i
    simp only [indicatorBits, X, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i <;> rfl
  rw [hx]
  simp_rw [monomial_indicatorBits, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun S : Finset ι => S ⊆ X) = X.powerset := by
    ext S; simp
  rw [hfilt]
  simp_rw [mobiusCoeff]
  calc
    ∑ S ∈ X.powerset, ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * g (indicatorBits T)
      = ∑ S ∈ X.powerset, ∑ T ∈ X.powerset,
          if T ⊆ S then (-1 : ℤ) ^ (S.card - T.card) * g (indicatorBits T) else 0 := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext T
        simp only [Finset.mem_powerset, Finset.mem_filter]
        exact ⟨fun hTS => ⟨hTS.trans (Finset.mem_powerset.mp hS), hTS⟩, fun h => h.2⟩
    _ = ∑ T ∈ X.powerset, ∑ S ∈ X.powerset,
          if T ⊆ S then (-1 : ℤ) ^ (S.card - T.card) * g (indicatorBits T) else 0 :=
        Finset.sum_comm
    _ = ∑ T ∈ X.powerset,
          (∑ S ∈ X.powerset.filter (fun S => T ⊆ S), (-1 : ℤ) ^ (S.card - T.card)) *
          g (indicatorBits T) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_mul, ← Finset.sum_filter]
    _ = ∑ T ∈ X.powerset, (if T = X then 1 else 0) * g (indicatorBits T) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [sum_neg_one_pow_subset (Finset.mem_powerset.mp hT)]
    _ = g (indicatorBits X) := by
        simp

/-- Real-valued multilinear Möbius expansion for integer-valued cube functions. -/
theorem sum_mobiusCoeff_mul_monomial_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℤ) (x : ι → Bool) :
    ∑ S : Finset ι, (mobiusCoeff g S : ℝ) * monomial ℝ S x = (g x : ℝ) := by
  have h := congrArg (Int.cast (R := ℝ)) (sum_mobiusCoeff_mul_monomial g x)
  push_cast at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  simp only [monomial_apply]
  split_ifs <;> simp

/-- Uniqueness of multilinear coefficients over any commutative ring `R`. -/
theorem multilinear_coeff_unique {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    {c₁ c₂ : Finset ι → R}
    (h : ∀ x : ι → Bool, ∑ S : Finset ι, c₁ S * monomial R S x =
      ∑ S : Finset ι, c₂ S * monomial R S x) : c₁ = c₂ := by
  classical
  have hdiff : ∀ S : Finset ι, c₁ S - c₂ S = 0 := by
    intro S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | _ m ih =>
      have h0 := h (indicatorBits S)
      have hsub : ∑ T : Finset ι, (c₁ T - c₂ T) * monomial R T (indicatorBits S) = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
        exact h0
      simp_rw [monomial_indicatorBits, mul_ite, mul_one, mul_zero] at hsub
      rw [← Finset.sum_filter] at hsub
      have hfilt : (Finset.univ.filter fun T : Finset ι => T ⊆ S) = S.powerset := by
        ext T; simp
      rw [hfilt, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self S)] at hsub
      have hrest : ∑ T ∈ S.powerset.erase S, (c₁ T - c₂ T) = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        rw [Finset.mem_erase, Finset.mem_powerset] at hT
        have hlt : T.card < m := hcard ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hT.2, hT.1⟩)
        exact ih T.card hlt T rfl
      rw [hrest, add_zero] at hsub
      exact hsub
  funext S
  exact sub_eq_zero.mp (hdiff S)

/-- If `g x = ∑ S, c S * monomial ℤ S x` for all `x`, then `c = mobiusCoeff g`. -/
theorem eq_mobiusCoeff_of_sum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℤ) (c : Finset ι → ℤ)
    (hc : ∀ x : ι → Bool, ∑ S : Finset ι, c S * monomial ℤ S x = g x) :
    c = mobiusCoeff g :=
  multilinear_coeff_unique fun x => (hc x).trans (sum_mobiusCoeff_mul_monomial g x).symm

/-- Linearity of `mobiusCoeff` under pointwise addition. -/
theorem mobiusCoeff_add {ι : Type*} [DecidableEq ι] (g₁ g₂ : (ι → Bool) → ℤ) (S : Finset ι) :
    mobiusCoeff (fun x => g₁ x + g₂ x) S = mobiusCoeff g₁ S + mobiusCoeff g₂ S := by
  simp only [mobiusCoeff, mul_add, Finset.sum_add_distrib]

/-- Constant term `mobiusCoeff g ∅ = g (fun _ => false)`. -/
@[simp] theorem mobiusCoeff_empty {ι : Type*} [DecidableEq ι] (g : (ι → Bool) → ℤ) :
    mobiusCoeff g ∅ = g (fun _ => false) := by
  simp only [mobiusCoeff, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
    Nat.sub_self, pow_zero, one_mul]
  exact congrArg g (funext fun _ => by simp [indicatorBits])

/-- Membership in `lowDegree ℝ ι D` for an integer-valued cube function is equivalent to
vanishing of `mobiusCoeff` on all sets of size `> D`. -/
theorem mem_lowDegree_iff_mobiusCoeff_eq_zero {ι : Type*} [Finite ι] [DecidableEq ι]
    (g : (ι → Bool) → ℤ) (D : ℕ) :
    (fun x => (g x : ℝ)) ∈ lowDegree ℝ ι D ↔
      ∀ S : Finset ι, D < S.card → mobiusCoeff g S = 0 := by
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hg S hS
    rw [lowDegree, Finsupp.mem_span_image_iff_linearCombination] at hg
    obtain ⟨l, hl, hlin⟩ := hg
    let c : Finset ι → ℝ := fun T => l T
    have hc_zero : ∀ T : Finset ι, D < T.card → c T = 0 := by
      intro T hT
      by_contra hne
      have hmem : T ∈ l.support := Finsupp.mem_support_iff.mpr hne
      have hle : T.card ≤ D := hl hmem
      omega
    have hsum : ∀ x : ι → Bool, ∑ T : Finset ι, c T * monomial ℝ T x = (g x : ℝ) := by
      intro x
      have hx := congrFun hlin x
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype] at hx
      · simpa [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx
      · intro _; simp
    have huniq := multilinear_coeff_unique (R := ℝ) (c₁ := c)
      (c₂ := fun T => (mobiusCoeff g T : ℝ)) fun x =>
      (hsum x).trans (sum_mobiusCoeff_mul_monomial_real g x).symm
    have hEq : (mobiusCoeff g S : ℝ) = 0 := by
      rw [← congrFun huniq S]
      exact hc_zero S hS
    exact_mod_cast hEq
  · intro hzero
    have hfun : (fun x : ι → Bool => (g x : ℝ)) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ D),
          (mobiusCoeff g S : ℝ) • monomial ℝ S := by
      funext x
      rw [← sum_mobiusCoeff_mul_monomial_real g x]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS
      simp [hzero S hS]
    rw [hfun]
    refine Submodule.sum_mem _ fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Submodule.smul_mem _ _ (monomial_mem_lowDegree hS)

/-- For an integer-valued function on a finite Boolean cube, `totalDegree ≤ D` iff every
Möbius coefficient on subsets of cardinality `> D` vanishes. -/
theorem totalDegree_le_iff_mobiusCoeff_eq_zero {ι : Type*} [Finite ι] [DecidableEq ι]
    (g : (ι → Bool) → ℤ) (D : ℕ) :
    totalDegree (fun x : ι → Bool => (g x : ℝ)) ≤ D ↔
      ∀ S : Finset ι, D < S.card → mobiusCoeff g S = 0 := by
  rw [totalDegree_le_iff_mem_lowDegree]
  exact mem_lowDegree_iff_mobiusCoeff_eq_zero g D

/-- Every integer-valued function of positive multilinear degree `d` on a finite Boolean cube has
a subset `S` of cardinality `d` with nonzero Möbius coefficient. -/
theorem exists_card_eq_totalDegree_mobiusCoeff_ne_zero {ι : Type*} [Finite ι] [DecidableEq ι]
    (g : (ι → Bool) → ℤ) (hd : 0 < totalDegree (fun x : ι → Bool => (g x : ℝ))) :
    ∃ S : Finset ι, S.card = totalDegree (fun x : ι → Bool => (g x : ℝ)) ∧
      mobiusCoeff g S ≠ 0 := by
  set d := totalDegree (fun x : ι → Bool => (g x : ℝ))
  have hnot : ¬ d ≤ d - 1 := by omega
  rw [totalDegree_le_iff_mobiusCoeff_eq_zero] at hnot
  push Not at hnot
  obtain ⟨S, hSlt, hSne⟩ := hnot
  have hSle : S.card ≤ d := by
    by_contra hgt
    push Not at hgt
    exact hSne ((totalDegree_le_iff_mobiusCoeff_eq_zero g d).mp le_rfl S hgt)
  exact ⟨S, by omega, hSne⟩

end Cslib.BitString

end
