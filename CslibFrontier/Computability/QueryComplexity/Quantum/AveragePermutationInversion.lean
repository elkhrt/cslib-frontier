/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.PermutationInversion
public import Mathlib.Data.Fintype.Perm

import CslibFrontier.Computability.Circuit.Quantum.Oracle.ValueQuery
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average-case quantum query lower bound for inverting a random permutation

This module proves an average-case quantum query lower bound for distinguishing which half of a
balanced partition contains the preimage `π.symm target` of a fixed element `target : ι` under a
uniformly random permutation `π : Equiv.Perm ι` accessed through black-box value queries.

Given a balanced partition `I₀, I₁ : Finset ι` (`Disjoint I₀ I₁`, `I₀ ∪ I₁ = Finset.univ`,
`#I₀ = #I₁`, `I₀.Nonempty`) and a `T`-query value-query algorithm `runValue step U ψ₀ ⇑π T`
producing unit states with acceptance event `S`, let `avgCorr` be the uniform average over
`π : Equiv.Perm ι` of the probability of correctly predicting whether `π.symm target ∈ I₀`.
Combining the unweighted adversary relation `permInvPermRel I₀ I₁ target` with the weighted
progress bound `valueWeightedProgress_zero_sub_le`, the measurement-overlap inequality
`norm_inner_sq_add_sq_measureProb_sub_le_one`, and Cauchy-Schwarz yields:

`(2 * avgCorr - 1) ^ 2 ≤ 4 * T / √(#I₀)`.

An isometry-lifted variant (`avgCorrect_permInv_bound_of_isometry`) is provided for algorithms
whose final state space `EuclideanSpace ℂ Ω` embeds isometrically into the value-query Hilbert
space `ValueState ι V W`.

## Main results

* `Cslib.Quantum.avgCorrect_permInv_bound_of_isometry`: average-case quantum query lower bound
  for any family of final states embedded via a linear isometry into a `T`-query value-query
  algorithm.
* `Cslib.Quantum.avgCorrect_permInv_bound`: direct average-case quantum query lower bound for
  `runValue step U ψ₀ ⇑π T`.
-/

public section

namespace Cslib.Quantum

open Finset

private theorem sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (#s : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  have hnonneg : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((#s : ℝ) * ∑ x ∈ s, f x ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x, ∑ y ∈ s, (f x - f y) ^ 2 =
        (#s : ℝ) * f x ^ 2 - 2 * f x * ∑ y ∈ s, f y + ∑ y ∈ s, f y ^ 2 := fun x => by
      have : ∀ y, (f x - f y) ^ 2 = f x ^ 2 - 2 * f x * f y + f y ^ 2 := fun y => by ring
      simp only [this, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    simp only [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul]
    ring
  linarith

private def permPairEmb (ι : Type*) :
    (Equiv.Perm ι × Equiv.Perm ι) ↪ ((ι → ι) × (ι → ι)) where
  toFun p := (⇑p.1, ⇑p.2)
  inj' p₁ p₂ h := by
    obtain ⟨a₁, b₁⟩ := p₁
    obtain ⟨a₂, b₂⟩ := p₂
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (DFunLike.coe_injective h.1) (DFunLike.coe_injective h.2)

@[simp] private theorem permPairEmb_apply {ι : Type*} (p : Equiv.Perm ι × Equiv.Perm ι) :
    permPairEmb ι p = (⇑p.1, ⇑p.2) := rfl

private theorem symm_mul_swap_right {ι : Type*} [DecidableEq ι]
    (π : Equiv.Perm ι) (j target : ι) :
    (π * Equiv.swap (π.symm target) j).symm target = j := by
  rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.apply_symm_apply]

private theorem card_permInvLeft_eq_card_permInvRight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I₀ I₁ : Finset ι} (hcard : #I₀ = #I₁) (target : ι) :
    #(permInvLeft I₀ target) = #(permInvRight I₁ target) := by
  have hfiber : ∀ i : ι,
      #(univ.filter fun π : Equiv.Perm ι => π.symm target = i) =
        #(univ.filter fun π : Equiv.Perm ι => π.symm target = target) := by
    intro i
    let e (π : Equiv.Perm ι) : Equiv.Perm ι := π * Equiv.swap i target
    have he_inv : ∀ π, e (e π) = π := fun π => by simp [e, mul_assoc]
    refine Finset.card_bij (fun π _ => e π) (fun π hπ => ?_)
      (fun π₁ _ π₂ _ h => by have := congrArg e h; rwa [he_inv, he_inv] at this)
      (fun σ hσ => ⟨e σ, ?_, he_inv σ⟩)
    · simp only [mem_filter, mem_univ, true_and] at hπ ⊢
      rw [Equiv.symm_apply_eq] at hπ ⊢
      simp only [e, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hπ]
    · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [Equiv.symm_apply_eq] at hσ ⊢
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact hσ
  have hpart : ∀ (S : Finset ι),
      #(univ.filter fun π : Equiv.Perm ι => π.symm target ∈ S) =
        #S * #(univ.filter fun π : Equiv.Perm ι => π.symm target = target) := by
    intro S
    have hu : (univ.filter fun π : Equiv.Perm ι => π.symm target ∈ S) =
        S.biUnion fun i => univ.filter fun π : Equiv.Perm ι => π.symm target = i := by
      ext π; simp
    rw [hu, card_biUnion]
    · simp only [hfiber, sum_const, smul_eq_mul]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hij (h1.symm.trans h2)
  rw [permInvLeft, permInvRight, hpart I₀, hpart I₁, hcard]

private theorem card_permInvPermRel_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I₀ I₁ : Finset ι) (target : ι) :
    #(permInvPermRel I₀ I₁ target) = #(permInvLeft I₀ target) * #I₁ := by
  rw [permInvPermRel, card_biUnion]
  · calc ∑ π ∈ permInvLeft I₀ target,
          #(I₁.image fun j => (π, π * Equiv.swap (π.symm target) j))
        = ∑ _π ∈ permInvLeft I₀ target, #I₁ := by
          refine sum_congr rfl fun π _ => card_image_of_injective _ fun j₁ j₂ hj => ?_
          have h2 := congrArg (fun τ : Equiv.Perm ι => τ.symm target) (Prod.mk.inj hj).2
          simpa only [symm_mul_swap_right] using h2
      _ = #(permInvLeft I₀ target) * #I₁ := by simp [smul_eq_mul]
  · intro π₁ _ π₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨j₁, _, rfl⟩ := mem_image.mp h1
    obtain ⟨j₂, _, h2'⟩ := mem_image.mp h2
    exact hne (Prod.mk.inj h2').1.symm

/-- **Average-case quantum query lower bound (isometry-lifted form)**:
if `final : Equiv.Perm ι → EuclideanSpace ℂ Ω` is a family of unit states embedded via a linear
isometry `E` into a `T`-query value-query algorithm (`runValue step U (E ψ₀) ⇑π T = E (final π)`),
then for any balanced partition `I₀, I₁` of `ι` and any event `S ⊆ Ω`, the uniform average
correctness `avgCorr` satisfies `(2 * avgCorr - 1) ^ 2 ≤ 4 * T / √(#I₀)`. -/
theorem avgCorrect_permInv_bound_of_isometry {ι V W Ω : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype Ω]
    (step : ι → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (E : EuclideanSpace ℂ Ω →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : EuclideanSpace ℂ Ω} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (final : Equiv.Perm ι → EuclideanSpace ℂ Ω)
    (hfinal_norm : ∀ π, ‖final π‖ = 1)
    (hrun : ∀ π : Equiv.Perm ι, runValue step U (E ψ₀) ⇑π T = E (final π))
    (S : Finset Ω)
    {I₀ I₁ : Finset ι} (hdisj : Disjoint I₀ I₁) (hunion : I₀ ∪ I₁ = univ)
    (hcard : #I₀ = #I₁) (hne₀ : I₀.Nonempty) (target : ι) :
    let avgCorr : ℝ :=
      (∑ π : Equiv.Perm ι,
        if π.symm target ∈ I₀ then measureProb (final π) S
        else 1 - measureProb (final π) S) / (Fintype.card (Equiv.Perm ι) : ℝ)
    (2 * avgCorr - 1) ^ 2 ≤ 4 * (T : ℝ) / √(#I₀ : ℝ) := by
  intro avgCorr
  have hEψ₀ : ‖E ψ₀‖ = 1 := by rw [E.norm_map, hψ₀]
  have hne₁ : I₁.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hne₀)
  set m : ℕ := #I₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.card_pos.mpr hne₀)
  have hsqrt_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hI₁ : #I₁ = m := hcard.symm
  let Rperm := permInvPermRel I₀ I₁ target
  let R := Rperm.map (permPairEmb ι)
  have hcardL_eq_R : #(permInvLeft I₀ target) = #(permInvRight I₁ target) :=
    card_permInvLeft_eq_card_permInvRight hcard target
  have hpart_perm : Disjoint (permInvLeft I₀ target) (permInvRight I₁ target) ∧
      permInvLeft I₀ target ∪ permInvRight I₁ target = univ := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro π h1 h2
      exact Finset.disjoint_left.mp hdisj (mem_filter.mp h1).2 (mem_filter.mp h2).2
    · ext π
      simp only [mem_union, permInvLeft, permInvRight, mem_filter, mem_univ, true_and, iff_true]
      have : π.symm target ∈ I₀ ∪ I₁ := hunion.symm ▸ mem_univ _
      exact mem_union.mp this
  have hcard_total : Fintype.card (Equiv.Perm ι) = 2 * #(permInvLeft I₀ target) := by
    have h := Finset.card_union_of_disjoint hpart_perm.1
    rw [hpart_perm.2, card_univ, hcardL_eq_R] at h
    omega
  have hcardL_pos : (0 : ℝ) < #(permInvLeft I₀ target) := by
    have : 0 < Fintype.card (Equiv.Perm ι) := Fintype.card_pos
    exact Nat.cast_pos.mpr (by omega)
  have hcardR : #R = #(permInvLeft I₀ target) * m := by
    rw [card_map, card_permInvPermRel_eq, hI₁]
  have hcardR_pos : (0 : ℝ) < #R := by
    rw [hcardR, Nat.cast_mul]; positivity
  let l1 (p : (ι → ι) × (ι → ι)) (i : ι) : ℕ := #{q ∈ R | q.1 i ≠ q.2 i ∧ q.1 = p.1}
  let l2 (p : (ι → ι) × (ι → ι)) (i : ι) : ℕ := #{q ∈ R | q.1 i ≠ q.2 i ∧ q.2 = p.2}
  let a (p : (ι → ι) × (ι → ι)) (i : ι) : ℝ := √(m : ℝ) / (l1 p i : ℝ)
  let b (p : (ι → ι) × (ι → ι)) (i : ι) : ℝ := √(m : ℝ) / (l2 p i : ℝ)
  have hmul_le : ∀ p ∈ R, ∀ i, p.1 i ≠ p.2 i → l1 p i * l2 p i ≤ m := by
    intro p hp i hi
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
    have h1 : l1 (permPairEmb ι q) i =
        #{r ∈ Rperm | r.1 i ≠ r.2 i ∧ r.1 = q.1} := by
      simp only [l1, R, filter_map, card_map]
      exact congrArg card (filter_congr fun _ _ => by simp [DFunLike.coe_fn_eq])
    have h2 : l2 (permPairEmb ι q) i =
        #{r ∈ Rperm | r.1 i ≠ r.2 i ∧ r.2 = q.2} := by
      simp only [l2, R, filter_map, card_map]
      exact congrArg card (filter_congr fun _ _ => by simp [DFunLike.coe_fn_eq])
    rw [h1, h2]
    exact (card_permInvPermRel_diff_mul_le hdisj hq hi).trans (by rw [hI₁, max_self])
  have hl1_pos : ∀ p ∈ R, ∀ i, p.1 i ≠ p.2 i → 0 < l1 p i := fun p hp i hi =>
    Finset.card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hi, rfl⟩⟩
  have hl2_pos : ∀ p ∈ R, ∀ i, p.1 i ≠ p.2 i → 0 < l2 p i := fun p hp i hi =>
    Finset.card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hi, rfl⟩⟩
  have htel := valueWeightedProgress_zero_sub_le step U hEψ₀ R (fun _ => 1) a b
    (fun _ => √(m : ℝ)) (fun _ => √(m : ℝ))
    (fun _ _ => zero_le_one)
    (fun _ _ _ _ => div_nonneg hsqrt_pos.le (Nat.cast_nonneg _))
    (fun _ _ _ _ => div_nonneg hsqrt_pos.le (Nat.cast_nonneg _))
    (fun p hp i hi => by
      have h1 : (0 : ℝ) < l1 p i := Nat.cast_pos.mpr (hl1_pos p hp i hi)
      have h2 : (0 : ℝ) < l2 p i := Nat.cast_pos.mpr (hl2_pos p hp i hi)
      have hle : (l1 p i : ℝ) * (l2 p i : ℝ) ≤ m := by exact_mod_cast hmul_le p hp i hi
      simp only [one_pow, a, b]
      rw [div_mul_div_comm, Real.mul_self_sqrt hm_pos.le, one_le_div (mul_pos h1 h2)]
      exact hle)
    (fun x _ i => by
      set F := {p ∈ R | p.1 i ≠ p.2 i ∧ p.1 = x}
      have hconst : ∀ p ∈ F, a p i = √(m : ℝ) / (#F : ℝ) := by
        intro p hp
        have hpx : p.1 = x := (mem_filter.mp hp).2.2
        simp only [a, l1, hpx, F]
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
      by_cases hF : #F = 0
      · simp [hF, hsqrt_pos.le]
      · exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hF)).le)
    (fun y _ i => by
      set F := {p ∈ R | p.1 i ≠ p.2 i ∧ p.2 = y}
      have hconst : ∀ p ∈ F, b p i = √(m : ℝ) / (#F : ℝ) := by
        intro p hp
        have hpy : p.2 = y := (mem_filter.mp hp).2.2
        simp only [b, l2, hpy, F]
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
      by_cases hF : #F = 0
      · simp [hF, hsqrt_pos.le]
      · exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hF)).le)
    T
  rw [valueWeightedProgress_zero step U hEψ₀ R (fun _ => 1)] at htel
  have hfst_le : #(R.image Prod.fst) ≤ #(permInvLeft I₀ target) := by
    have hsub : R.image Prod.fst ⊆ (permInvLeft I₀ target).image DFunLike.coe := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
      exact mem_image.mpr ⟨q.1, mem_filter.mpr ⟨mem_univ _, (mem_permInvPermRel.mp hq).1⟩, rfl⟩
    exact (card_le_card hsub).trans card_image_le
  have hsnd_le : #(R.image Prod.snd) ≤ #(permInvLeft I₀ target) := by
    have hsub : R.image Prod.snd ⊆ (permInvRight I₁ target).image DFunLike.coe := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
      exact mem_image.mpr ⟨q.2, mem_filter.mpr ⟨mem_univ _, (mem_permInvPermRel.mp hq).2.1⟩, rfl⟩
    exact ((card_le_card hsub).trans card_image_le).trans_eq hcardL_eq_R.symm
  have hsum_drop :
      ∑ p ∈ Rperm, (1 - ‖inner ℂ (final p.1) (final p.2)‖) ≤
        2 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * √(m : ℝ) := by
    have hlhs : ∑ p ∈ Rperm, (1 - ‖inner ℂ (final p.1) (final p.2)‖) =
        (∑ _p ∈ R, (1 : ℝ)) - valueWeightedProgress step U (E ψ₀) R (fun _ => 1) T := by
      rw [valueWeightedProgress, sum_sub_distrib, sum_map, sum_map]
      simp only [permPairEmb_apply, one_mul, hrun, LinearIsometry.inner_map_map]
    rw [hlhs]
    refine htel.trans ?_
    simp only [sum_const, nsmul_eq_mul]
    have h1 : (#(R.image Prod.fst) : ℝ) ≤ #(permInvLeft I₀ target) := Nat.cast_le.mpr hfst_le
    have h2 : (#(R.image Prod.snd) : ℝ) ≤ #(permInvLeft I₀ target) := Nat.cast_le.mpr hsnd_le
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have hsum_le : (#(R.image Prod.fst) : ℝ) * √(m : ℝ) +
        (#(R.image Prod.snd) : ℝ) * √(m : ℝ) ≤
        2 * (#(permInvLeft I₀ target) : ℝ) * √(m : ℝ) := by
      have : (#(R.image Prod.fst) : ℝ) + (#(R.image Prod.snd) : ℝ) ≤
          2 * (#(permInvLeft I₀ target) : ℝ) := by linarith
      calc (#(R.image Prod.fst) : ℝ) * √(m : ℝ) + (#(R.image Prod.snd) : ℝ) * √(m : ℝ)
          = ((#(R.image Prod.fst) : ℝ) + (#(R.image Prod.snd) : ℝ)) * √(m : ℝ) := by ring
        _ ≤ (2 * (#(permInvLeft I₀ target) : ℝ)) * √(m : ℝ) :=
            mul_le_mul_of_nonneg_right this hsqrt_pos.le
        _ = 2 * (#(permInvLeft I₀ target) : ℝ) * √(m : ℝ) := by ring
    calc (T : ℝ) * ((#(R.image Prod.fst) : ℝ) * √(m : ℝ) +
            (#(R.image Prod.snd) : ℝ) * √(m : ℝ))
        ≤ (T : ℝ) * (2 * (#(permInvLeft I₀ target) : ℝ) * √(m : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le hT0
      _ = 2 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * √(m : ℝ) := by ring
  let acc (π : Equiv.Perm ι) : ℝ := measureProb (final π) S
  have hsq_step : ∀ p ∈ Rperm,
      (acc p.1 - acc p.2) ^ 2 ≤ 2 * (1 - ‖inner ℂ (final p.1) (final p.2)‖) := by
    intro p _
    have hov := norm_inner_sq_add_sq_measureProb_sub_le_one
      (hfinal_norm p.1) (hfinal_norm p.2) S
    have hsq0 : 0 ≤ (1 - ‖inner ℂ (final p.1) (final p.2)‖) ^ 2 := sq_nonneg _
    nlinarith
  have hsum_diff :
      ∑ p ∈ Rperm, (acc p.1 - acc p.2) = (#R : ℝ) * (2 * avgCorr - 1) := by
    have h1 : ∑ p ∈ Rperm, acc p.1 = (m : ℝ) * ∑ π ∈ permInvLeft I₀ target, acc π := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := permInvLeft I₀ target)
        (fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_permInvPermRel.mp hp).1⟩), mul_sum]
      refine sum_congr rfl fun π hπ => ?_
      have hcard_f : #{p ∈ Rperm | p.1 = π} = m := by
        obtain ⟨j₀, hj₀⟩ := hne₁
        have hp0 : (π, π * Equiv.swap (π.symm target) j₀) ∈ Rperm := by
          refine mem_permInvPermRel.mpr ⟨(mem_filter.mp hπ).2, ?_, ?_⟩
          · rw [symm_mul_swap_right]; exact hj₀
          · rw [symm_mul_swap_right]
        simpa [hI₁, Rperm] using card_permInvPermRel_fst hp0
      calc ∑ x ∈ Rperm with x.1 = π, acc x.1
          = ∑ x ∈ Rperm with x.1 = π, acc π := sum_congr rfl fun x hx => by
              rw [(mem_filter.mp hx).2]
        _ = (m : ℝ) * acc π := by rw [sum_const, hcard_f, nsmul_eq_mul]
    have h2 : ∑ p ∈ Rperm, acc p.2 = (m : ℝ) * ∑ σ ∈ permInvRight I₁ target, acc σ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := permInvRight I₁ target)
        (fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_permInvPermRel.mp hp).2.1⟩), mul_sum]
      refine sum_congr rfl fun σ hσ => ?_
      have hcard_f : #{p ∈ Rperm | p.2 = σ} = m := by
        obtain ⟨i₀, hi₀⟩ := hne₀
        have hp0 : (σ * Equiv.swap (σ.symm target) i₀, σ) ∈ Rperm := by
          refine mem_permInvPermRel.mpr ⟨?_, (mem_filter.mp hσ).2, ?_⟩
          · rw [symm_mul_swap_right]; exact hi₀
          · rw [symm_mul_swap_right, Equiv.swap_comm, mul_assoc, Equiv.swap_mul_self, mul_one]
        simpa [Rperm] using card_permInvPermRel_snd hp0
      calc ∑ x ∈ Rperm with x.2 = σ, acc x.2
          = ∑ x ∈ Rperm with x.2 = σ, acc σ := sum_congr rfl fun x hx => by
              rw [(mem_filter.mp hx).2]
        _ = (m : ℝ) * acc σ := by rw [sum_const, hcard_f, nsmul_eq_mul]
    have havg : ∑ π : Equiv.Perm ι,
        (if π.symm target ∈ I₀ then acc π else 1 - acc π) =
        (∑ π ∈ permInvLeft I₀ target, acc π) +
          ((#(permInvRight I₁ target) : ℝ) - ∑ σ ∈ permInvRight I₁ target, acc σ) := by
      rw [← hpart_perm.2, sum_union hpart_perm.1]
      congr 1
      · refine sum_congr rfl fun π hπ => ?_
        have hπ0 : π.symm target ∈ I₀ := (mem_filter.mp hπ).2
        simp only [hπ0, ↓reduceIte]
      · calc ∑ σ ∈ permInvRight I₁ target, (if σ.symm target ∈ I₀ then acc σ else 1 - acc σ)
            = ∑ σ ∈ permInvRight I₁ target, (1 - acc σ) := by
              refine sum_congr rfl fun σ hσ => ?_
              have hnot : σ.symm target ∉ I₀ :=
                fun h => Finset.disjoint_left.mp hdisj h (mem_filter.mp hσ).2
              simp only [hnot, ↓reduceIte]
          _ = (#(permInvRight I₁ target) : ℝ) - ∑ σ ∈ permInvRight I₁ target, acc σ := by
              rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    have havg_eq : 2 * avgCorr - 1 =
        ((∑ π ∈ permInvLeft I₀ target, acc π) - ∑ σ ∈ permInvRight I₁ target, acc σ) /
          (#(permInvLeft I₀ target) : ℝ) := by
      simp only [avgCorr, acc, havg, hcard_total, ← hcardL_eq_R, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      ring
    rw [sum_sub_distrib, h1, h2, havg_eq, hcardR, Nat.cast_mul]
    field_simp
  have hcs := sq_sum_le_card_mul_sum_sq Rperm (fun p => acc p.1 - acc p.2)
  have hcardR_eq : (#Rperm : ℝ) = (#R : ℝ) := by simp [R]
  rw [hsum_diff, hcardR_eq] at hcs
  have hsum_sq : ∑ p ∈ Rperm, (acc p.1 - acc p.2) ^ 2 ≤
      4 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * √(m : ℝ) := by
    calc ∑ p ∈ Rperm, (acc p.1 - acc p.2) ^ 2
        ≤ ∑ p ∈ Rperm, 2 * (1 - ‖inner ℂ (final p.1) (final p.2)‖) := sum_le_sum hsq_step
      _ = 2 * ∑ p ∈ Rperm, (1 - ‖inner ℂ (final p.1) (final p.2)‖) := by rw [mul_sum]
      _ ≤ 2 * (2 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * √(m : ℝ)) := by linarith
      _ = 4 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * √(m : ℝ) := by ring
  have hfinal : (#R : ℝ) ^ 2 * (2 * avgCorr - 1) ^ 2 ≤
      (#R : ℝ) * (4 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * √(m : ℝ)) := by
    calc (#R : ℝ) ^ 2 * (2 * avgCorr - 1) ^ 2
        = ((#R : ℝ) * (2 * avgCorr - 1)) ^ 2 := by ring
      _ ≤ (#R : ℝ) * ∑ p ∈ Rperm, (acc p.1 - acc p.2) ^ 2 := hcs
      _ ≤ (#R : ℝ) * (4 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * √(m : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_sq hcardR_pos.le
  have hdiv : (2 * avgCorr - 1) ^ 2 ≤
      (4 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * √(m : ℝ)) / (#R : ℝ) := by
    rw [le_div_iff₀ hcardR_pos]
    have : (#R : ℝ) * ((2 * avgCorr - 1) ^ 2 * (#R : ℝ)) ≤
        (#R : ℝ) * (4 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * √(m : ℝ)) := by
      linarith [show (#R : ℝ) * ((2 * avgCorr - 1) ^ 2 * (#R : ℝ)) =
        (#R : ℝ) ^ 2 * (2 * avgCorr - 1) ^ 2 by ring]
    exact le_of_mul_le_mul_left this hcardR_pos
  refine hdiv.trans_eq ?_
  rw [hcardR, Nat.cast_mul, div_eq_div_iff (mul_ne_zero hcardL_pos.ne' hm_pos.ne') hsqrt_pos.ne']
  calc 4 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * √(m : ℝ) * √(m : ℝ)
      = 4 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * (√(m : ℝ) * √(m : ℝ)) := by ring
    _ = 4 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * (m : ℝ) := by
        rw [Real.mul_self_sqrt hm_pos.le]
    _ = 4 * (T : ℝ) * ((#(permInvLeft I₀ target) : ℝ) * (m : ℝ)) := by ring

/-- **Average-case quantum query lower bound for balanced permutation-inversion partition**. -/
theorem avgCorrect_permInv_bound {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (step : ι → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S : Finset (ι × V × W))
    {I₀ I₁ : Finset ι} (hdisj : Disjoint I₀ I₁) (hunion : I₀ ∪ I₁ = univ)
    (hcard : #I₀ = #I₁) (hne₀ : I₀.Nonempty) (target : ι) :
    let avgCorr : ℝ :=
      (∑ π : Equiv.Perm ι,
        if π.symm target ∈ I₀ then measureProb (runValue step U ψ₀ ⇑π T) S
        else 1 - measureProb (runValue step U ψ₀ ⇑π T) S) / (Fintype.card (Equiv.Perm ι) : ℝ)
    (2 * avgCorr - 1) ^ 2 ≤ 4 * (T : ℝ) / √(#I₀ : ℝ) :=
  avgCorrect_permInv_bound_of_isometry step U LinearIsometry.id hψ₀ T
    (fun π => runValue step U ψ₀ ⇑π T) (fun π => by rw [norm_runValue, hψ₀])
    (fun _ => rfl) S hdisj hunion hcard hne₀ target

end Cslib.Quantum
