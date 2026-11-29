/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy-to-Min-Entropy Decomposition

If a finite probability mass function `μ` has Shannon entropy `H(μ) ≥ log₂ |α| - A` with `A ≥ 0`,
then for every `δ ∈ (0, 1)`, outcomes with probability exceeding `2^((A + 1) / δ) / |α|` carry
total mass at most `δ` (`heavy_mass_le_of_entropy_ge`). Conditioning `μ` on the complement yields a
distribution `μ₂` satisfying `(1 - δ) * μ₂(a) ≤ μ(a)` pointwise, `dist μ μ₂ ≤ δ`, and
`H_∞(μ₂) ≥ log₂ |α| - (A + 1) / δ + log₂ (1 - δ)` (`exists_pmf_pointwise_le_minEntropy_ge`).
-/

public section

namespace CslibFrontier.Probability

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

private theorem mem_support_iff_toReal_ne_zero {β : Type*} (p : PMF β) (x : β) :
    x ∈ p.support ↔ (p x).toReal ≠ 0 := by
  rw [PMF.mem_support_iff, not_iff_not, ENNReal.toReal_eq_zero_iff]
  simp [PMF.apply_ne_top]

/-- If `H(μ) ≥ log₂ |α| - A` (`A ≥ 0`), then for every `δ ∈ (0, 1)` outcomes with probability
exceeding `2^((A + 1) / δ) / |α|` have total mass at most `δ`. -/
theorem heavy_mass_le_of_entropy_ge {α : Type*} [Fintype α] (μ : PMF α)
    {A δ : ℝ} (hA : 0 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hH : Real.logb 2 (Fintype.card α) - A ≤ entropy μ) :
    let θ := (2 : ℝ) ^ ((A + 1) / δ) / Fintype.card α
    (μ.toOuterMeasure {i : α | θ < (μ i).toReal}).toReal ≤ δ := by
  classical
  let n : ℕ := Fintype.card α
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨μ.support_nonempty.choose⟩
  have hn_real : (0 : ℝ) < n := by exact_mod_cast hn_pos
  let θ : ℝ := (2 : ℝ) ^ ((A + 1) / δ) / n
  let B : Set α := {i : α | θ < (μ i).toReal}
  by_contra hgt
  dsimp only at hgt
  push Not at hgt
  have hBpos : 0 < (μ.toOuterMeasure B).toReal := hδ0.trans hgt
  have hB_sup : ∃ i ∈ B, i ∈ μ.support := (toOuterMeasure_toReal_pos_iff μ B).mp hBpos
  have hB_le1 : (μ.toOuterMeasure B).toReal ≤ 1 := toOuterMeasure_toReal_le_one μ B
  let pB := (μ.toOuterMeasure B).toReal
  let ind : α → Bool := fun i => decide (i ∈ B)
  let joint : PMF (Bool × α) := μ.map fun i => (ind i, i)
  have hH_le_chain : entropy μ ≤ 1 + conditionalEntropy joint := by
    have heq : entropy joint = entropy μ :=
      entropy_map_of_injective μ (fun _ _ h => (Prod.mk.inj h).2)
    have hmarg : entropy (joint.map Prod.fst) ≤ 1 := by
      simpa using entropy_le_log_card (joint.map Prod.fst)
    rw [conditionalEntropy, heq]; linarith
  have hmarg_true : ((joint.map Prod.fst) true).toReal = pB := by
    simp only [pB, toOuterMeasure_toReal_eq_sum_ite]
    simp only [joint, PMF.map_comp, Function.comp_def, PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B <;> simp [ind, hi, eq_comm]
  have hmarg_false : ((joint.map Prod.fst) false).toReal = 1 - pB := by
    have h1 := sum_toReal (joint.map Prod.fst)
    rw [Fintype.sum_bool, hmarg_true] at h1; linarith
  have hts : true ∈ (joint.map Prod.fst).support := by
    rw [mem_support_iff_toReal_ne_zero, hmarg_true]
    exact hBpos.ne'
  have hent_true : entropy (conditionalSnd joint true) <
      Real.logb 2 n - (A + 1) / δ + Real.logb 2 pB := by
    rw [entropy_eq_sum_surprisal]
    have hsum1 : ∑ i : α, (conditionalSnd joint true i).toReal = 1 :=
      sum_toReal (conditionalSnd joint true)
    have hcond_eq : ∀ i : α, i ∈ B →
        (conditionalSnd joint true i).toReal = (μ i).toReal / pB := by
      intro i hi
      have hj_true : joint (true, i) = μ i := by
        simp only [joint, PMF.map_apply]
        rw [tsum_eq_single i]
        · simp [ind, hi]
        · intro ω hω; simp [Prod.mk.injEq, Ne.symm hω]
      rw [conditionalSnd_apply joint true hts, ENNReal.toReal_div, hmarg_true, hj_true]
    have hlt_all : ∀ i : α, i ∈ B →
        (conditionalSnd joint true i).toReal * surprisal (conditionalSnd joint true) i <
          (conditionalSnd joint true i).toReal *
            (Real.logb 2 n - (A + 1) / δ + Real.logb 2 pB) := by
      intro i hi
      have hpos_i : 0 < (μ i).toReal := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ θ) hi
      have hpos_cond : 0 < (conditionalSnd joint true i).toReal := by
        rw [hcond_eq i hi]; exact div_pos hpos_i hBpos
      refine mul_lt_mul_of_pos_left ?_ hpos_cond
      rw [surprisal, hcond_eq i hi, Real.logb_div hpos_i.ne' hBpos.ne', neg_sub]
      have hθ : (A + 1) / δ - Real.logb 2 n = Real.logb 2 θ := by
        rw [Real.logb_div (by positivity) hn_real.ne',
          Real.logb_rpow (by norm_num) (by norm_num)]
      have hlog_gt : (A + 1) / δ - Real.logb 2 n < Real.logb 2 (μ i).toReal := by
        rw [hθ]; exact Real.logb_lt_logb (by norm_num) (by positivity) hi
      linarith
    have hle_all : ∀ i : α,
        (conditionalSnd joint true i).toReal * surprisal (conditionalSnd joint true) i ≤
          (conditionalSnd joint true i).toReal *
            (Real.logb 2 n - (A + 1) / δ + Real.logb 2 pB) := by
      intro i
      by_cases hi : i ∈ B
      · exact (hlt_all i hi).le
      · have hj0 : joint (true, i) = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
          intro ω
          by_cases hω : ω = i
          · subst hω; simp [ind, hi]
          · simp [Prod.mk.injEq, Ne.symm hω]
        have hzero : (conditionalSnd joint true i).toReal = 0 := by
          rw [conditionalSnd_apply joint true hts, hj0, ENNReal.zero_div, ENNReal.toReal_zero]
        simp [hzero]
    obtain ⟨i₀, hi₀B, _⟩ := hB_sup
    have hlt_sum : ∑ i : α, (conditionalSnd joint true i).toReal *
          surprisal (conditionalSnd joint true) i <
        ∑ i : α, (conditionalSnd joint true i).toReal *
          (Real.logb 2 n - (A + 1) / δ + Real.logb 2 pB) :=
      Finset.sum_lt_sum (fun i _ => hle_all i) ⟨i₀, Finset.mem_univ _, hlt_all i₀ hi₀B⟩
    rwa [← Finset.sum_mul, hsum1, one_mul] at hlt_sum
  have hent_false : entropy (conditionalSnd joint false) ≤ Real.logb 2 n :=
    entropy_le_log_card _
  have hcond_bound : conditionalEntropy joint <
      pB * (Real.logb 2 n - (A + 1) / δ + Real.logb 2 pB) + (1 - pB) * Real.logb 2 n := by
    rw [conditionalEntropy_eq_sum, Fintype.sum_bool, hmarg_true, hmarg_false]
    have h1 := mul_lt_mul_of_pos_left hent_true hBpos
    have h2 := mul_le_mul_of_nonneg_left hent_false (sub_nonneg.mpr hB_le1)
    linarith
  have hlog_pB : pB * Real.logb 2 pB ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hBpos.le
      (Real.logb_nonpos (by norm_num) hBpos.le hB_le1)
  have hA1 : A + 1 < pB * ((A + 1) / δ) := by
    have hdiv_pos : 0 < (A + 1) / δ := div_pos (by linarith) hδ0
    calc A + 1 = δ * ((A + 1) / δ) := by field_simp [hδ0.ne']
      _ < pB * ((A + 1) / δ) := mul_lt_mul_of_pos_right hgt hdiv_pos
  have hcontra : entropy μ < Real.logb 2 n - A := by
    calc entropy μ ≤ 1 + conditionalEntropy joint := hH_le_chain
      _ < 1 + (pB * (Real.logb 2 n - (A + 1) / δ + Real.logb 2 pB) +
          (1 - pB) * Real.logb 2 n) := by linarith
      _ = Real.logb 2 n + 1 - pB * ((A + 1) / δ) + pB * Real.logb 2 pB := by ring
      _ < Real.logb 2 n - A := by linarith
  linarith

/-- Pointwise entropy-to-min-entropy decomposition: any finite distribution `μ` with
`H(μ) ≥ log₂ |α| - A` (`A ≥ 0`) admits a `μ₂` satisfying `(1 - δ) * μ₂(a) ≤ μ(a)` everywhere,
`dist μ μ₂ ≤ δ`, and `H_∞(μ₂) ≥ log₂ |α| - (A + 1) / δ + log₂ (1 - δ)`. -/
theorem exists_pmf_pointwise_le_minEntropy_ge {α : Type*} [Fintype α] (μ : PMF α)
    {A δ : ℝ} (hA : 0 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hH : Real.logb 2 (Fintype.card α) - A ≤ entropy μ) :
    ∃ μ₂ : PMF α,
      (∀ a : α, (1 - δ) * (μ₂ a).toReal ≤ (μ a).toReal) ∧
      dist μ μ₂ ≤ δ ∧
      Real.logb 2 (Fintype.card α) - (A + 1) / δ + Real.logb 2 (1 - δ) ≤ minEntropy μ₂ := by
  let k : ℝ := Real.logb 2 (Fintype.card α) - (A + 1) / δ
  have hn_pos : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨μ.support_nonempty.choose⟩
  have hθ : (2 : ℝ) ^ (-k) = (2 : ℝ) ^ ((A + 1) / δ) / Fintype.card α := by
    rw [show -k = (A + 1) / δ - Real.logb 2 (Fintype.card α) by simp only [k]; ring,
      Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) hn_pos]
  have hheavy : (μ.toOuterMeasure {a | (2 : ℝ) ^ (-k) < (μ a).toReal}).toReal ≤ δ := by
    rw [hθ]; exact heavy_mass_le_of_entropy_ge μ hA hδ0 hδ1 hH
  let light : Set α := {a | (μ a).toReal ≤ (2 : ℝ) ^ (-k)}
  have hpartition : (μ.toOuterMeasure light).toReal +
      (μ.toOuterMeasure {a | (2 : ℝ) ^ (-k) < (μ a).toReal}).toReal = 1 := by
    simpa only [light, Set.compl_ofPred, not_le] using toOuterMeasure_toReal_add_compl μ light
  have hlight : 1 - δ ≤ (μ.toOuterMeasure light).toReal := by linarith
  have hlight_pos : 0 < (μ.toOuterMeasure light).toReal := by linarith
  have hevent := (toOuterMeasure_toReal_pos_iff μ light).mp hlight_pos
  let μ₂ : PMF α := μ.filter light hevent
  refine ⟨μ₂, fun a => ?_, ?_, (le_minEntropy_iff _).mpr fun a => ?_⟩
  · simp only [μ₂, filter_apply_toReal]
    split_ifs with ha
    · calc (1 - δ) * ((μ a).toReal / (μ.toOuterMeasure light).toReal)
          ≤ (μ.toOuterMeasure light).toReal * ((μ a).toReal / (μ.toOuterMeasure light).toReal) :=
            mul_le_mul_of_nonneg_right hlight (div_nonneg ENNReal.toReal_nonneg hlight_pos.le)
        _ = (μ a).toReal := by field_simp [hlight_pos.ne']
    · simp
  · rw [dist_filter]
    simpa only [light, Set.compl_ofPred, not_le] using hheavy
  · simp only [μ₂, filter_apply_toReal]
    split_ifs with ha
    · have hpow : (2 : ℝ) ^ (-(k + Real.logb 2 (1 - δ))) = (2 : ℝ) ^ (-k) / (1 - δ) := by
        rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg zero_le_two (Real.logb 2 (1 - δ)),
          Real.rpow_logb two_pos (by norm_num) (by linarith), ← div_eq_mul_inv]
      rw [hpow]
      exact div_le_div₀ (by positivity) ha (by linarith) hlight
    · positivity

end CslibFrontier.Probability
