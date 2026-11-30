/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import CslibFrontier.Probability.Divergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Normalized Finite Shannon Entropy and Support Lower Bounds

Normalized finite Shannon entropy scales the Shannon entropy of a discrete distribution on a finite
type by the logarithm of an ambient alphabet size `C`:

```
H_C(p) = H(p) / log₂ C = (-∑ a, p(a) log p(a)) / log C.
```

When `p` is supported inside a finite set `s` of size at most `C`, `H_C(p)` lies in `[0, 1]`,
vanishes on point masses, equals `1` on the uniform distribution of size `C ≥ 2`, and yields the
exponential support-cardinality lower bound `C ^ H_C(p) ≤ |s|`.

## Main definitions

* `Cslib.Probability.PMF.normalizedEntropy`: normalized Shannon entropy relative to ambient
  cardinality `C`.

## Main results

* `Cslib.Probability.PMF.normalizedEntropy_eq_sum_negMulLog_div`: equivalence with the natural
  logarithm ratio `(-∑ p log p) / log C`.
* `Cslib.Probability.PMF.normalizedEntropy_nonneg`, `.normalizedEntropy_le_one_of_support_subset`:
  range bounds in `[0, 1]`.
* `Cslib.Probability.PMF.normalizedEntropy_eq_zero_of_subsingleton_support`,
  `.normalizedEntropy_uniformOfFinset_eq_one`: point-mass and uniform-support extremes.
* `Cslib.Probability.PMF.rpow_normalizedEntropy_le_card_of_support_subset`: exponential support
  lower bound `C ^ H_C(p) ≤ |s|`.
* `Cslib.Probability.PMF.isBigO_rpow_normalizedEntropy_of_isTheta`: asymptotic `Ω(C ^ H_C)` lower
  bound for any quantity of order `Θ(|s|)`.
-/

public section

namespace Cslib.Probability.PMF

open Filter Asymptotics

variable {α : Type*}

private theorem log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

/-- Normalized Shannon entropy of a finite distribution `p` relative to ambient cardinality `C`.
Takes value `0` when `C ≤ 1` (matching `Real.logb 2 C = 0` at `C = 0, 1`). -/
noncomputable def normalizedEntropy [Finite α] (p : PMF α) (C : ℕ) : ℝ :=
  entropy p / Real.logb 2 C

/-- Equivalence of `normalizedEntropy` with the natural-logarithm ratio
`(∑ a, Real.negMulLog (p a).toReal) / Real.log C`. -/
theorem normalizedEntropy_eq_sum_negMulLog_div [Fintype α] (p : PMF α) (C : ℕ) :
    normalizedEntropy p C = (∑ a, Real.negMulLog (p a).toReal) / Real.log C := by
  rw [normalizedEntropy, entropy_eq_sum, Real.logb, div_div_div_cancel_right₀ log_two_pos.ne']

/-- Normalized Shannon entropy is nonnegative for every `C`. -/
theorem normalizedEntropy_nonneg [Finite α] (p : PMF α) (C : ℕ) :
    0 ≤ normalizedEntropy p C := by
  rw [normalizedEntropy]
  rcases C with _ | C
  · simp
  · exact div_nonneg (entropy_nonneg p)
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_pos C))

/-- Normalized Shannon entropy is at most `1` whenever `p` is supported on a finite set `s` of
cardinality at most `C`. -/
theorem normalizedEntropy_le_one_of_support_subset [Finite α] (p : PMF α) {s : Finset α} {C : ℕ}
    (hsupp : p.support ⊆ s) (hcard : s.card ≤ C) :
    normalizedEntropy p C ≤ 1 := by
  rw [normalizedEntropy]
  by_cases hC : C ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hC with rfl | rfl <;> simp
  · have hCgt1 : 1 < C := by omega
    have hlogpos : 0 < Real.logb 2 C := Real.logb_pos (by norm_num) (by exact_mod_cast hCgt1)
    rw [div_le_one hlogpos]
    obtain ⟨a, ha⟩ := p.support_nonempty
    have hspos : 0 < s.card := Finset.card_pos.mpr ⟨a, hsupp ha⟩
    exact (entropy_le_logb_card_of_support_subset p hsupp).trans
      (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hspos) (by exact_mod_cast hcard))

/-- A distribution supported on at most one outcome has zero normalized entropy. -/
theorem normalizedEntropy_eq_zero_of_subsingleton_support [Finite α] (p : PMF α) (C : ℕ)
    (h : p.support.Subsingleton) : normalizedEntropy p C = 0 := by
  rw [normalizedEntropy, entropy_eq_zero_of_subsingleton_support p h, zero_div]

/-- The uniform distribution on a finite set `s` of size `C ≥ 2` has normalized entropy `1`. -/
theorem normalizedEntropy_uniformOfFinset_eq_one [Finite α] {s : Finset α} (hs : s.Nonempty)
    {C : ℕ} (hC : 1 < C) (hcard : s.card = C) :
    normalizedEntropy (uniformOfFinset s hs) C = 1 := by
  rw [normalizedEntropy, entropy_uniformOfFinset s hs, hcard]
  exact div_self (Real.logb_pos (by norm_num) (by exact_mod_cast hC)).ne'

/-- **Exponential support lower bound**: if `p` is supported inside a finite set `s` with
`|s| ≤ C`, then `C ^ normalizedEntropy p C ≤ |s|`. -/
theorem rpow_normalizedEntropy_le_card_of_support_subset [Finite α] (p : PMF α) {s : Finset α}
    {C : ℕ} (hsupp : p.support ⊆ s) (hcard : s.card ≤ C) :
    (C : ℝ) ^ normalizedEntropy p C ≤ (s.card : ℝ) := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hspos : 1 ≤ s.card := Finset.one_le_card.mpr ⟨a, hsupp ha⟩
  by_cases hC1 : C = 1
  · have hs1 : s.card = 1 := by omega
    rw [hC1, hs1]
    simp
  · have hCgt1 : 1 < C := by omega
    have hCpos : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
    have hsposR : (0 : ℝ) < s.card := by exact_mod_cast (by omega : 0 < s.card)
    have hlogCpos : 0 < Real.log C := Real.log_pos (by exact_mod_cast hCgt1)
    have hent := entropy_le_logb_card_of_support_subset p hsupp
    have hlog_bound : Real.log C * normalizedEntropy p C ≤ Real.log s.card := by
      rw [Real.logb] at hent
      rw [normalizedEntropy, Real.logb]
      have hmul : Real.log C * (entropy p / (Real.log C / Real.log 2)) =
          entropy p * Real.log 2 := by
        field_simp [hlogCpos.ne', log_two_pos.ne']
      rw [hmul]
      exact (le_div_iff₀ log_two_pos).mp hent
    rw [Real.rpow_def_of_pos hCpos]
    calc Real.exp (Real.log C * normalizedEntropy p C)
        ≤ Real.exp (Real.log s.card) := Real.exp_le_exp.mpr hlog_bound
      _ = (s.card : ℝ) := Real.exp_log hsposR

/-- Asymptotic exponential support-size lower bound: any cost function of order `Θ(|s_n|)`
satisfies `C_n ^ H_{C_n}(p_n) = O(cost_n)`. -/
theorem isBigO_rpow_normalizedEntropy_of_isTheta {β : ℕ → Type*} [∀ n, Finite (β n)]
    (p : ∀ n, PMF (β n)) (s : ∀ n, Finset (β n)) (C : ℕ → ℕ)
    (hsupp : ∀ n, (p n).support ⊆ s n) (hcard : ∀ n, (s n).card ≤ C n)
    {cost : ℕ → ℝ} (hTheta : cost =Θ[atTop] fun n ↦ ((s n).card : ℝ)) :
    (fun n ↦ (C n : ℝ) ^ normalizedEntropy (p n) (C n)) =O[atTop] cost := by
  have hle : (fun n ↦ (C n : ℝ) ^ normalizedEntropy (p n) (C n)) =O[atTop]
      (fun n ↦ ((s n).card : ℝ)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    have hnonneg : 0 ≤ (C n : ℝ) ^ normalizedEntropy (p n) (C n) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [one_mul, Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact rpow_normalizedEntropy_le_card_of_support_subset (p n) (hsupp n) (hcard n)
  exact hle.trans hTheta.2

end Cslib.Probability.PMF
