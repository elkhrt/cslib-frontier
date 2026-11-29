module

public import CslibFrontier.Init
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong Inclusion-Exclusion, Binomial Ratios, and Factorial Ratio Estimates

This module provides general combinatorial and analytic inequalities for finite set unions,
binomial coefficients, and ratios of factorials.

## Main results

* `CslibFrontier.Combinatorics.sq_sum_card_le_card_biUnion_mul`: exact Chung–Erdős second-moment
  inequality `(∑ |W i|)² ≤ |⋃ W i| · (∑ |W i| + ∑_{i ≠ j} |W i ∩ W j|)`.
* `CslibFrontier.Combinatorics.card_biUnion_ge_of_second_moment`: universal second-moment lower
  bound `|⋃ W i| ≥ (∑ |W i|) / (1 + c)` whenever `∑_{i ≠ j} |W i ∩ W j| ≤ c · ∑ |W i|`.
* `CslibFrontier.Combinatorics.card_biUnion_ge_of_pairwise_bound`: strong inclusion-exclusion
  lower bound `|⋃ W i| ≥ (∑ |W i|) / (4 λ)` for `λ ≥ 1` and `∑_{i ≠ j} |W i ∩ W j| ≤ 2 λ ∑ |W i|`.
* `CslibFrontier.Combinatorics.sum_choose_le_geometric`: geometric tail upper bound on binomial
  prefix sums `∑_{i ≤ a} C(m, i) ≤ ((m - a + 1) / (m - 2 a + 1)) · C(m, a)` for `2 a < m`.
* `CslibFrontier.Combinatorics.choose_sub_ratio_le_pow`: `C(M - Δ, ℓ - Δ) / C(M, ℓ) ≤ (ℓ / M)^Δ`.
* `CslibFrontier.Combinatorics.choose_le_exp_pow`: elementary bound `C(N, k) ≤ (e N / k)^k`.
* `CslibFrontier.Combinatorics.choose_ratio_lower_bound`: exact elementary factorial ratio bound
  `C(m, ℓ + s) · ℓ^s · (m - ℓ - D)^(D - s) ≤ C(m - D, ℓ) · m^D`.
* `CslibFrontier.Combinatorics.abs_log_factorial_div_sub_le` and
  `CslibFrontier.Combinatorics.log_factorial_div_isBigO`: non-asymptotic and asymptotic estimates
  for `ln((a + f)! / (a - g)!) - (f + g) ln a`.
-/

public section

namespace CslibFrontier.Combinatorics

private lemma sum_range_natCast (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_cast (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma factorial_add_eq_mul_prod (a f : ℕ) :
    (a + f).factorial = a.factorial * ∏ i ∈ Finset.range f, (a + i + 1) := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, ih, Finset.prod_range_succ]
    ring

private lemma factorial_eq_sub_mul_prod {a g : ℕ} (hg : g ≤ a) :
    a.factorial = (a - g).factorial * ∏ i ∈ Finset.range g, (a - i) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have hg' : g ≤ a := Nat.le_of_succ_le hg
    have hsub : a - g = (a - (g + 1)) + 1 := by omega
    rw [ih hg', Finset.prod_range_succ]
    have hfac : (a - g).factorial = (a - g) * (a - (g + 1)).factorial := by
      conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
    rw [hfac]
    ring

private lemma log_one_sub_ge_neg_two_mul {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h2
  have hbound : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    have heq : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      field_simp [ne_of_gt h1]
      ring
    rw [heq, div_le_iff₀ h1]
    nlinarith
  linarith

private lemma log_factorial_add_div_eq {a f : ℕ} (ha : 0 < a) :
    Real.log (((a + f).factorial : ℝ) / (a.factorial : ℝ)) - (f : ℝ) * Real.log (a : ℝ) =
      ∑ i ∈ Finset.range f, Real.log (1 + ((i + 1 : ℕ) : ℝ) / (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hfac_pos : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  have hprod : (((a + f).factorial : ℝ) / (a.factorial : ℝ)) =
      ∏ i ∈ Finset.range f, ((a + i + 1 : ℕ) : ℝ) := by
    rw [factorial_add_eq_mul_prod, Nat.cast_mul, Nat.cast_prod,
      mul_div_cancel_left₀ _ (ne_of_gt hfac_pos)]
  rw [hprod, Real.log_prod (fun i _ ↦ by positivity)]
  have hsplit : ∀ i ∈ Finset.range f,
      Real.log ((a + i + 1 : ℕ) : ℝ) =
        Real.log (a : ℝ) + Real.log (1 + ((i + 1 : ℕ) : ℝ) / (a : ℝ)) := by
    intro i _
    have heq : ((a + i + 1 : ℕ) : ℝ) = (a : ℝ) * (1 + ((i + 1 : ℕ) : ℝ) / (a : ℝ)) := by
      push_cast
      field_simp [ne_of_gt ha_pos]
      ring
    rw [heq, Real.log_mul (ne_of_gt ha_pos) (by positivity)]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

private lemma log_factorial_div_sub_eq {a g : ℕ} (ha : 0 < a) (hg : g < a) :
    Real.log ((a.factorial : ℝ) / ((a - g).factorial : ℝ)) - (g : ℝ) * Real.log (a : ℝ) =
      ∑ i ∈ Finset.range g, Real.log (1 - (i : ℝ) / (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hfac_pos : (0 : ℝ) < ((a - g).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (a - g))
  have hprod : ((a.factorial : ℝ) / ((a - g).factorial : ℝ)) =
      ∏ i ∈ Finset.range g, ((a - i : ℕ) : ℝ) := by
    rw [factorial_eq_sub_mul_prod (le_of_lt hg), Nat.cast_mul, Nat.cast_prod,
      mul_div_cancel_left₀ _ (ne_of_gt hfac_pos)]
  rw [hprod]
  have hne : ∀ i ∈ Finset.range g, ((a - i : ℕ) : ℝ) ≠ 0 := by
    intro i hi
    have hi_lt : i < g := Finset.mem_range.mp hi
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [Real.log_prod hne]
  have hsplit : ∀ i ∈ Finset.range g,
      Real.log ((a - i : ℕ) : ℝ) =
        Real.log (a : ℝ) + Real.log (1 - (i : ℝ) / (a : ℝ)) := by
    intro i hi
    have hi_lt : i < g := Finset.mem_range.mp hi
    have hpos : 0 < 1 - (i : ℝ) / (a : ℝ) := by
      rw [sub_pos, div_lt_one ha_pos]
      exact Nat.cast_lt.mpr (by omega)
    have heq : ((a - i : ℕ) : ℝ) = (a : ℝ) * (1 - (i : ℝ) / (a : ℝ)) := by
      rw [Nat.cast_sub (by omega : i ≤ a)]
      field_simp [ne_of_gt ha_pos]
    rw [heq, Real.log_mul (ne_of_gt ha_pos) (ne_of_gt hpos)]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

/-- Non-asymptotic factorial ratio logarithm estimate: whenever `0 < a` and `2 * g ≤ a`,
`|ln((a + f)! / (a - g)!) - (f + g) ln a| ≤ (f + g)² / a`. -/
theorem abs_log_factorial_div_sub_le {a f g : ℕ} (ha : 0 < a) (hg : 2 * g ≤ a) :
    |Real.log (((a + f).factorial : ℝ) / ((a - g).factorial : ℝ)) -
        ((f + g : ℕ) : ℝ) * Real.log (a : ℝ)| ≤
      ((f + g : ℕ) : ℝ) ^ 2 / (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hg_lt : g < a := by omega
  have hdiv_eq :
      (((a + f).factorial : ℝ) / ((a - g).factorial : ℝ)) =
        (((a + f).factorial : ℝ) / (a.factorial : ℝ)) *
          ((a.factorial : ℝ) / ((a - g).factorial : ℝ)) := by
    have hpos : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    field_simp [hpos]
  have hlog_split :
      Real.log (((a + f).factorial : ℝ) / ((a - g).factorial : ℝ)) -
          ((f + g : ℕ) : ℝ) * Real.log (a : ℝ) =
        (∑ i ∈ Finset.range f, Real.log (1 + ((i + 1 : ℕ) : ℝ) / (a : ℝ))) +
          (∑ i ∈ Finset.range g, Real.log (1 - (i : ℝ) / (a : ℝ))) := by
    rw [hdiv_eq, Real.log_mul (by positivity) (by positivity)]
    have h1 := log_factorial_add_div_eq (f := f) ha
    have h2 := log_factorial_div_sub_eq ha hg_lt
    rw [Nat.cast_add]
    linarith
  rw [hlog_split, abs_le]
  constructor
  · have hpos_sum : 0 ≤ ∑ i ∈ Finset.range f, Real.log (1 + ((i + 1 : ℕ) : ℝ) / (a : ℝ)) :=
      Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (by
        have : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (a : ℝ) := by positivity
        linarith)
    have hneg_sum : -((g : ℝ) ^ 2 / (a : ℝ)) ≤
        ∑ i ∈ Finset.range g, Real.log (1 - (i : ℝ) / (a : ℝ)) := by
      have hterm : ∀ i ∈ Finset.range g,
          -2 * ((i : ℝ) / (a : ℝ)) ≤ Real.log (1 - (i : ℝ) / (a : ℝ)) := by
        intro i hi
        have hi_lt : i < g := Finset.mem_range.mp hi
        have hle : (i : ℝ) / (a : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ ha_pos]
          have : (2 * i : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 2 * i ≤ a)
          linarith
        exact log_one_sub_ge_neg_two_mul (by positivity) hle
      have hsum := Finset.sum_le_sum hterm
      have hcalc : (∑ i ∈ Finset.range g, -2 * ((i : ℝ) / (a : ℝ))) =
          -(((g : ℝ) * ((g : ℝ) - 1)) / (a : ℝ)) := by
        have hstep : (∑ i ∈ Finset.range g, -2 * ((i : ℝ) / (a : ℝ))) =
            (-2 / (a : ℝ)) * ∑ i ∈ Finset.range g, (i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hstep, sum_range_cast g]
        ring
      rw [hcalc] at hsum
      have hgg : (g : ℝ) * ((g : ℝ) - 1) ≤ (g : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) g]
      have hdiv_le := div_le_div_of_nonneg_right hgg (le_of_lt ha_pos)
      linarith
    have hsq : (g : ℝ) ^ 2 / (a : ℝ) ≤ ((f + g : ℕ) : ℝ) ^ 2 / (a : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt ha_pos)
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) f, Nat.cast_nonneg (α := ℝ) g]
    linarith
  · have hneg_sum : ∑ i ∈ Finset.range g, Real.log (1 - (i : ℝ) / (a : ℝ)) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      have hi_lt : i < g := Finset.mem_range.mp hi
      have hpos : 0 < 1 - (i : ℝ) / (a : ℝ) := by
        rw [sub_pos, div_lt_one ha_pos]
        exact Nat.cast_lt.mpr (by omega)
      have hle := Real.log_le_sub_one_of_pos hpos
      have hnn : (0 : ℝ) ≤ (i : ℝ) / (a : ℝ) := by positivity
      linarith
    have hpos_sum : ∑ i ∈ Finset.range f, Real.log (1 + ((i + 1 : ℕ) : ℝ) / (a : ℝ)) ≤
        (f : ℝ) ^ 2 / (a : ℝ) := by
      have hterm : ∀ i ∈ Finset.range f,
          Real.log (1 + ((i + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ ((i + 1 : ℕ) : ℝ) / (a : ℝ) := by
        intro i _
        have h := Real.log_le_sub_one_of_pos (show 0 < 1 + ((i + 1 : ℕ) : ℝ) / (a : ℝ) by
          positivity)
        linarith
      have hsum := Finset.sum_le_sum hterm
      have hcalc : (∑ i ∈ Finset.range f, ((i + 1 : ℕ) : ℝ) / (a : ℝ)) =
          ((f : ℝ) * ((f : ℝ) + 1) / 2) / (a : ℝ) := by
        rw [← Finset.sum_div, sum_range_natCast]
      rw [hcalc] at hsum
      have hff : (f : ℝ) * ((f : ℝ) + 1) / 2 ≤ (f : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos f with rfl | hfpos
        · simp
        · have hf1 : (1 : ℝ) ≤ (f : ℝ) := Nat.one_le_cast.mpr hfpos
          nlinarith
      exact le_trans hsum (div_le_div_of_nonneg_right hff (le_of_lt ha_pos))
    have hsq : (f : ℝ) ^ 2 / (a : ℝ) ≤ ((f + g : ℕ) : ℝ) ^ 2 / (a : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt ha_pos)
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) f, Nat.cast_nonneg (α := ℝ) g]
    linarith

/-- Asymptotic factorial ratio logarithm estimate: if `f + g = o(a)`, then
`ln((a + f)! / (a - g)!) - (f + g) ln a = O((f + g)² / a)`. -/
theorem log_factorial_div_isBigO (a f g : ℕ → ℕ)
    (h : (fun n ↦ ((f n + g n : ℕ) : ℝ)) =o[Filter.atTop] (fun n ↦ (a n : ℝ))) :
    (fun n ↦
        Real.log (((a n + f n).factorial : ℝ) / ((a n - g n).factorial : ℝ)) -
          ((f n + g n : ℕ) : ℝ) * Real.log (a n : ℝ)) =O[Filter.atTop]
      (fun n ↦ ((f n + g n : ℕ) : ℝ) ^ 2 / (a n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [h.def (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hn ⊢
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at hn
  have hnn : 0 ≤ ((f n + g n : ℕ) : ℝ) ^ 2 / (a n : ℝ) :=
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rw [one_mul, abs_of_nonneg hnn]
  have h2fg : 2 * (f n + g n) ≤ a n := by
    have : (2 * (f n + g n) : ℝ) ≤ (a n : ℝ) := by
      push_cast at hn ⊢
      linarith
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos (a n) with ha0 | hapos
  · have hf0 : f n = 0 := by omega
    have hg0 : g n = 0 := by omega
    simp [ha0, hf0, hg0]
  · exact abs_log_factorial_div_sub_le (f := f n) (g := g n) hapos (by omega)

/-- Exact second-moment (Chung–Erdős) inequality for finite set unions:
`(∑_{i ∈ s} |W i|)² ≤ |⋃_{i ∈ s} W i| · (∑_{i ∈ s} |W i| + ∑_{i ≠ j} |W i ∩ W j|)`. -/
theorem sq_sum_card_le_card_biUnion_mul {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (W : ι → Finset α) :
    (∑ i ∈ s, ((W i).card : ℝ)) ^ 2 ≤
      ((s.biUnion W).card : ℝ) *
        (∑ i ∈ s, ((W i).card : ℝ) +
          ∑ i ∈ s, ∑ j ∈ s.erase i, ((W i ∩ W j).card : ℝ)) := by
  let U : Finset α := s.biUnion W
  let deg : α → ℝ := fun x ↦ ∑ i ∈ s, if x ∈ W i then 1 else 0
  have hsum1 : ∑ x ∈ U, deg x = ∑ i ∈ s, ((W i).card : ℝ) := by
    simp only [deg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsub : W i ⊆ U := Finset.subset_biUnion_of_mem W hi
    rw [← Finset.sum_filter]
    have hfilt : U.filter (fun x ↦ x ∈ W i) = W i := by
      ext x
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hx ↦ hsub hx
    rw [hfilt]
    simp
  have hsum2 : ∑ x ∈ U, (deg x) ^ 2 =
      ∑ i ∈ s, ((W i).card : ℝ) + ∑ i ∈ s, ∑ j ∈ s.erase i, ((W i ∩ W j).card : ℝ) := by
    have hexp : ∑ x ∈ U, (deg x) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, ((W i ∩ W j).card : ℝ) := by
      have hsq : ∀ x ∈ U, (deg x) ^ 2 =
          ∑ i ∈ s, ∑ j ∈ s, if x ∈ W i ∩ W j then (1 : ℝ) else 0 := by
        intro x _
        simp only [deg, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hi : x ∈ W i <;> by_cases hj : x ∈ W j <;> simp [hi, hj]
      rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : W i ∩ W j ⊆ U :=
        Finset.Subset.trans Finset.inter_subset_left (Finset.subset_biUnion_of_mem W hi)
      rw [← Finset.sum_filter]
      have hfilt : U.filter (fun x ↦ x ∈ W i ∩ W j) = W i ∩ W j := by
        ext x
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hx ↦ hsub hx
      rw [hfilt]
      simp
    rw [hexp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.add_sum_erase s (fun j ↦ ((W i ∩ W j).card : ℝ)) hi, Finset.inter_self]
  have hcs := sq_sum_le_card_mul_sum_sq (s := U) (f := deg)
  rw [hsum1, hsum2] at hcs
  exact hcs

/-- Universal Chung–Erdős union lower bound: if `∑_{i ≠ j} |W i ∩ W j| ≤ c · ∑_i |W i|` with
`c ≥ 0`, then `|⋃_i W i| ≥ (∑_i |W i|) / (1 + c)`. -/
theorem card_biUnion_ge_of_second_moment {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (W : ι → Finset α) {c : ℝ} (hc : 0 ≤ c)
    (hinter : (∑ i ∈ s, ∑ j ∈ s.erase i, ((W i ∩ W j).card : ℝ)) ≤
      c * ∑ i ∈ s, ((W i).card : ℝ)) :
    (∑ i ∈ s, ((W i).card : ℝ)) / (1 + c) ≤ ((s.biUnion W).card : ℝ) := by
  have hS_nonneg : 0 ≤ ∑ i ∈ s, ((W i).card : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have h1c : 0 < 1 + c := by linarith
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · rw [← hS0, zero_div]
    exact Nat.cast_nonneg _
  · have hcs := sq_sum_card_le_card_biUnion_mul s W
    have hstep : (∑ i ∈ s, ((W i).card : ℝ)) ^ 2 ≤
        ((s.biUnion W).card : ℝ) * ((1 + c) * ∑ i ∈ s, ((W i).card : ℝ)) := by
      refine le_trans hcs (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      linarith
    rw [div_le_iff₀ h1c]
    nlinarith

/-- Strong inclusion-exclusion lower bound: if `1 ≤ λ` and
`∑_{i ≠ j} |W i ∩ W j| ≤ 2 λ · ∑_i |W i|`, then `|⋃_i W i| ≥ (∑_i |W i|) / (4 λ)`. -/
theorem card_biUnion_ge_of_pairwise_bound {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (W : ι → Finset α) {lam : ℝ} (hlam : 1 ≤ lam)
    (hinter : (∑ i ∈ s, ∑ j ∈ s.erase i, ((W i ∩ W j).card : ℝ)) ≤
      2 * lam * ∑ i ∈ s, ((W i).card : ℝ)) :
    (∑ i ∈ s, ((W i).card : ℝ)) / (4 * lam) ≤ ((s.biUnion W).card : ℝ) := by
  have h1 := card_biUnion_ge_of_second_moment s W (by linarith : 0 ≤ 2 * lam) hinter
  have hS_nonneg : 0 ≤ ∑ i ∈ s, ((W i).card : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  refine le_trans ?_ h1
  exact div_le_div_of_nonneg_left hS_nonneg (by linarith) (by linarith)

/-- Geometric tail upper bound on binomial prefix sums: for `2 a < m`,
`∑_{i=0}^a C(m, i) ≤ ((m - a + 1) / (m - 2 a + 1)) · C(m, a)`. -/
theorem sum_choose_le_geometric {m a : ℕ} (h2a : 2 * a < m) :
    (∑ i ∈ Finset.range (a + 1), (m.choose i : ℝ)) ≤
      (((m - a + 1 : ℕ) : ℝ) / ((m - 2 * a + 1 : ℕ) : ℝ)) * (m.choose a : ℝ) := by
  have hden_pos : (0 : ℝ) < ((m - a + 1 : ℕ) : ℝ) := by positivity
  let r : ℝ := (a : ℝ) / ((m - a + 1 : ℕ) : ℝ)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by
    simp only [r]
    rw [div_lt_one hden_pos]
    exact_mod_cast (by omega : a < m - a + 1)
  have hstep : ∀ j ≤ a, (m.choose (a - j) : ℝ) ≤ r ^ j * (m.choose a : ℝ) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : j ≤ a := Nat.le_of_succ_le hj
      have h1 := ih hj'
      have hpos : 0 < a - j := by omega
      have hsub : a - j = (a - (j + 1)) + 1 := by omega
      have hrec : m.choose (a - (j + 1)) * (m - (a - (j + 1))) =
          m.choose (a - j) * (a - j) := by
        have h := Nat.choose_succ_right_eq m (a - (j + 1))
        rw [← hsub] at h
        linarith
      have hrecR : (m.choose (a - (j + 1)) : ℝ) * ((m - (a - (j + 1)) : ℕ) : ℝ) =
          (m.choose (a - j) : ℝ) * ((a - j : ℕ) : ℝ) := by exact_mod_cast hrec
      have hma : m - a + 1 ≤ m - (a - (j + 1)) := by omega
      have hmaR : ((m - a + 1 : ℕ) : ℝ) ≤ ((m - (a - (j + 1)) : ℕ) : ℝ) := Nat.cast_le.mpr hma
      have hajR : ((a - j : ℕ) : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (by omega)
      have hratio : (m.choose (a - (j + 1)) : ℝ) ≤ r * (m.choose (a - j) : ℝ) := by
        simp only [r]
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        have hle1 : (m.choose (a - (j + 1)) : ℝ) * ((m - a + 1 : ℕ) : ℝ) ≤
            (m.choose (a - (j + 1)) : ℝ) * ((m - (a - (j + 1)) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hmaR (Nat.cast_nonneg _)
        have hle2 : (m.choose (a - j) : ℝ) * ((a - j : ℕ) : ℝ) ≤ (m.choose (a - j) : ℝ) * (a : ℝ) :=
          mul_le_mul_of_nonneg_left hajR (Nat.cast_nonneg _)
        linarith
      calc
        (m.choose (a - (j + 1)) : ℝ) ≤ r * (m.choose (a - j) : ℝ) := hratio
        _ ≤ r * (r ^ j * (m.choose a : ℝ)) := mul_le_mul_of_nonneg_left h1 hr_nonneg
        _ = r ^ (j + 1) * (m.choose a : ℝ) := by rw [pow_succ']; ring
  have hrev : (∑ i ∈ Finset.range (a + 1), (m.choose i : ℝ)) =
      ∑ j ∈ Finset.range (a + 1), (m.choose (a - j) : ℝ) := by
    rw [← Finset.sum_range_reflect (fun i ↦ (m.choose i : ℝ)) (a + 1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [hrev]
  calc
    ∑ j ∈ Finset.range (a + 1), (m.choose (a - j) : ℝ)
      ≤ ∑ j ∈ Finset.range (a + 1), r ^ j * (m.choose a : ℝ) :=
        Finset.sum_le_sum fun j hj ↦ hstep j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = (∑ j ∈ Finset.range (a + 1), r ^ j) * (m.choose a : ℝ) := by rw [Finset.sum_mul]
    _ ≤ (1 / (1 - r)) * (m.choose a : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [geom_sum_eq (ne_of_lt hr_lt_one)]
        have h1mr : 0 < 1 - r := by linarith
        have hrew : (r ^ (a + 1) - 1) / (r - 1) = (1 - r ^ (a + 1)) / (1 - r) := by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
        rw [hrew]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt h1mr)
        have : 0 ≤ r ^ (a + 1) := pow_nonneg hr_nonneg _
        linarith
    _ = (((m - a + 1 : ℕ) : ℝ) / ((m - 2 * a + 1 : ℕ) : ℝ)) * (m.choose a : ℝ) := by
        congr 1
        have hnum : ((m - 2 * a + 1 : ℕ) : ℝ) = ((m - a + 1 : ℕ) : ℝ) - (a : ℝ) := by
          have : m - 2 * a + 1 + a = m - a + 1 := by omega
          have hR : ((m - 2 * a + 1 : ℕ) : ℝ) + (a : ℝ) = ((m - a + 1 : ℕ) : ℝ) := by
            exact_mod_cast this
          linarith
        simp only [r]
        rw [hnum]
        field_simp [ne_of_gt hden_pos, ne_of_gt (show (0 : ℝ) < ((m - a + 1 : ℕ) : ℝ) - (a : ℝ) by
          have : (0 : ℝ) < ((m - 2 * a + 1 : ℕ) : ℝ) := by positivity
          linarith)]

/-- Exact binomial ratio inequality: for `Δ ≤ ℓ ≤ M` with `0 < M`,
`C(M - Δ, ℓ - Δ) / C(M, ℓ) ≤ (ℓ / M)^Δ`. -/
theorem choose_sub_ratio_le_pow {M ℓ Δ : ℕ} (hΔ : Δ ≤ ℓ) (hℓ : ℓ ≤ M) (hM : 0 < M) :
    (((M - Δ).choose (ℓ - Δ) : ℝ) / (M.choose ℓ : ℝ)) ≤ ((ℓ : ℝ) / (M : ℝ)) ^ Δ := by
  induction Δ with
  | zero =>
    have hcpos : (0 : ℝ) < (M.choose ℓ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hℓ)
    simp [ne_of_gt hcpos]
  | succ Δ ih =>
    have hΔ' : Δ ≤ ℓ := Nat.le_of_succ_le hΔ
    have h1 := ih hΔ'
    have hMΔ : 0 < M - Δ := by omega
    have hsubM : M - Δ = (M - (Δ + 1)) + 1 := by omega
    have hsubℓ : ℓ - Δ = (ℓ - (Δ + 1)) + 1 := by omega
    have hrec : (M - Δ) * (M - (Δ + 1)).choose (ℓ - (Δ + 1)) =
        (ℓ - Δ) * (M - Δ).choose (ℓ - Δ) := by
      have h := Nat.add_one_mul_choose_eq (M - (Δ + 1)) (ℓ - (Δ + 1))
      rw [← hsubM, ← hsubℓ] at h
      simpa [mul_comm] using h
    have hrecR : ((M - Δ : ℕ) : ℝ) * ((M - (Δ + 1)).choose (ℓ - (Δ + 1)) : ℝ) =
        ((ℓ - Δ : ℕ) : ℝ) * ((M - Δ).choose (ℓ - Δ) : ℝ) := by exact_mod_cast hrec
    have hcpos : (0 : ℝ) < (M.choose ℓ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hℓ)
    have hMΔpos : (0 : ℝ) < ((M - Δ : ℕ) : ℝ) := Nat.cast_pos.mpr hMΔ
    have hfrac : ((M - (Δ + 1)).choose (ℓ - (Δ + 1)) : ℝ) / (M.choose ℓ : ℝ) =
        (((ℓ - Δ : ℕ) : ℝ) / ((M - Δ : ℕ) : ℝ)) *
          (((M - Δ).choose (ℓ - Δ) : ℝ) / (M.choose ℓ : ℝ)) := by
      field_simp [ne_of_gt hcpos, ne_of_gt hMΔpos]
      linarith
    have hmono : ((ℓ - Δ : ℕ) : ℝ) / ((M - Δ : ℕ) : ℝ) ≤ (ℓ : ℝ) / (M : ℝ) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      rw [div_le_div_iff₀ hMΔpos hMpos, Nat.cast_sub hΔ', Nat.cast_sub (le_trans hΔ' hℓ)]
      have hℓM : (ℓ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hℓ
      have hΔnn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [hfrac, pow_succ']
    exact mul_le_mul hmono h1 (by positivity) (by positivity)

/-- Elementary Stirling upper bound: for `0 < k`, `C(N, k) ≤ (e · N / k)^k`. -/
theorem choose_le_exp_pow (N : ℕ) {k : ℕ} (hk : 0 < k) :
    (N.choose k : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : N.choose k * k.factorial ≤ N ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N k
  have hdescR : (N.choose k : ℝ) * (k.factorial : ℝ) ≤ (N : ℝ) ^ k := by exact_mod_cast hdesc
  have hexp_term : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    exact le_trans
      (Finset.single_le_sum (f := fun j ↦ (k : ℝ) ^ j / (j.factorial : ℝ))
        (fun j _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
          (Nat.cast_nonneg _)) hmem) hsum
  have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_pow] at hexp_term
  have hchoose_le : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr hdescR
  have h1 : (N : ℝ) ^ k / (k.factorial : ℝ) =
      ((N : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
    rw [div_pow]
    field_simp [ne_of_gt hk_pos, ne_of_gt hfac_pos]
  calc
    (N.choose k : ℝ) ≤ ((N : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
      rw [← h1]; exact hchoose_le
    _ ≤ ((N : ℝ) / (k : ℝ)) ^ k * (Real.exp 1) ^ k :=
      mul_le_mul_of_nonneg_left hexp_term (by positivity)
    _ = (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
      rw [← mul_pow]
      congr 1
      ring

private lemma mul_pow_le_factorial_add (a s : ℕ) :
    a.factorial * a ^ s ≤ (a + s).factorial := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Nat.factorial_succ]
    have hle : a ≤ a + s + 1 := by omega
    calc
      a.factorial * a ^ s * a ≤ (a + s).factorial * a := Nat.mul_le_mul_right a ih
      _ ≤ (a + s).factorial * (a + s + 1) := Nat.mul_le_mul_left _ hle
      _ = (a + s + 1) * (a + s).factorial := Nat.mul_comm _ _

private lemma factorial_le_factorial_sub_mul_pow {m D : ℕ} (hD : D ≤ m) :
    m.factorial ≤ (m - D).factorial * m ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    have hD' : D ≤ m := Nat.le_of_succ_le hD
    have hsub : m - D = (m - (D + 1)) + 1 := by omega
    have hfac : (m - D).factorial = (m - D) * (m - (D + 1)).factorial := by
      conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
    calc
      m.factorial ≤ (m - D).factorial * m ^ D := ih hD'
      _ = (m - D) * (m - (D + 1)).factorial * m ^ D := by rw [hfac]
      _ ≤ m * (m - (D + 1)).factorial * m ^ D :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le m D))
      _ = (m - (D + 1)).factorial * (m ^ D * m) := by ring
      _ = (m - (D + 1)).factorial * m ^ (D + 1) := by rw [pow_succ]

/-- Exact elementary binomial ratio lower bound: for `s ≤ D` and `ℓ + D ≤ m`,
`C(m, ℓ + s) · ℓ^s · (m - ℓ - D)^(D - s) ≤ C(m - D, ℓ) · m^D`. -/
theorem choose_ratio_lower_bound {m ℓ D s : ℕ} (hsD : s ≤ D) (hℓD : ℓ + D ≤ m) :
    m.choose (ℓ + s) * ℓ ^ s * (m - ℓ - D) ^ (D - s) ≤ (m - D).choose ℓ * m ^ D := by
  have h1 : m.choose (ℓ + s) * (ℓ + s).factorial * (m - (ℓ + s)).factorial = m.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show ℓ + s ≤ m by omega)
    simpa [mul_assoc] using h
  have h2 : (m - D).choose ℓ * ℓ.factorial * (m - D - ℓ).factorial = (m - D).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show ℓ ≤ m - D by omega)
    simpa [mul_assoc] using h
  have hf1 : m.factorial ≤ (m - D).factorial * m ^ D :=
    factorial_le_factorial_sub_mul_pow (by omega)
  have hf2 : ℓ.factorial * ℓ ^ s ≤ (ℓ + s).factorial := mul_pow_le_factorial_add ℓ s
  have hf3 : (m - D - ℓ).factorial * (m - ℓ - D) ^ (D - s) ≤ (m - (ℓ + s)).factorial := by
    have hsub1 : m - D - ℓ = m - ℓ - D := by omega
    have hsub2 : m - ℓ - D + (D - s) = m - (ℓ + s) := by omega
    rw [hsub1, ← hsub2]
    exact mul_pow_le_factorial_add (m - ℓ - D) (D - s)
  have hpos : 0 < (ℓ + s).factorial * (m - (ℓ + s)).factorial * ℓ.factorial *
      (m - D - ℓ).factorial := by
    positivity
  have hprod :
      (m.choose (ℓ + s) * ℓ ^ s * (m - ℓ - D) ^ (D - s)) *
          ((ℓ + s).factorial * (m - (ℓ + s)).factorial * ℓ.factorial * (m - D - ℓ).factorial) ≤
        ((m - D).choose ℓ * m ^ D) *
          ((ℓ + s).factorial * (m - (ℓ + s)).factorial * ℓ.factorial * (m - D - ℓ).factorial) := by
    calc
      (m.choose (ℓ + s) * ℓ ^ s * (m - ℓ - D) ^ (D - s)) *
          ((ℓ + s).factorial * (m - (ℓ + s)).factorial * ℓ.factorial * (m - D - ℓ).factorial)
        = (m.choose (ℓ + s) * (ℓ + s).factorial * (m - (ℓ + s)).factorial) *
            (ℓ.factorial * ℓ ^ s) * ((m - D - ℓ).factorial * (m - ℓ - D) ^ (D - s)) := by ring
      _ = m.factorial * (ℓ.factorial * ℓ ^ s) *
            ((m - D - ℓ).factorial * (m - ℓ - D) ^ (D - s)) := by rw [h1]
      _ ≤ ((m - D).factorial * m ^ D) * (ℓ + s).factorial * (m - (ℓ + s)).factorial :=
          Nat.mul_le_mul (Nat.mul_le_mul hf1 hf2) hf3
      _ = ((m - D).choose ℓ * ℓ.factorial * (m - D - ℓ).factorial * m ^ D) *
            (ℓ + s).factorial * (m - (ℓ + s)).factorial := by rw [h2]
      _ = ((m - D).choose ℓ * m ^ D) *
            ((ℓ + s).factorial * (m - (ℓ + s)).factorial * ℓ.factorial *
              (m - D - ℓ).factorial) := by ring
  exact Nat.le_of_mul_le_mul_right hprod hpos

end CslibFrontier.Combinatorics
