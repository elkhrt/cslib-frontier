module

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative Chernoff Lower Tail for Independent Finite Samples

This module establishes the multiplicative Chernoff lower-tail concentration inequality for sums
of independent `[0, 1]`-valued random variables over finite product probability mass functions
(`Cslib.Probability.PMF.pi`).

## Main results

* `CslibFrontier.Probability.Concentration.chernoff_lower_tail`: for independent `[0, 1]`-valued
  coordinate functions `X i` with total expectation `μ = ∑ i, ∑ a, (p i a).toReal * X i a` and
  any `δ ≥ 0`, the lower-tail probability satisfies
  `Pr[∑ i, X i (ω i) ≤ (1 - δ) * μ] ≤ Real.exp (-(δ ^ 2 * μ / 2))`.
-/

public section

namespace CslibFrontier.Probability.Concentration

open Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

private theorem exp_neg_le_one_sub_add_half_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have hquad : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    have h := Real.sum_le_exp_of_nonneg ht 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  have hpos : 0 < 1 + t + t ^ 2 / 2 := by positivity
  have hprod : 1 ≤ (1 + t + t ^ 2 / 2) * (1 - t + t ^ 2 / 2) := by
    have h4 : 0 ≤ t ^ 4 := by positivity
    nlinarith [show (1 + t + t ^ 2 / 2) * (1 - t + t ^ 2 / 2) = 1 + t ^ 4 / 4 by ring]
  calc Real.exp (-t)
      = (Real.exp t)⁻¹ := Real.exp_neg t
    _ ≤ (1 + t + t ^ 2 / 2)⁻¹ := inv_anti₀ hpos hquad
    _ ≤ 1 - t + t ^ 2 / 2 := (inv_le_iff_one_le_mul₀' hpos).mpr hprod

private theorem exp_neg_mul_le_linear {t x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-t * x) ≤ 1 - (1 - Real.exp (-t)) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-t))
    (show 0 ≤ 1 - x by linarith) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : x * -t = -t * x := by ring
  rw [harg] at hconv
  linarith

/-- Multiplicative Chernoff lower tail for sums of independent `[0, 1]`-valued random variables
under a finite product distribution `pi p`: for `μ = ∑ i, ∑ a, (p i a).toReal * X i a` and
`δ ≥ 0`, `Pr[∑ i, X i (ω i) ≤ (1 - δ) * μ] ≤ exp (-(δ ^ 2 * μ / 2))`. -/
theorem chernoff_lower_tail {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → ℝ)
    (hX : ∀ i a, X i a ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    let μ := ∑ i, ∑ a : α i, (p i a).toReal * X i a
    ((pi p).toOuterMeasure {ω | ∑ i, X i (ω i) ≤ (1 - δ) * μ}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 2)) := by
  classical
  intro μ
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦
    mul_nonneg ENNReal.toReal_nonneg (hX i a).1
  have hmgf_coord (i : ι) :
      ∑ a : α i, (p i a).toReal * Real.exp (-δ * X i a) ≤
        Real.exp (-(1 - Real.exp (-δ)) * ∑ a : α i, (p i a).toReal * X i a) := by
    calc ∑ a : α i, (p i a).toReal * Real.exp (-δ * X i a)
        ≤ ∑ a : α i, (p i a).toReal * (1 - (1 - Real.exp (-δ)) * X i a) :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (exp_neg_mul_le_linear (hX i a).1 (hX i a).2)
              ENNReal.toReal_nonneg
      _ = 1 - (1 - Real.exp (-δ)) * ∑ a : α i, (p i a).toReal * X i a := by
          simp only [mul_sub, mul_one, mul_left_comm _ (1 - Real.exp (-δ)),
            Finset.sum_sub_distrib, sum_toReal, ← Finset.mul_sum]
      _ ≤ Real.exp (-(1 - Real.exp (-δ)) * ∑ a : α i, (p i a).toReal * X i a) := by
          have h := Real.add_one_le_exp
            (-(1 - Real.exp (-δ)) * ∑ a : α i, (p i a).toReal * X i a)
          linarith
  have hmgf_all :
      ∑ ω : ∀ i, α i, (pi p ω).toReal * Real.exp (-δ * ∑ i, X i (ω i)) ≤
        Real.exp (-(1 - Real.exp (-δ)) * μ) := by
    have hfactor :
        ∑ ω : ∀ i, α i, (pi p ω).toReal * Real.exp (-δ * ∑ i, X i (ω i)) =
          ∏ i : ι, ∑ a : α i, (p i a).toReal * Real.exp (-δ * X i a) := by
      have hterm (ω : ∀ i, α i) :
          (pi p ω).toReal * Real.exp (-δ * ∑ i, X i (ω i)) =
            ∏ i : ι, ((p i (ω i)).toReal * Real.exp (-δ * X i (ω i))) := by
        rw [pi_apply, ENNReal.toReal_prod, Finset.mul_sum, Real.exp_sum,
          Finset.prod_mul_distrib]
      simp_rw [hterm]
      exact (Fintype.prod_sum fun i a ↦ (p i a).toReal * Real.exp (-δ * X i a)).symm
    rw [hfactor]
    calc ∏ i : ι, ∑ a : α i, (p i a).toReal * Real.exp (-δ * X i a)
        ≤ ∏ i : ι, Real.exp (-(1 - Real.exp (-δ)) * ∑ a : α i, (p i a).toReal * X i a) := by
          gcongr with i _
          exact hmgf_coord i
      _ = Real.exp (-(1 - Real.exp (-δ)) * μ) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
  set E : Set (∀ i, α i) := {ω | ∑ i, X i (ω i) ≤ (1 - δ) * μ}
  have hmarkov :
      ((pi p).toOuterMeasure E).toReal * Real.exp (-δ * ((1 - δ) * μ)) ≤
        ∑ ω : ∀ i, α i, (pi p ω).toReal * Real.exp (-δ * ∑ i, X i (ω i)) := by
    rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    split_ifs with hω
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact Real.exp_le_exp.mpr (by nlinarith [Set.mem_ofPred_eq.mp hω])
    · rw [zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have h1 :
      ((pi p).toOuterMeasure E).toReal * Real.exp (-δ * ((1 - δ) * μ)) ≤
        Real.exp (-(1 - Real.exp (-δ)) * μ) :=
    hmarkov.trans hmgf_all
  have h2 :
      ((pi p).toOuterMeasure E).toReal ≤
        Real.exp (-(1 - Real.exp (-δ)) * μ) * Real.exp (δ * ((1 - δ) * μ)) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (δ * ((1 - δ) * μ))).le
    rw [mul_assoc, ← Real.exp_add] at hmul
    simpa using hmul
  rw [← Real.exp_add] at h2
  refine h2.trans (Real.exp_le_exp.mpr ?_)
  have hexp_le : -(1 - Real.exp (-δ)) + δ * (1 - δ) ≤ -(δ ^ 2 / 2) := by
    linarith [exp_neg_le_one_sub_add_half_sq hδ0]
  have hmul_le := mul_le_mul_of_nonneg_right hexp_le hμ_nn
  linarith

end CslibFrontier.Probability.Concentration
