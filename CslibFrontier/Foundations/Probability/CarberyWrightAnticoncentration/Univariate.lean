/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.CarberyWrightAnticoncentration.PrekopaLeindler
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Univariate log-concave anti-concentration for polynomials

For any one-dimensional log-concave probability density `w : ℝ → ℝ` (`IsLogConcaveDensity w`), we
prove:

* **Boundedness and normalization**: `w` is bounded above (`IsLogConcaveDensity.bddAbove_range`),
  so after an affine change of variables we may assume `∀ t, w t ≤ 1` and `1 / 2 ≤ w 0`.
* **Core interval and exponential tail**: any normalized density `w` has a core interval
  `[a, b] ⊆ [-4, 4]` containing `0` with `1 / 2 ≤ b - a ≤ 4`, `1 / 4 ≤ w` on `(a, b)`, and
  exponential decay `w t ≤ (1 / 2) ^ (|t| / 4)` outside `[a, b]`.
* **All polynomial moments are finite**: every polynomial `q : ℝ[X]` is integrable (and has finite
  moments of all orders) under `ν = volume.withDensity (ENNReal.ofReal ∘ w)`.
* **Quantitative Lagrange interpolation bound**: for any measurable set `E ⊆ [u, v]` of positive
  Lebesgue measure and any polynomial `q : ℝ[X]` of degree at most `d` bounded by `ε` on `E`,
  selecting `d + 1` well-separated nodes in `E` yields
  `|q.eval x| ≤ (18 * R / volume.real E) ^ d * ε` whenever `|x - t| ≤ R` for all `t ∈ E`.
* **Univariate log-concave Carbery–Wright inequality**: for `1 ≤ d`, `q.natDegree ≤ d`, and
  `0 ≤ α`,
  `ν.real {t | |q.eval t| ≤ α} * (√(∫ s, q.eval s ^ 2 ∂ν)) ^ (1 / (d : ℝ)) ≤
    carberyWrightConst * d * α ^ (1 / (d : ℝ))`.

## Main definitions

* `ProbabilityTheory.carberyWrightConst`: explicit universal constant for the Carbery–Wright bound.

## Main results

* `ProbabilityTheory.IsLogConcaveDensity.bddAbove_range`: every 1D log-concave density is bounded.
* `ProbabilityTheory.integrable_pow_mul_of_isLogConcaveDensity`: every polynomial moment of a 1D
  log-concave density is finite.
* `ProbabilityTheory.abs_eval_le_of_measurableSet_bound`: quantitative 1D Lagrange interpolation
  (Remez-type) bound.
* `ProbabilityTheory.measureReal_abs_eval_le_mul_rpow_of_isLogConcaveDensity`,
  `ProbabilityTheory.measureReal_abs_eval_le_of_isLogConcaveDensity`: univariate log-concave
  Carbery–Wright anti-concentration inequalities.
-/

public section

open MeasureTheory Real Polynomial Set Filter Finset
open scoped ENNReal NNReal Nat BigOperators Topology

namespace ProbabilityTheory

/-- Explicit universal constant used in the log-concave and Gaussian Carbery–Wright
anti-concentration inequalities. -/
@[expose] def carberyWrightConst : ℝ := 1036800

theorem carberyWrightConst_pos : 0 < carberyWrightConst := by
  unfold carberyWrightConst; norm_num

/-! ### Measure-theoretic helpers on `ℝ` -/

section RealHelpers

private theorem integrable_comp_add_left_iff (f : ℝ → ℝ) (c : ℝ) :
    Integrable (fun x : ℝ => f (c + x)) ↔ Integrable f := by
  have hmp : MeasurePreserving (fun x : ℝ => c + x) volume volume :=
    measurePreserving_add_left volume c
  have hemb : MeasurableEmbedding (fun x : ℝ => c + x) :=
    (Homeomorph.addLeft c).measurableEmbedding
  exact hmp.integrable_comp_emb hemb

private theorem integral_Ioi_add_right (f : ℝ → ℝ) (b : ℝ) :
    ∫ t in Ioi b, f t = ∫ r in Ioi (0 : ℝ), f (r + b) := by
  have hmp : MeasurePreserving (fun r : ℝ => r + b) volume volume :=
    measurePreserving_add_right volume b
  have hemb : MeasurableEmbedding (fun r : ℝ => r + b) :=
    (Homeomorph.addRight b).measurableEmbedding
  have h := hemb.setIntegral_map (μ := volume) f (Ioi b)
  rw [hmp.map_eq] at h
  have hpre : (fun r : ℝ => r + b) ⁻¹' Ioi b = Ioi (0 : ℝ) := by
    ext r; simp
  rw [hpre] at h
  exact h

private theorem integrableOn_Ioi_add_right {f : ℝ → ℝ} {b : ℝ} (hf : IntegrableOn f (Ioi b)) :
    IntegrableOn (fun r : ℝ => f (r + b)) (Ioi (0 : ℝ)) := by
  have hmp : MeasurePreserving (fun r : ℝ => r + b) volume volume :=
    measurePreserving_add_right volume b
  have hemb : MeasurableEmbedding (fun r : ℝ => r + b) :=
    (Homeomorph.addRight b).measurableEmbedding
  have h := (hemb.integrableOn_map_iff (μ := volume) (f := f) (s := Ioi b)).1
    (by rwa [hmp.map_eq])
  have hpre : (fun r : ℝ => r + b) ⁻¹' Ioi b = Ioi (0 : ℝ) := by
    ext r; simp
  rwa [hpre] at h

private theorem integral_Iio_sub (f : ℝ → ℝ) (a : ℝ) :
    ∫ t in Iio a, f t = ∫ r in Ioi (0 : ℝ), f (a - r) := by
  have hmp : MeasurePreserving (fun r : ℝ => a - r) volume volume := by
    have h1 := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h2 := measurePreserving_add_left (volume : Measure ℝ) a
    simpa [Function.comp_def, sub_eq_add_neg] using h2.comp h1
  have hemb : MeasurableEmbedding (fun r : ℝ => a - r) := by
    have hfun : (fun r : ℝ => a - r) = ⇑((Homeomorph.neg ℝ).trans (Homeomorph.addLeft a)) :=
      funext fun r => by simp [sub_eq_add_neg]
    rw [hfun]
    exact ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft a)).measurableEmbedding
  have h := hemb.setIntegral_map (μ := volume) f (Iio a)
  rw [hmp.map_eq] at h
  have hpre : (fun r : ℝ => a - r) ⁻¹' Iio a = Ioi (0 : ℝ) := by
    ext r; simp
  rw [hpre] at h
  exact h

private theorem integrableOn_Iio_sub {f : ℝ → ℝ} {a : ℝ} (hf : IntegrableOn f (Iio a)) :
    IntegrableOn (fun r : ℝ => f (a - r)) (Ioi (0 : ℝ)) := by
  have hmp : MeasurePreserving (fun r : ℝ => a - r) volume volume := by
    have h1 := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h2 := measurePreserving_add_left (volume : Measure ℝ) a
    simpa [Function.comp_def, sub_eq_add_neg] using h2.comp h1
  have hemb : MeasurableEmbedding (fun r : ℝ => a - r) := by
    have hfun : (fun r : ℝ => a - r) = ⇑((Homeomorph.neg ℝ).trans (Homeomorph.addLeft a)) :=
      funext fun r => by simp [sub_eq_add_neg]
    rw [hfun]
    exact ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft a)).measurableEmbedding
  have h := (hemb.integrableOn_map_iff (μ := volume) (f := f) (s := Iio a)).1
    (by rwa [hmp.map_eq])
  have hpre : (fun r : ℝ => a - r) ⁻¹' Iio a = Ioi (0 : ℝ) := by
    ext r; simp
  rwa [hpre] at h

private theorem integrableOn_neg_Iio {f : ℝ → ℝ} {a : ℝ} (hf : IntegrableOn f (Ioi (-a))) :
    IntegrableOn (fun x : ℝ => f (-x)) (Iio a) := by
  have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).measurableEmbedding
  have h := (hemb.integrableOn_map_iff (μ := volume) (f := f) (s := Ioi (-a))).1
    (by rwa [hmp.map_eq])
  have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (-a) = Iio a := by
    ext x; simp
  rwa [hpre] at h

private theorem measureReal_iUnion_le_tsum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (f : ℕ → Set α) (hs : Summable fun n => μ.real (f n)) :
    μ.real (⋃ n, f n) ≤ ∑' n, μ.real (f n) := by
  have h1 : μ (⋃ n, f n) ≤ ∑' n, μ (f n) := measure_iUnion_le f
  have hof : (∑' n, μ (f n)) = ENNReal.ofReal (∑' n, μ.real (f n)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
    congr 1 with n
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ (f n))]
  have h2 : ENNReal.ofReal (μ.real (⋃ n, f n)) ≤ ENNReal.ofReal (∑' n, μ.real (f n)) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _), ← hof]
    exact h1
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ => measureReal_nonneg)).1 h2

end RealHelpers

/-! ### Geometry and exponential decay of 1D log-concave densities -/

section Geometry

/-- A 1D log-concave probability density takes positive values at two distinct points. -/
private theorem exists_lt_pos_of_isLogConcaveDensity {w : ℝ → ℝ} (hw : IsLogConcaveDensity w) :
    ∃ x₁ x₂ : ℝ, x₁ < x₂ ∧ 0 < w x₁ ∧ 0 < w x₂ := by
  set P : Set ℝ := {x | 0 < w x}
  have hP_pos : 0 < volume P := by
    by_contra h0
    have hnull : volume P = 0 := le_antisymm (not_lt.1 h0) bot_le
    have hae : w =ᵐ[volume] 0 := by
      have hmem : ∀ᵐ x ∂volume, x ∉ P := compl_mem_ae_iff.2 (by simpa using hnull)
      filter_upwards [hmem] with x hx
      simp only [P, mem_ofPred_eq, not_lt] at hx
      exact le_antisymm hx (hw.logConcave.nonneg x)
    have hzero : ∫ x, w x = 0 := by
      rw [integral_congr_ae hae]
      exact integral_zero _ _
    linarith [hw.integral_eq_one]
  have hP_ne : P.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.1 hempty, measure_empty] at hP_pos
    exact lt_irrefl 0 hP_pos
  obtain ⟨x₁, hx₁⟩ := hP_ne
  have hP_not_sub : ¬ P ⊆ {x₁} := by
    intro hsub
    have hle := measure_mono hsub (μ := volume)
    rw [volume_singleton] at hle
    exact not_lt_of_ge hle hP_pos
  obtain ⟨x₂, hx₂, hne⟩ := Set.not_subset.1 hP_not_sub
  rw [mem_singleton_iff] at hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨x₂, x₁, hlt, hx₂, hx₁⟩
  · exact ⟨x₁, x₂, hgt, hx₁, hx₂⟩

/-- Every one-dimensional log-concave probability density is bounded above. -/
theorem IsLogConcaveDensity.bddAbove_range {w : ℝ → ℝ} (hw : IsLogConcaveDensity w) :
    BddAbove (range w) := by
  obtain ⟨x₁, x₂, hlt, hw₁, hw₂⟩ := exists_lt_pos_of_isLogConcaveDensity hw
  set c := min (w x₁) (w x₂)
  have hc : 0 < c := lt_min hw₁ hw₂
  have hlen : 0 < x₂ - x₁ := sub_pos.2 hlt
  refine ⟨max c (16 / (c * (x₂ - x₁) ^ 2)), ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hxc : w x ≤ c
  · exact hxc.trans (le_max_left _ _)
  push Not at hxc
  refine le_trans ?_ (le_max_right c _)
  have hbound : ∀ y : ℝ, c ≤ w y → (x₂ - x₁) / 2 ≤ |y - x| →
      w x ≤ 16 / (c * (x₂ - x₁) ^ 2) := by
    intro y hwy hdist
    have hdist_pos : 0 < |y - x| := lt_of_lt_of_le (by positivity) hdist
    set lo := min x ((x + y) / 2)
    set hi := max x ((x + y) / 2)
    have hwidth : hi - lo = |y - x| / 2 := by
      simp only [lo, hi]
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
        ring
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
        ring
    have hlow : ∀ t ∈ Icc lo hi, √(w x * c) ≤ w t := by
      intro t ht
      have hne : y - x ≠ 0 := by
        intro hz; rw [hz, abs_zero] at hdist_pos; exact lt_irrefl 0 hdist_pos
      set s := (t - x) / (y - x)
      have hs0 : 0 ≤ s := by
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have hlo' : lo = (x + y) / 2 := min_eq_right (by linarith)
          have hhi' : hi = x := max_eq_left (by linarith)
          rw [hlo', hhi'] at ht
          exact div_nonneg_of_nonpos (by linarith [ht.2]) (by linarith)
        · have hlo' : lo = x := min_eq_left (by linarith)
          have hhi' : hi = (x + y) / 2 := max_eq_right (by linarith)
          rw [hlo', hhi'] at ht
          exact div_nonneg (by linarith [ht.1]) (by linarith)
      have hs12 : s ≤ 1 / 2 := by
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have hlo' : lo = (x + y) / 2 := min_eq_right (by linarith)
          have hhi' : hi = x := max_eq_left (by linarith)
          rw [hlo', hhi'] at ht
          rw [div_le_iff_of_neg hlt']
          linarith [ht.1]
        · have hlo' : lo = x := min_eq_left (by linarith)
          have hhi' : hi = (x + y) / 2 := max_eq_right (by linarith)
          rw [hlo', hhi'] at ht
          rw [div_le_iff₀ hgt']
          linarith [ht.2]
      have ht_eq : (1 - s) * x + s * y = t := by
        dsimp only [s]
        field_simp
        ring
      have hlc := hw.logConcave.le (x := x) (y := y) (a := 1 - s) (b := s)
        (by linarith) hs0 (by ring)
      simp only [smul_eq_mul, ht_eq] at hlc
      have hwx_pos : 0 < w x := hc.trans hxc
      calc √(w x * c) = w x ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.mul_rpow hwx_pos.le hc.le]
        _ = w x ^ (1 / 2 : ℝ) * (c ^ (1 / 2 - s) * c ^ s) := by
            rw [← Real.rpow_add hc]; ring_nf
        _ ≤ w x ^ (1 / 2 : ℝ) * (w x ^ (1 / 2 - s) * w y ^ s) := by
            have h1 : c ^ (1 / 2 - s) ≤ w x ^ (1 / 2 - s) :=
              Real.rpow_le_rpow hc.le hxc.le (by linarith)
            have h2 : c ^ s ≤ w y ^ s := Real.rpow_le_rpow hc.le hwy hs0
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul h1 h2 (Real.rpow_nonneg hc.le s) (Real.rpow_nonneg hwx_pos.le _))
              (Real.rpow_nonneg hwx_pos.le _)
        _ = w x ^ (1 - s) * w y ^ s := by
            rw [← mul_assoc, ← Real.rpow_add hwx_pos]; ring_nf
        _ ≤ w t := hlc
    have hint_le : ∫ t in Icc lo hi, √(w x * c) ≤ 1 := by
      calc ∫ t in Icc lo hi, √(w x * c)
          ≤ ∫ t in Icc lo hi, w t :=
            setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
              hw.integrable.integrableOn measurableSet_Icc hlow
        _ ≤ ∫ t, w t :=
            setIntegral_le_integral hw.integrable (Eventually.of_forall hw.logConcave.nonneg)
        _ = 1 := hw.integral_eq_one
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le min_le_max, hwidth] at hint_le
    have hmul : (x₂ - x₁) / 4 * √(w x * c) ≤ 1 := by
      have h1 : (x₂ - x₁) / 4 ≤ |y - x| / 2 := by linarith
      exact (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans hint_le
    have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hmul 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hc.trans hxc).le hc.le), one_pow] at hsq
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rcases le_total x ((x₁ + x₂) / 2) with hleft | hright
  · exact hbound x₂ (min_le_right _ _) (by rw [abs_of_nonneg (by linarith)]; linarith)
  · exact hbound x₁ (min_le_left _ _) (by rw [abs_of_nonpos (by linarith)]; linarith)

/-- The supremum of a 1D log-concave probability density is strictly positive. -/
theorem IsLogConcaveDensity.sSup_range_pos {w : ℝ → ℝ} (hw : IsLogConcaveDensity w) :
    0 < sSup (range w) := by
  obtain ⟨x₁, _, _, hw₁, _⟩ := exists_lt_pos_of_isLogConcaveDensity hw
  exact hw₁.trans_le (le_csSup hw.bddAbove_range (mem_range_self x₁))

/-- Rescaling `w` by `u ↦ w (t₀ + u / M) / M` preserves `IsLogConcaveDensity`. -/
theorem IsLogConcaveDensity.rescale {w : ℝ → ℝ} (hw : IsLogConcaveDensity w) (t₀ : ℝ)
    {M : ℝ} (hM : 0 < M) :
    IsLogConcaveDensity (fun u : ℝ => w (t₀ + u / M) / M) where
  measurable :=
    (hw.measurable.comp (measurable_const.add (measurable_id.div_const M))).div_const M
  logConcave := by
    have hlin : IsLogConcave (fun u : ℝ => w (t₀ + (M⁻¹ • u))) :=
      hw.logConcave.comp_add_linearMap t₀ (M⁻¹ • LinearMap.id)
    simpa only [smul_eq_mul, inv_mul_eq_div] using hlin.div_const hM.le
  integral_eq_one := by
    have hsub : ∫ u : ℝ, w (t₀ + u / M) = M * ∫ t : ℝ, w t := by
      have h1 : (fun u : ℝ => w (t₀ + u / M)) = fun u => (fun s => w (t₀ + s)) (M⁻¹ * u) := by
        funext u; simp [div_eq_inv_mul]
      rw [h1, Measure.integral_comp_mul_left (fun s => w (t₀ + s)) M⁻¹,
        integral_add_left_eq_self w t₀, inv_inv, abs_of_pos hM, smul_eq_mul]
    rw [integral_div, hsub, hw.integral_eq_one, mul_one, div_self hM.ne']

/-- Core interval and exponential tail of a normalized 1D log-concave density (`w ≤ 1`,
`1 / 2 ≤ w 0`): there exist `a ≤ 0 ≤ b` with `1 / 2 ≤ b - a ≤ 4` such that `w t ≤ (1 / 2) ^ (t / 4)`
for `t > b` and `w t ≤ (1 / 2) ^ (-t / 4)` for `t < a`. -/
private theorem exists_core_interval_of_normalized {w : ℝ → ℝ} (hw : IsLogConcaveDensity w)
    (hw1 : ∀ t, w t ≤ 1) (hw0 : 1 / 2 ≤ w 0) :
    ∃ a b : ℝ, -4 ≤ a ∧ a ≤ 0 ∧ 0 ≤ b ∧ b ≤ 4 ∧ 1 / 2 ≤ b - a ∧
      (∀ t > b, w t ≤ (1 / 2 : ℝ) ^ (t / 4)) ∧
      (∀ t < a, w t ≤ (1 / 2 : ℝ) ^ (-t / 4)) := by
  set S : Set ℝ := {t | 1 / 4 ≤ w t}
  have h0S : (0 : ℝ) ∈ S := by
    change 1 / 4 ≤ w 0; linarith
  have hS_conv : Convex ℝ S := by
    intro x hx y hy u v hu hv huv
    change 1 / 4 ≤ w (u • x + v • y)
    have hwx0 : 0 ≤ w x := hw.logConcave.nonneg x
    calc (1 / 4 : ℝ) = (1 / 4 : ℝ) ^ u * (1 / 4 : ℝ) ^ v := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 4), huv, Real.rpow_one]
      _ ≤ w x ^ u * w y ^ v :=
          mul_le_mul (Real.rpow_le_rpow (by norm_num) hx hu)
            (Real.rpow_le_rpow (by norm_num) hy hv)
            (Real.rpow_nonneg (by norm_num) v) (Real.rpow_nonneg hwx0 u)
      _ ≤ w (u • x + v • y) := hw.logConcave.le hu hv huv
  have hS_sub : S ⊆ Icc (-4) 4 := by
    intro t ht
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hI : Icc t 0 ⊆ S := by
        intro s hs
        have hseg : s ∈ segment ℝ t 0 := by
          rw [segment_eq_Icc (by linarith)]
          exact hs
        exact hS_conv.segment_subset ht h0S hseg
      have hint : (1 / 4 : ℝ) * (-t) ≤ 1 := by
        calc (1 / 4 : ℝ) * (-t) = ∫ _ in Icc t 0, (1 / 4 : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
              ring
          _ ≤ ∫ s in Icc t 0, w s :=
              setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
                hw.integrable.integrableOn measurableSet_Icc fun s hs => hI hs
          _ ≤ ∫ s, w s :=
              setIntegral_le_integral hw.integrable (Eventually.of_forall hw.logConcave.nonneg)
          _ = 1 := hw.integral_eq_one
      linarith
    · by_contra hgt
      push Not at hgt
      have hI : Icc 0 t ⊆ S := by
        intro s hs
        have hseg : s ∈ segment ℝ 0 t := by
          rw [segment_eq_Icc (by linarith)]
          exact hs
        exact hS_conv.segment_subset h0S ht hseg
      have hint : (1 / 4 : ℝ) * t ≤ 1 := by
        calc (1 / 4 : ℝ) * t = ∫ _ in Icc 0 t, (1 / 4 : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
              ring
          _ ≤ ∫ s in Icc 0 t, w s :=
              setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
                hw.integrable.integrableOn measurableSet_Icc fun s hs => hI hs
          _ ≤ ∫ s, w s :=
              setIntegral_le_integral hw.integrable (Eventually.of_forall hw.logConcave.nonneg)
          _ = 1 := hw.integral_eq_one
      linarith
  have hSbddA : BddAbove S := ⟨4, fun _ ht => (hS_sub ht).2⟩
  have hSbddB : BddBelow S := ⟨-4, fun _ ht => (hS_sub ht).1⟩
  set a := sInf S
  set b := sSup S
  have ha_ge : -4 ≤ a := le_csInf ⟨0, h0S⟩ fun _ ht => (hS_sub ht).1
  have ha_le : a ≤ 0 := csInf_le hSbddB h0S
  have hb_ge : 0 ≤ b := le_csSup hSbddA h0S
  have hb_le : b ≤ 4 := csSup_le ⟨0, h0S⟩ fun _ ht => (hS_sub ht).2
  have htail_pos_y : ∀ x y : ℝ, b < y → y < x → w x ≤ (1 / 2 : ℝ) ^ (x / y) := by
    intro x y hby hyx
    have hy_pos : 0 < y := hb_ge.trans_lt hby
    have hx_pos : 0 < x := hy_pos.trans hyx
    have hwy : w y < 1 / 4 := by
      by_contra hge
      push Not at hge
      exact not_le_of_gt hby (le_csSup hSbddA hge)
    set lam := y / x
    have hlam0 : 0 < lam := div_pos hy_pos hx_pos
    have hlam1 : lam < 1 := (div_lt_one hx_pos).2 hyx
    have hcomb : lam * x + (1 - lam) * 0 = y := by
      dsimp only [lam]
      rw [mul_zero, add_zero, div_mul_cancel₀ y hx_pos.ne']
    have hlc := hw.logConcave.le (x := x) (y := 0) (a := lam) (b := 1 - lam)
      hlam0.le (by linarith) (by ring)
    simp only [smul_eq_mul, hcomb] at hlc
    have hw0_pow : (1 / 2 : ℝ) ≤ w 0 ^ (1 - lam) := by
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2 : ℝ) ^ (1 - lam) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ ≤ w 0 ^ (1 - lam) := Real.rpow_le_rpow (by norm_num) hw0 (by linarith)
    have hstep : w x ^ lam * (1 / 2 : ℝ) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hw0_pow (Real.rpow_nonneg (hw.logConcave.nonneg x) lam)).trans
        (hlc.trans hwy.le)
    have hpow_le : w x ^ lam ≤ 1 / 2 := by linarith
    calc w x = (w x ^ lam) ^ lam⁻¹ := by
          rw [← Real.rpow_mul (hw.logConcave.nonneg x), mul_inv_cancel₀ hlam0.ne', Real.rpow_one]
      _ ≤ (1 / 2 : ℝ) ^ lam⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg (hw.logConcave.nonneg x) lam) hpow_le
            (inv_nonneg.2 hlam0.le)
      _ = (1 / 2 : ℝ) ^ (x / y) := by simp [lam, inv_div]
  have htail_pos : ∀ x > b, (b = 0 → w x = 0) ∧ (0 < b → w x ≤ (1 / 2 : ℝ) ^ (x / b)) := by
    intro x hbx
    refine ⟨fun hb0 => ?_, fun hbpos => ?_⟩
    · have hx_pos : 0 < x := by linarith
      refine le_antisymm ?_ (hw.logConcave.nonneg x)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have hbase : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2 : ℝ)
        refine hbase.congr fun n => ?_
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_natCast, Real.rpow_one]
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
      set y := x / ((n : ℝ) + 2)
      have hy_pos : 0 < y := div_pos hx_pos (by positivity)
      have hy_lt : y < x := by
        dsimp only [y]
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      have hle := htail_pos_y x y (by linarith) hy_lt
      have hxy : x / y = (n : ℝ) + 2 := by
        dsimp only [y]; field_simp
      rw [hxy] at hle
      exact hle.trans ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by linarith : (n : ℝ) + 1 ≤ (n : ℝ) + 2)).trans hn.le)
    · have hcont : ContinuousAt (fun y : ℝ => (1 / 2 : ℝ) ^ (x / y)) b :=
        ContinuousAt.rpow continuousAt_const (continuousAt_const.div continuousAt_id hbpos.ne')
          (Or.inl (by norm_num))
      have hev : ∀ᶠ y in 𝓝[>] b, w x ≤ (1 / 2 : ℝ) ^ (x / y) := by
        filter_upwards [Ioo_mem_nhdsGT hbx] with y hy
        exact htail_pos_y x y hy.1 hy.2
      exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
  have htail_neg_y : ∀ x y : ℝ, x < y → y < a → w x ≤ (1 / 2 : ℝ) ^ ((-x) / (-y)) := by
    intro x y hxy hya
    have hy_pos : 0 < -y := by linarith
    have hx_pos : 0 < -x := by linarith
    have hwy : w y < 1 / 4 := by
      by_contra hge
      push Not at hge
      exact not_le_of_gt hya (csInf_le hSbddB hge)
    set lam := (-y) / (-x)
    have hlam0 : 0 < lam := div_pos hy_pos hx_pos
    have hlam1 : lam < 1 := (div_lt_one hx_pos).2 (by linarith)
    have hcomb : lam * x + (1 - lam) * 0 = y := by
      dsimp only [lam]
      have hxne : x ≠ 0 := by linarith
      rw [mul_zero, add_zero, neg_div_neg_eq, div_mul_cancel₀ y hxne]
    have hlc := hw.logConcave.le (x := x) (y := 0) (a := lam) (b := 1 - lam)
      hlam0.le (by linarith) (by ring)
    simp only [smul_eq_mul, hcomb] at hlc
    have hw0_pow : (1 / 2 : ℝ) ≤ w 0 ^ (1 - lam) := by
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2 : ℝ) ^ (1 - lam) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ ≤ w 0 ^ (1 - lam) := Real.rpow_le_rpow (by norm_num) hw0 (by linarith)
    have hstep : w x ^ lam * (1 / 2 : ℝ) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hw0_pow (Real.rpow_nonneg (hw.logConcave.nonneg x) lam)).trans
        (hlc.trans hwy.le)
    have hpow_le : w x ^ lam ≤ 1 / 2 := by linarith
    calc w x = (w x ^ lam) ^ lam⁻¹ := by
          rw [← Real.rpow_mul (hw.logConcave.nonneg x), mul_inv_cancel₀ hlam0.ne', Real.rpow_one]
      _ ≤ (1 / 2 : ℝ) ^ lam⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg (hw.logConcave.nonneg x) lam) hpow_le
            (inv_nonneg.2 hlam0.le)
      _ = (1 / 2 : ℝ) ^ ((-x) / (-y)) := by simp [lam, inv_div]
  have htail_neg : ∀ x < a, (a = 0 → w x = 0) ∧ (a < 0 → w x ≤ (1 / 2 : ℝ) ^ ((-x) / (-a))) := by
    intro x hxa
    refine ⟨fun ha0 => ?_, fun haneg => ?_⟩
    · have hx_neg : x < 0 := by linarith
      refine le_antisymm ?_ (hw.logConcave.nonneg x)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have hbase : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2 : ℝ)
        refine hbase.congr fun n => ?_
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_natCast, Real.rpow_one]
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
      set y := x / ((n : ℝ) + 2)
      have hy_neg : y < 0 := div_neg_of_neg_of_pos hx_neg (by positivity)
      have hxy : x < y := by
        dsimp only [y]
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      have hle := htail_neg_y x y hxy (by linarith)
      have hratio : (-x) / (-y) = (n : ℝ) + 2 := by
        dsimp only [y]; field_simp [hx_neg.ne]
      rw [hratio] at hle
      exact hle.trans ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by linarith : (n : ℝ) + 1 ≤ (n : ℝ) + 2)).trans hn.le)
    · have hcont : ContinuousAt (fun y : ℝ => (1 / 2 : ℝ) ^ ((-x) / (-y))) a :=
        ContinuousAt.rpow continuousAt_const
          (continuousAt_const.div continuousAt_id.neg (neg_ne_zero.2 haneg.ne))
          (Or.inl (by norm_num))
      have hev : ∀ᶠ y in 𝓝[<] a, w x ≤ (1 / 2 : ℝ) ^ ((-x) / (-y)) := by
        filter_upwards [Ioo_mem_nhdsLT hxa] with y hy
        exact htail_neg_y x y hy.1 hy.2
      exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hint_right : ∫ x in Ioi b, w x ≤ b / (2 * Real.log 2) := by
    rcases hb_ge.eq_or_lt with hb0 | hbpos
    · have hzero : ∫ x in Ioi b, w x = 0 := by
        calc ∫ x in Ioi b, w x = ∫ _ in Ioi b, (0 : ℝ) :=
              setIntegral_congr_fun measurableSet_Ioi fun x hx => (htail_pos x hx).1 hb0.symm
          _ = 0 := integral_zero _ _
      rw [hzero, ← hb0, zero_div]
    · set c := Real.log 2 / b
      have hc : 0 < c := div_pos hlog2_pos hbpos
      have hdom : ∀ x ∈ Ioi b, w x ≤ exp (-c * x) := by
        intro x hx
        have h1 := (htail_pos x hx).2 hbpos
        have h2 : (1 / 2 : ℝ) ^ (x / b) = exp (-c * x) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
          congr 1; dsimp only [c]; ring
        rwa [h2] at h1
      have hexp_int : ∫ x in Ioi b, exp (-c * x) = -exp (-c * b) / (-c) :=
        integral_exp_mul_Ioi (neg_lt_zero.2 hc) b
      have hexp_val : -exp (-c * b) / (-c) = b / (2 * Real.log 2) := by
        have hcb : -c * b = -Real.log 2 := by dsimp only [c]; field_simp
        rw [hcb, neg_div_neg_eq, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
        dsimp only [c]; field_simp
      calc ∫ x in Ioi b, w x
          ≤ ∫ x in Ioi b, exp (-c * x) :=
            setIntegral_mono_on hw.integrable.integrableOn
              (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) b) measurableSet_Ioi hdom
        _ = b / (2 * Real.log 2) := hexp_int.trans hexp_val
  have hint_left : ∫ x in Iio a, w x ≤ (-a) / (2 * Real.log 2) := by
    rcases ha_le.eq_or_lt with ha0 | haneg
    · have hzero : ∫ x in Iio a, w x = 0 := by
        calc ∫ x in Iio a, w x = ∫ _ in Iio a, (0 : ℝ) :=
              setIntegral_congr_fun measurableSet_Iio fun x hx => (htail_neg x hx).1 ha0
          _ = 0 := integral_zero _ _
      rw [hzero, ha0, neg_zero, zero_div]
    · set c := Real.log 2 / (-a)
      have hc : 0 < c := div_pos hlog2_pos (neg_pos.2 haneg)
      have hdom : ∀ x ∈ Iio a, w x ≤ exp (c * x) := by
        intro x hx
        have h1 := (htail_neg x hx).2 haneg
        have h2 : (1 / 2 : ℝ) ^ ((-x) / (-a)) = exp (c * x) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
          congr 1; dsimp only [c]; ring
        rwa [h2] at h1
      have hint_e : IntegrableOn (fun x : ℝ => exp (c * x)) (Iio a) := by
        have h1 := integrableOn_neg_Iio (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) (-a))
        simpa [mul_neg] using h1
      have hexp_val : ∫ x in Iio a, exp (c * x) = (-a) / (2 * Real.log 2) := by
        rw [Measure.restrict_congr_set Iio_ae_eq_Iic, integral_exp_mul_Iic hc a]
        have hca : c * a = -Real.log 2 := by
          dsimp only [c]; field_simp [haneg.ne]
        rw [hca, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
        dsimp only [c]; field_simp
      calc ∫ x in Iio a, w x
          ≤ ∫ x in Iio a, exp (c * x) :=
            setIntegral_mono_on hw.integrable.integrableOn hint_e measurableSet_Iio hdom
        _ = (-a) / (2 * Real.log 2) := hexp_val
  have hint_mid : ∫ x in Icc a b, w x ≤ b - a := by
    calc ∫ x in Icc a b, w x
        ≤ ∫ _ in Icc a b, (1 : ℝ) :=
          setIntegral_mono_on hw.integrable.integrableOn
            (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc fun x _ => hw1 x
      _ = b - a := by
          rw [setIntegral_const, smul_eq_mul, mul_one,
            Real.volume_real_Icc_of_le (ha_le.trans hb_ge)]
  have hsplit : ∫ x, w x = (∫ x in Iio a, w x) + (∫ x in Icc a b, w x) + ∫ x in Ioi b, w x := by
    have hunion1 : Iic b = Iio a ∪ Icc a b := (Iio_union_Icc_eq_Iic (ha_le.trans hb_ge)).symm
    have hdisj1 : Disjoint (Iio a) (Icc a b) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h2.1 h1
    have hunion2 : (univ : Set ℝ) = Iic b ∪ Ioi b := Iic_union_Ioi.symm
    have hdisj2 : Disjoint (Iic b) (Ioi b) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h1 h2
    rw [← setIntegral_univ, hunion2, setIntegral_union hdisj2 measurableSet_Ioi
      hw.integrable.integrableOn hw.integrable.integrableOn,
      hunion1, setIntegral_union hdisj1 measurableSet_Icc
      hw.integrable.integrableOn hw.integrable.integrableOn]
  have hba_ge : 1 / 2 ≤ b - a := by
    have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hsum : 1 ≤ (b - a) * (1 + 1 / (2 * Real.log 2)) := by
      have h1 : 1 ≤ (-a) / (2 * Real.log 2) + (b - a) + b / (2 * Real.log 2) := by
        linarith [hw.integral_eq_one, hsplit, hint_left, hint_mid, hint_right]
      have h2 : (-a) / (2 * Real.log 2) + (b - a) + b / (2 * Real.log 2) =
          (b - a) * (1 + 1 / (2 * Real.log 2)) := by ring
      linarith
    have hfac : 1 + 1 / (2 * Real.log 2) ≤ 2 := by
      have : 1 / (2 * Real.log 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have hba0 : 0 ≤ b - a := by linarith
    nlinarith
  refine ⟨a, b, ha_ge, ha_le, hb_ge, hb_le, hba_ge, fun t ht => ?_, fun t ht => ?_⟩
  · rcases hb_ge.eq_or_lt with hb0 | hbpos
    · rw [(htail_pos t ht).1 hb0.symm]; positivity
    · exact ((htail_pos t ht).2 hbpos).trans
        (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          (div_le_div_of_nonneg_left (hb_ge.trans_lt ht).le hbpos hb_le))
  · rcases ha_le.eq_or_lt with ha0 | haneg
    · rw [(htail_neg t ht).1 ha0]; positivity
    · exact ((htail_neg t ht).2 haneg).trans
        (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          (div_le_div_of_nonneg_left (neg_pos.2 (ht.trans_le ha_le)).le (neg_pos.2 haneg)
            (by linarith)))

/-- Exact Gamma evaluation: for `c > 0` and `n : ℕ`,
`∫ r in Ioi 0, r ^ n * exp (-c * r) = (n ! : ℝ) / c ^ (n + 1)`. -/
private theorem integral_pow_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ n * exp (-c * r) = (n ! : ℝ) / c ^ (n + 1) := by
  have hGamma : ∫ u in Ioi (0 : ℝ), u ^ n * exp (-u) = (n ! : ℝ) := by
    have h := Real.Gamma_eq_integral (s := (n : ℝ) + 1) (by positivity)
    rw [Real.Gamma_nat_eq_factorial n, add_sub_cancel_right] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [Real.rpow_natCast, mul_comm]
  have hscale :
      ∫ r in Ioi (0 : ℝ), r ^ n * exp (-c * r) =
        c⁻¹ * ∫ u in Ioi (0 : ℝ), (c⁻¹ * u) ^ n * exp (-u) := by
    have h1 := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u => (c⁻¹ * u) ^ n * exp (-u)) (0 : ℝ) hc
    simp only [mul_zero, smul_eq_mul] at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [inv_mul_cancel_left₀ hc.ne', neg_mul]
  rw [hscale]
  have hpull : ∫ u in Ioi (0 : ℝ), (c⁻¹ * u) ^ n * exp (-u) =
      c⁻¹ ^ n * ∫ u in Ioi (0 : ℝ), u ^ n * exp (-u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [mul_pow, mul_assoc]
  rw [hpull, hGamma, inv_pow]
  field_simp [hc.ne']
  ring

/-- Integrability of `r ^ n * exp (-c * r)` on `Ioi 0` for `c > 0`. -/
private theorem integrableOn_pow_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * exp (-c * r)) (Ioi 0) := by
  have hdom : IntegrableOn (fun r : ℝ => (n ! : ℝ) * (2 / c) ^ n * exp (-(c / 2) * r)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(c / 2) < 0) 0).const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hr.le n) (exp_pos _).le)]
  have h1 : (c / 2 * r) ^ n / (n ! : ℝ) ≤ exp (c / 2 * r) :=
    Real.pow_div_factorial_le_exp (c / 2 * r) (mul_nonneg (by positivity) hr.le) n
  have h2 : r ^ n ≤ (n ! : ℝ) * (2 / c) ^ n * exp (c / 2 * r) := by
    rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos n))] at h1
    have hmul : (c / 2 * r) ^ n * (2 / c) ^ n = r ^ n := by
      rw [← mul_pow]; congr 1; field_simp
    calc r ^ n = (c / 2 * r) ^ n * (2 / c) ^ n := hmul.symm
      _ ≤ (exp (c / 2 * r) * (n ! : ℝ)) * (2 / c) ^ n :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (n ! : ℝ) * (2 / c) ^ n * exp (c / 2 * r) := by ring
  calc r ^ n * exp (-c * r)
      ≤ ((n ! : ℝ) * (2 / c) ^ n * exp (c / 2 * r)) * exp (-c * r) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = (n ! : ℝ) * (2 / c) ^ n * exp (-(c / 2) * r) := by
        rw [mul_assoc, ← exp_add]; congr 2; ring

/-- Every power `|t| ^ n` is integrable against a 1D log-concave probability density. -/
theorem integrable_abs_pow_mul_of_isLogConcaveDensity {w : ℝ → ℝ} (hw : IsLogConcaveDensity w)
    (n : ℕ) : Integrable (fun t : ℝ => |t| ^ n * w t) := by
  set M := sSup (range w)
  have hM : 0 < M := hw.sSup_range_pos
  have hlt : M / 2 < M := half_lt_self hM
  obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := exists_lt_of_lt_csSup (range_nonempty w) hlt
  set w' := fun u : ℝ => w (t₀ + u / M) / M
  have hw' : IsLogConcaveDensity w' := hw.rescale t₀ hM
  have hw'1 : ∀ u, w' u ≤ 1 := fun u =>
    (div_le_one hM).2 (le_csSup hw.bddAbove_range (mem_range_self _))
  have hw'0 : 1 / 2 ≤ w' 0 := by
    dsimp only [w']
    rw [zero_div, add_zero, le_div_iff₀ hM]
    linarith
  obtain ⟨a, b, ha4, ha0, hb0, hb4, _, htr, htl⟩ :=
    exists_core_interval_of_normalized hw' hw'1 hw'0
  set c := Real.log 2 / 4
  have hc : 0 < c := by positivity
  have hint_norm : ∀ m : ℕ, Integrable (fun u : ℝ => |u| ^ m * w' u) := fun m => by
    have hdom_r : IntegrableOn (fun u : ℝ => |u| ^ m * w' u) (Ioi b) := by
      refine ((integrableOn_pow_mul_exp_neg_mul_Ioi hc m).mono_set
        (Ioi_subset_Ioi hb0)).mono' ((by fun_prop : Measurable fun u : ℝ => |u| ^ m).mul
          hw'.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 ≤ u := hb0.trans hu.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg u) m)
        (hw'.logConcave.nonneg u)), abs_of_nonneg hu_pos]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu_pos m)
      have h1 := htr u hu
      have h2 : (1 / 2 : ℝ) ^ (u / 4) = exp (-c * u) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
        congr 1; dsimp only [c]; ring
      rwa [h2] at h1
    have hdom_l : IntegrableOn (fun u : ℝ => |u| ^ m * w' u) (Iio a) := by
      have hbase : IntegrableOn (fun u : ℝ => (-u) ^ m * exp (c * u)) (Iio a) := by
        have h1 := integrableOn_neg_Iio
          ((integrableOn_pow_mul_exp_neg_mul_Ioi hc m).mono_set
            (Ioi_subset_Ioi (neg_nonneg.2 ha0)))
        simpa [mul_neg] using h1
      refine hbase.mono' ((by fun_prop : Measurable fun u : ℝ => |u| ^ m).mul
          hw'.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with u hu
      have hu_neg : u ≤ 0 := hu.le.trans ha0
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg u) m)
        (hw'.logConcave.nonneg u)), abs_of_nonpos hu_neg]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (neg_nonneg.2 hu_neg) m)
      have h1 := htl u hu
      have h2 : (1 / 2 : ℝ) ^ (-u / 4) = exp (c * u) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
        congr 1; dsimp only [c]; ring
      rwa [h2] at h1
    have hdom_m : IntegrableOn (fun u : ℝ => |u| ^ m * w' u) (Icc a b) := by
      refine (integrableOn_const (C := (4 : ℝ) ^ m) (by simp [Real.volume_Icc])).mono'
        ((by fun_prop : Measurable fun u : ℝ => |u| ^ m).mul
          hw'.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg u) m)
        (hw'.logConcave.nonneg u))]
      have habs : |u| ≤ 4 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
      calc |u| ^ m * w' u ≤ |u| ^ m * 1 :=
            mul_le_mul_of_nonneg_left (hw'1 u) (pow_nonneg (abs_nonneg u) m)
        _ ≤ 4 ^ m := by rw [mul_one]; exact pow_le_pow_left₀ (abs_nonneg u) habs m
    have hfull : IntegrableOn (fun u : ℝ => |u| ^ m * w' u) univ := by
      rw [show (univ : Set ℝ) = (Iio a ∪ Icc a b) ∪ Ioi b by
        rw [Iio_union_Icc_eq_Iic (ha0.trans hb0), Iic_union_Ioi]]
      exact (hdom_l.union hdom_m).union hdom_r
    exact integrableOn_univ.1 hfull
  have hcomp : Integrable (fun u : ℝ => |t₀ + u / M| ^ n * w' u) := by
    have hdom : Integrable (fun u : ℝ =>
        (2 : ℝ) ^ n * |t₀| ^ n * w' u + (2 / M) ^ n * (|u| ^ n * w' u)) :=
      (hw'.integrable.const_mul _).add ((hint_norm n).const_mul _)
    refine hdom.mono'
      (((by fun_prop : Measurable fun u : ℝ => |t₀ + u / M| ^ n).mul
        hw'.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) n)
      (hw'.logConcave.nonneg u))]
    have htri : |t₀ + u / M| ^ n ≤ (2 : ℝ) ^ n * |t₀| ^ n + (2 / M) ^ n * |u| ^ n := by
      have h1 : |t₀ + u / M| ≤ 2 * max |t₀| (|u| / M) := by
        calc |t₀ + u / M| ≤ |t₀| + |u / M| := abs_add_le _ _
          _ = |t₀| + |u| / M := by rw [abs_div, abs_of_pos hM]
          _ ≤ max |t₀| (|u| / M) + max |t₀| (|u| / M) :=
              add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max |t₀| (|u| / M) := by ring
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 n
      rw [mul_pow] at h2
      rcases le_total |t₀| (|u| / M) with hle | hge
      · rw [max_eq_right hle, div_pow] at h2
        have h3 : (2 : ℝ) ^ n * (|u| ^ n / M ^ n) = (2 / M) ^ n * |u| ^ n := by
          rw [div_pow]; ring
        linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
          (pow_nonneg (abs_nonneg t₀) n)]
      · rw [max_eq_left hge] at h2
        linarith [mul_nonneg (pow_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM.le) n)
          (pow_nonneg (abs_nonneg u) n)]
    calc |t₀ + u / M| ^ n * w' u
        ≤ ((2 : ℝ) ^ n * |t₀| ^ n + (2 / M) ^ n * |u| ^ n) * w' u :=
          mul_le_mul_of_nonneg_right htri (hw'.logConcave.nonneg u)
      _ = (2 : ℝ) ^ n * |t₀| ^ n * w' u + (2 / M) ^ n * (|u| ^ n * w' u) := by ring
  have hmulM : Integrable (fun u : ℝ => |t₀ + u / M| ^ n * w (t₀ + u / M)) := by
    have h := hcomp.const_mul M
    refine h.congr (Eventually.of_forall fun u => ?_)
    dsimp only [w']
    field_simp
  have h1 : Integrable (fun s : ℝ => |t₀ + s| ^ n * w (t₀ + s)) :=
    (integrable_comp_mul_left_iff (fun s : ℝ => |t₀ + s| ^ n * w (t₀ + s))
      (inv_ne_zero hM.ne')).1 (by simpa only [div_eq_inv_mul] using hmulM)
  exact (integrable_comp_add_left_iff (fun t : ℝ => |t| ^ n * w t) t₀).1 h1

/-- Every power `t ^ n` is integrable against a 1D log-concave probability density. -/
theorem integrable_pow_mul_of_isLogConcaveDensity {w : ℝ → ℝ} (hw : IsLogConcaveDensity w)
    (n : ℕ) : Integrable (fun t : ℝ => t ^ n * w t) := by
  refine (integrable_abs_pow_mul_of_isLogConcaveDensity hw n).mono'
    ((by fun_prop : Measurable fun t : ℝ => t ^ n).mul hw.measurable).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hw.logConcave.nonneg t)]

/-- Every real polynomial is integrable against a 1D log-concave probability density. -/
theorem integrable_eval_mul_of_isLogConcaveDensity {w : ℝ → ℝ} (hw : IsLogConcaveDensity w)
    (q : ℝ[X]) : Integrable (fun t : ℝ => q.eval t * w t) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    exact (hp.add hr).congr (Eventually.of_forall fun t => by simp [eval_add, add_mul])
  | monomial n a =>
    exact ((integrable_pow_mul_of_isLogConcaveDensity hw n).const_mul a).congr
      (Eventually.of_forall fun t => by simp [eval_monomial, mul_assoc])

end Geometry

/-! ### Quantitative Lagrange interpolation bound -/

section LagrangeBounds

/-- Product of integer distances from `j : Fin (d + 1)` to all other indices `k ≠ j` equals
`j ! * (d - j) !`. -/
private theorem prod_abs_sub_fin_eq_factorial_mul (d : ℕ) (j : Fin (d + 1)) :
    (∏ k ∈ Finset.univ.erase j, |(j : ℝ) - (k : ℝ)|) = (j.1 ! : ℝ) * ((d - j.1) ! : ℝ) := by
  have hsplit : Finset.univ.erase j =
      (Finset.univ.filter fun k : Fin (d + 1) => k < j) ∪
        (Finset.univ.filter fun k : Fin (d + 1) => j < k) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin (d + 1) => k < j)
      (Finset.univ.filter fun k : Fin (d + 1) => j < k) :=
    Finset.disjoint_filter.2 fun _ _ h1 h2 => not_lt_of_gt h1 h2
  rw [hsplit, Finset.prod_union hdisj]
  congr 1
  · have hbij :
        (∏ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => k < j), |(j : ℝ) - (k : ℝ)|) =
          ∏ m ∈ Finset.range j.1, ((m + 1 : ℕ) : ℝ) := by
      refine Finset.prod_bij (fun k _ => j.1 - 1 - k.1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_filter] at hk₁ hk₂
        exact Fin.ext (by omega)
      · intro m hm
        rw [Finset.mem_range] at hm
        refine ⟨⟨j.1 - 1 - m, by omega⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by change j.1 - 1 - m < j.1; omega⟩, ?_⟩
        dsimp only; omega
      · intro k hk
        rw [Finset.mem_filter] at hk
        have hlt : (k : ℝ) < (j : ℝ) := Nat.cast_lt.2 hk.2
        rw [abs_of_pos (sub_pos.2 hlt)]
        have hnat : k.1 + (j.1 - 1 - k.1 + 1) = j.1 := by omega
        have hreal : (k.1 : ℝ) + ((j.1 - 1 - k.1 + 1 : ℕ) : ℝ) = (j.1 : ℝ) := by
          exact_mod_cast hnat
        linarith
    rw [hbij]
    have hfac : ∀ n : ℕ, (∏ m ∈ Finset.range n, ((m + 1 : ℕ) : ℝ)) = (n ! : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]
    exact hfac j.1
  · have hbij :
        (∏ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => j < k), |(j : ℝ) - (k : ℝ)|) =
          ∏ m ∈ Finset.range (d - j.1), ((m + 1 : ℕ) : ℝ) := by
      refine Finset.prod_bij (fun k _ => k.1 - j.1 - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter] at hk
        rw [Finset.mem_range]
        have := k.isLt
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_filter] at hk₁ hk₂
        exact Fin.ext (by omega)
      · intro m hm
        rw [Finset.mem_range] at hm
        refine ⟨⟨j.1 + m + 1, by omega⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by change j.1 < j.1 + m + 1; omega⟩, ?_⟩
        dsimp only; omega
      · intro k hk
        rw [Finset.mem_filter] at hk
        have hlt : (j : ℝ) < (k : ℝ) := Nat.cast_lt.2 hk.2
        rw [abs_of_neg (sub_neg.2 hlt), neg_sub]
        have hnat : j.1 + (k.1 - j.1 - 1 + 1) = k.1 := by omega
        have hreal : (j.1 : ℝ) + ((k.1 - j.1 - 1 + 1 : ℕ) : ℝ) = (k.1 : ℝ) := by
          exact_mod_cast hnat
        linarith
    rw [hbij]
    have hfac : ∀ n : ℕ, (∏ m ∈ Finset.range n, ((m + 1 : ℕ) : ℝ)) = (n ! : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]
    exact hfac (d - j.1)

/-- Binomial sum of inverse factorial products:
`∑ j : Fin (d + 1), ((j ! : ℝ) * (d - j) !)⁻¹ = 2 ^ d / d !`. -/
private theorem sum_inv_factorial_mul (d : ℕ) :
    (∑ j : Fin (d + 1), ((j.1 ! : ℝ) * ((d - j.1) ! : ℝ))⁻¹) = (2 : ℝ) ^ d / (d ! : ℝ) := by
  have hd : (d ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
  rw [eq_div_iff hd, Finset.sum_mul]
  have hterm (j : Fin (d + 1)) :
      ((j.1 ! : ℝ) * ((d - j.1) ! : ℝ))⁻¹ * (d ! : ℝ) = (d.choose j.1 : ℝ) := by
    have hj : (j.1 ! : ℝ) * ((d - j.1) ! : ℝ) ≠ 0 := by positivity
    rw [inv_mul_eq_div, div_eq_iff hj, ← mul_assoc]
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 j.2)).symm
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k => (d.choose k : ℝ))]
  exact_mod_cast Nat.sum_range_choose d

/-- **General separated-node Lagrange interpolation bound**: if `t : Fin (d + 1) → ℝ` has
pairwise spacing `|t j - t k| ≥ |j - k| * Δ` (`Δ > 0`), `q : ℝ[X]` has `q.natDegree ≤ d`,
`|q.eval (t j)| ≤ ε`, and `|x - t j| ≤ R` for all `j`, then
`|q.eval x| ≤ (2 * R / Δ) ^ d / d ! * ε`. -/
private theorem abs_eval_le_of_separated_nodes {d : ℕ} {t : Fin (d + 1) → ℝ} {Δ R ε : ℝ}
    (hΔ : 0 < Δ) (hR : 0 ≤ R) (_hε : 0 ≤ ε)
    (hsep : ∀ j k : Fin (d + 1), |(j : ℝ) - (k : ℝ)| * Δ ≤ |t j - t k|)
    {q : ℝ[X]} (hq : q.natDegree ≤ d) (hval : ∀ j, |q.eval (t j)| ≤ ε)
    {x : ℝ} (hdist : ∀ j, |x - t j| ≤ R) :
    |q.eval x| ≤ (2 * R / Δ) ^ d / (d ! : ℝ) * ε := by
  have hinj : Set.InjOn t (Finset.univ : Finset (Fin (d + 1))) := by
    intro j _ k _ hjk
    by_contra hne
    have hdiff : 0 < |(j : ℝ) - (k : ℝ)| :=
      abs_pos.2 (sub_ne_zero.2 fun h => hne (Fin.ext (by exact_mod_cast h)))
    have h0 := hsep j k
    rw [hjk, sub_self, abs_zero] at h0
    linarith [mul_pos hdiff hΔ]
  have hdeg : q.degree < #(Finset.univ : Finset (Fin (d + 1))) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.degree_le_natDegree.trans (Nat.cast_le.2 hq)).trans_lt
      (WithBot.coe_lt_coe.2 (Nat.lt_succ_self d))
  rw [Lagrange.eval_eq_sum_eval_basis_mul_eval hinj hdeg x]
  calc |∑ j : Fin (d + 1), (Lagrange.basis Finset.univ t j).eval x * q.eval (t j)|
      ≤ ∑ j : Fin (d + 1), |(Lagrange.basis Finset.univ t j).eval x * q.eval (t j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (d + 1),
          (R ^ d / (Δ ^ d * ((j.1 ! : ℝ) * ((d - j.1) ! : ℝ)))) * ε := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        refine mul_le_mul ?_ (hval j) (abs_nonneg _) (by positivity)
        rw [Lagrange.eval_basis, Finset.abs_prod]
        have hcard : #(Finset.univ.erase j) = d := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
            Nat.add_sub_cancel]
        have hnum : ∏ k ∈ Finset.univ.erase j, |x - t k| ≤ R ^ d := by
          calc ∏ k ∈ Finset.univ.erase j, |x - t k|
              ≤ ∏ _ ∈ Finset.univ.erase j, R :=
                Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => hdist k
            _ = R ^ d := by rw [Finset.prod_const, hcard]
        have hden : Δ ^ d * ((j.1 ! : ℝ) * ((d - j.1) ! : ℝ)) ≤
            ∏ k ∈ Finset.univ.erase j, |t j - t k| := by
          calc Δ ^ d * ((j.1 ! : ℝ) * ((d - j.1) ! : ℝ))
              = (∏ _ ∈ Finset.univ.erase j, Δ) *
                  (∏ k ∈ Finset.univ.erase j, |(j : ℝ) - (k : ℝ)|) := by
                rw [Finset.prod_const, hcard, prod_abs_sub_fin_eq_factorial_mul]
            _ = ∏ k ∈ Finset.univ.erase j, (|(j : ℝ) - (k : ℝ)| * Δ) := by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun _ _ => mul_comm _ _
            _ ≤ ∏ k ∈ Finset.univ.erase j, |t j - t k| :=
                Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (abs_nonneg _) hΔ.le)
                  fun k _ => hsep j k
        have hden_pos : 0 < Δ ^ d * ((j.1 ! : ℝ) * ((d - j.1) ! : ℝ)) := by positivity
        have hprod_div :
            (∏ k ∈ Finset.univ.erase j, |(x - t k) / (t j - t k)|) =
              (∏ k ∈ Finset.univ.erase j, |x - t k|) /
                (∏ k ∈ Finset.univ.erase j, |t j - t k|) := by
          simp_rw [abs_div]
          exact Finset.prod_div_distrib (f := fun k => |x - t k|) (g := fun k => |t j - t k|)
        rw [hprod_div]
        exact div_le_div₀ (pow_nonneg hR d) hnum hden_pos hden
    _ = (2 * R / Δ) ^ d / (d ! : ℝ) * ε := by
        rw [← Finset.sum_mul]
        congr 1
        have hrewrite :
            (∑ j : Fin (d + 1), R ^ d / (Δ ^ d * ((j.1 ! : ℝ) * ((d - j.1) ! : ℝ)))) =
              (R / Δ) ^ d * ∑ j : Fin (d + 1), ((j.1 ! : ℝ) * ((d - j.1) ! : ℝ))⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [div_pow, div_mul_eq_div_div, div_eq_mul_inv]
        rw [hrewrite, sum_inv_factorial_mul]
        have : (2 * R / Δ) ^ d = (R / Δ) ^ d * 2 ^ d := by
          rw [mul_div_assoc, mul_pow, mul_comm]
        rw [this, mul_div_assoc]

/-- Choosing `d + 1` well-separated points inside any measurable subset `E ⊆ [u, v]` of positive
Lebesgue measure. -/
private theorem exists_separated_nodes_in_set {u v : ℝ} (huv : u ≤ v) {E : Set ℝ}
    (hEm : MeasurableSet E) (hEsub : E ⊆ Icc u v) (hEpos : 0 < volume.real E) (d : ℕ) :
    ∃ t : Fin (d + 1) → ℝ, (∀ j, t j ∈ E) ∧
      ∀ j k : Fin (d + 1),
        |(j : ℝ) - (k : ℝ)| * (volume.real E / (2 * (d : ℝ) + 1)) ≤ |t j - t k| := by
  set F : ℝ → ℝ := fun x => volume.real (E ∩ Iic x)
  have hEfin : volume E ≠ ⊤ :=
    ((measure_mono hEsub).trans_lt (by simp [Real.volume_Icc])).ne
  have hF_mono : Monotone F := fun x y hxy =>
    measureReal_mono (Set.inter_subset_inter_right E (Iic_subset_Iic.2 hxy))
      ((measure_mono Set.inter_subset_left).trans_lt hEfin.lt_top).ne
  have hF_diff : ∀ {x y : ℝ}, x ≤ y → F y - F x = volume.real (E ∩ Ioc x y) := by
    intro x y hxy
    have hunion : E ∩ Iic y = (E ∩ Iic x) ∪ (E ∩ Ioc x y) := by
      rw [← Set.inter_union_distrib_left, Iic_union_Ioc_eq_Iic hxy]
    have hdisj : Disjoint (E ∩ Iic x) (E ∩ Ioc x y) :=
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right (Iic_disjoint_Ioc le_rfl)
    have hfin1 : volume (E ∩ Iic x) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt hEfin.lt_top).ne
    have hfin2 : volume (E ∩ Ioc x y) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt hEfin.lt_top).ne
    have hadd := measureReal_union' hdisj (hEm.inter measurableSet_Iic) hfin1 hfin2
    rw [← hunion] at hadd
    dsimp only [F]
    linarith
  have hF_lip : ∀ {x y : ℝ}, x ≤ y → F y - F x ≤ y - x := by
    intro x y hxy
    rw [hF_diff hxy]
    calc volume.real (E ∩ Ioc x y)
        ≤ volume.real (Ioc x y) :=
          measureReal_mono Set.inter_subset_right (by simp [Real.volume_Ioc])
      _ = y - x := Real.volume_real_Ioc_of_le hxy
  have hF_cont : Continuous F := by
    refine Metric.continuous_iff.2 fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.2 (hF_mono hxy))]
      exact (hF_lip hxy).trans_lt (by rwa [abs_of_nonneg (sub_nonneg.2 hxy)] at hy)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hF_mono hyx))]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hyx)] at hy
      exact (hF_lip hyx).trans_lt hy
  have hFu : F u = 0 := by
    have hsub : E ∩ Iic u ⊆ {u} := fun x ⟨hxE, hxu⟩ =>
      le_antisymm hxu (hEsub hxE).1
    have h0 : volume (E ∩ Iic u) = 0 := measure_mono_null hsub volume_singleton
    simp [F, measureReal_def, h0]
  have hFv : F v = volume.real E := by
    have heq : E ∩ Iic v = E := Set.inter_eq_left.2 fun x hx => (hEsub hx).2
    simp [F, heq]
  set Δ := volume.real E / (2 * (d : ℝ) + 1)
  have hΔ : 0 < Δ := div_pos hEpos (by positivity)
  have hex_pt : ∀ j : Fin (d + 1),
      ∃ t ∈ E, (2 * (j : ℝ)) * Δ ≤ F t ∧ F t ≤ (2 * (j : ℝ) + 1) * Δ := by
    intro j
    have hα_mem : (2 * (j : ℝ)) * Δ ∈ Icc (F u) (F v) := by
      rw [hFu, hFv]
      refine ⟨by positivity, ?_⟩
      dsimp only [Δ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have hj : (j : ℝ) ≤ d := Nat.cast_le.2 (Nat.lt_succ_iff.1 j.2)
      nlinarith
    have hβ_mem : (2 * (j : ℝ) + 1) * Δ ∈ Icc (F u) (F v) := by
      rw [hFu, hFv]
      refine ⟨by positivity, ?_⟩
      dsimp only [Δ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have hj : (j : ℝ) ≤ d := Nat.cast_le.2 (Nat.lt_succ_iff.1 j.2)
      nlinarith
    obtain ⟨p, _, hp⟩ := intermediate_value_Icc huv hF_cont.continuousOn hα_mem
    obtain ⟨q, _, hq⟩ := intermediate_value_Icc huv hF_cont.continuousOn hβ_mem
    have hpq : p ≤ q := by
      by_contra hlt
      push Not at hlt
      have := hF_mono hlt.le
      linarith
    have hvol_pos : 0 < volume.real (E ∩ Ioc p q) := by
      rw [← hF_diff hpq, hp, hq]; linarith
    have hne : (E ∩ Ioc p q).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.1 hempty, measureReal_empty] at hvol_pos
      exact lt_irrefl 0 hvol_pos
    obtain ⟨t, htE, htp, htq⟩ := hne
    exact ⟨t, htE, hp ▸ hF_mono htp.le, hq ▸ hF_mono htq⟩
  choose t htE htl htu using hex_pt
  refine ⟨t, htE, fun j k => ?_⟩
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hj_lt : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    have hFt_lt : F (t j) < F (t k) := by nlinarith [htu j, htl k]
    have ht_le : t j ≤ t k := by
      by_contra h
      push Not at h
      exact not_lt_of_ge (hF_mono h.le) hFt_lt
    have h1 : ((k : ℝ) - (j : ℝ)) * Δ ≤ F (t k) - F (t j) := by
      nlinarith [htu j, htl k]
    rw [abs_of_neg (sub_neg.2 (Nat.cast_lt.2 hlt)), neg_sub,
      abs_of_nonpos (sub_nonpos.2 ht_le), neg_sub]
    exact h1.trans (hF_lip ht_le)
  · simp
  · have hk_lt : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
    have hFt_lt : F (t k) < F (t j) := by nlinarith [htu k, htl j]
    have ht_le : t k ≤ t j := by
      by_contra h
      push Not at h
      exact not_lt_of_ge (hF_mono h.le) hFt_lt
    have h1 : ((j : ℝ) - (k : ℝ)) * Δ ≤ F (t j) - F (t k) := by
      nlinarith [htu k, htl j]
    rw [abs_of_pos (sub_pos.2 (Nat.cast_lt.2 hgt)), abs_of_nonneg (sub_nonneg.2 ht_le)]
    exact h1.trans (hF_lip ht_le)

/-- **Quantitative 1D Lagrange interpolation (Remez-type) bound**: if `E ⊆ [u, v]` is measurable
with positive Lebesgue measure, `q : ℝ[X]` has degree at most `d` (`1 ≤ d`) with `|q| ≤ ε` on `E`,
and `|x - t| ≤ R` for all `t ∈ E`, then `|q.eval x| ≤ (18 * R / volume.real E) ^ d * ε`. -/
theorem abs_eval_le_of_measurableSet_bound {u v : ℝ} (huv : u ≤ v) {E : Set ℝ}
    (hEm : MeasurableSet E) (hEsub : E ⊆ Icc u v) (hEpos : 0 < volume.real E)
    {d : ℕ} (hd : 1 ≤ d) {q : ℝ[X]} (hq : q.natDegree ≤ d) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hval : ∀ t ∈ E, |q.eval t| ≤ ε) {x : ℝ} (hdist : ∀ t ∈ E, |x - t| ≤ R) :
    |q.eval x| ≤ (18 * R / volume.real E) ^ d * ε := by
  obtain ⟨t, htE, hsep⟩ := exists_separated_nodes_in_set huv hEm hEsub hEpos d
  set Δ := volume.real E / (2 * (d : ℝ) + 1)
  have hΔ : 0 < Δ := div_pos hEpos (by positivity)
  have hlag := abs_eval_le_of_separated_nodes hΔ hR hε hsep hq (fun j => hval _ (htE j))
    (fun j => hdist _ (htE j))
  refine hlag.trans (mul_le_mul_of_nonneg_right ?_ hε)
  have hfac : (d : ℝ) ^ d / (d ! : ℝ) ≤ (3 : ℝ) ^ d := by
    have h1 := Real.pow_div_factorial_le_exp (d : ℝ) (Nat.cast_nonneg d) d
    have h2 : exp (d : ℝ) = exp 1 ^ d := by rw [← Real.exp_nat_mul, mul_one]
    have h3 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact h1.trans (h2 ▸ pow_le_pow_left₀ (exp_pos 1).le h3 d)
  have h2d1 : 2 * (d : ℝ) + 1 ≤ 3 * (d : ℝ) := by
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
    linarith
  have hrew : (2 * R / Δ) ^ d / (d ! : ℝ) =
      (2 * R / volume.real E) ^ d * ((2 * (d : ℝ) + 1) ^ d / (d ! : ℝ)) := by
    have h1 : 2 * R / Δ = (2 * R / volume.real E) * (2 * (d : ℝ) + 1) := by
      dsimp only [Δ]; field_simp
    rw [h1, mul_pow, mul_div_assoc]
  rw [hrew]
  calc (2 * R / volume.real E) ^ d * ((2 * (d : ℝ) + 1) ^ d / (d ! : ℝ))
      ≤ (2 * R / volume.real E) ^ d * ((3 * (d : ℝ)) ^ d / (d ! : ℝ)) := by
        gcongr
    _ = (2 * R / volume.real E) ^ d * (3 ^ d * ((d : ℝ) ^ d / (d ! : ℝ))) := by
        rw [mul_pow, mul_div_assoc]; ring
    _ ≤ (2 * R / volume.real E) ^ d * (3 ^ d * 3 ^ d) := by
        gcongr
    _ = (18 * R / volume.real E) ^ d := by
        rw [← mul_pow, ← mul_pow]
        congr 1; ring

end LagrangeBounds

/-! ### Univariate `L²`-to-`L∞` comparison and Carbery–Wright inequality -/

section UnivariateCarberyWright

/-- Elementary pointwise envelope `(1 + 2 r) ^ (2 d) ≤ 4 ^ d + 16 ^ d * r ^ (2 d)` for `r ≥ 0`. -/
private theorem one_add_two_mul_pow_two_mul_le {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    (1 + 2 * r) ^ (2 * d) ≤ (4 : ℝ) ^ d + (16 : ℝ) ^ d * r ^ (2 * d) := by
  have h1 : 1 + 2 * r ≤ 2 * max 1 (2 * r) := by
    calc 1 + 2 * r ≤ max 1 (2 * r) + max 1 (2 * r) :=
          add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max 1 (2 * r) := by ring
  have h2 : (1 + 2 * r) ^ (2 * d) ≤ (2 : ℝ) ^ (2 * d) * (1 + (2 * r) ^ (2 * d)) := by
    have hp := pow_le_pow_left₀ (by linarith) h1 (2 * d)
    rw [mul_pow] at hp
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases le_total (1 : ℝ) (2 * r) with hle | hge
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hge, one_pow]
      linarith [pow_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr) (2 * d)]
  have h4 : (2 : ℝ) ^ (2 * d) = (4 : ℝ) ^ d := by
    rw [pow_mul]; norm_num
  have h16 : (4 : ℝ) ^ d * (2 : ℝ) ^ (2 * d) = (16 : ℝ) ^ d := by
    rw [h4, ← mul_pow]; norm_num
  calc (1 + 2 * r) ^ (2 * d)
      ≤ (2 : ℝ) ^ (2 * d) * (1 + (2 * r) ^ (2 * d)) := h2
    _ = (4 : ℝ) ^ d + (4 : ℝ) ^ d * (2 : ℝ) ^ (2 * d) * r ^ (2 * d) := by
        rw [mul_pow, h4]; ring
    _ = (4 : ℝ) ^ d + (16 : ℝ) ^ d * r ^ (2 * d) := by rw [h16]

/-- On a normalized 1D log-concave density with core interval `[a, b]`, the `L²` norm of a
degree-`d` polynomial is at most `(1440 * d) ^ d` times its supremum on `[a, b]`. -/
private theorem sqrt_integral_sq_mul_le_of_normalized {w : ℝ → ℝ} (hw : IsLogConcaveDensity w)
    {a b : ℝ} (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (hba : 1 / 2 ≤ b - a)
    (htr : ∀ t > b, w t ≤ (1 / 2 : ℝ) ^ (t / 4))
    (htl : ∀ t < a, w t ≤ (1 / 2 : ℝ) ^ (-t / 4))
    {d : ℕ} (hd : 1 ≤ d) {q : ℝ[X]} (hq : q.natDegree ≤ d) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ t ∈ Icc a b, |q.eval t| ≤ M) :
    √(∫ t, q.eval t ^ 2 * w t) ≤ (1440 * (d : ℝ)) ^ d * M := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set tnode : Fin (d + 1) → ℝ := fun j => a + (j : ℝ) * ((b - a) / d)
  set Δ := (b - a) / d
  have hΔ : 0 < Δ := div_pos (by linarith) hd_pos
  have hnode_mem : ∀ j : Fin (d + 1), tnode j ∈ Icc a b := fun j => by
    have hj : (j : ℝ) ≤ d := Nat.cast_le.2 (Nat.lt_succ_iff.1 j.2)
    refine ⟨by
      dsimp only [tnode]
      nlinarith [div_nonneg (show 0 ≤ b - a by linarith) hd_pos.le], ?_⟩
    dsimp only [tnode]
    have : (j : ℝ) * ((b - a) / d) ≤ b - a := by
      rw [mul_div_assoc', div_le_iff₀ hd_pos]; nlinarith
    linarith
  have hsep : ∀ j k : Fin (d + 1), |(j : ℝ) - (k : ℝ)| * Δ ≤ |tnode j - tnode k| := fun j k => by
    have heq : tnode j - tnode k = ((j : ℝ) - (k : ℝ)) * Δ := by dsimp only [tnode, Δ]; ring
    rw [heq, abs_mul, abs_of_pos hΔ]
  have hfac : (d : ℝ) ^ d / (d ! : ℝ) ≤ (3 : ℝ) ^ d := by
    have h1 := Real.pow_div_factorial_le_exp (d : ℝ) (Nat.cast_nonneg d) d
    have h2 : exp (d : ℝ) = exp 1 ^ d := by rw [← Real.exp_nat_mul, mul_one]
    have h3 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact h1.trans (h2 ▸ pow_le_pow_left₀ (exp_pos 1).le h3 d)
  have hpt : ∀ (t r : ℝ), 0 ≤ r → (∀ s ∈ Icc a b, |t - s| ≤ r + (b - a)) →
      |q.eval t| ≤ (6 * (1 + 2 * r)) ^ d * M := by
    intro t r hr hdist
    have hlag := abs_eval_le_of_separated_nodes hΔ (by linarith) hM0 hsep hq
      (fun j => hM _ (hnode_mem j)) (fun j => hdist _ (hnode_mem j))
    refine hlag.trans (mul_le_mul_of_nonneg_right ?_ hM0)
    have hrew : (2 * (r + (b - a)) / Δ) ^ d / (d ! : ℝ) =
        (2 * (1 + r / (b - a))) ^ d * ((d : ℝ) ^ d / (d ! : ℝ)) := by
      have hba_pos : 0 < b - a := by linarith
      have h1 : 2 * (r + (b - a)) / Δ = 2 * (1 + r / (b - a)) * d := by
        dsimp only [Δ]; field_simp; ring
      rw [h1, mul_pow, mul_div_assoc]
    rw [hrew]
    have hr_le : r / (b - a) ≤ 2 * r := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc (2 * (1 + r / (b - a))) ^ d * ((d : ℝ) ^ d / (d ! : ℝ))
        ≤ (2 * (1 + 2 * r)) ^ d * 3 ^ d :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) d) hfac
            (by positivity) (by positivity)
      _ = (6 * (1 + 2 * r)) ^ d := by rw [← mul_pow]; congr 1; ring
  set c := Real.log 2 / 4
  have hc_ge : (1 / 6 : ℝ) < c := by
    dsimp only [c]; linarith [Real.log_two_gt_d9]
  have hc_pos : 0 < c := by linarith
  have hinv_c : c⁻¹ ≤ 6 := by
    rw [inv_le_iff_one_le_mul₀ hc_pos]; linarith
  have htail_integrable :
      IntegrableOn (fun r : ℝ => (1 + 2 * r) ^ (2 * d) * exp (-c * r)) (Ioi 0) := by
    have h1 : IntegrableOn (fun r : ℝ => (4 : ℝ) ^ d * exp (-c * r)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc_pos) 0).const_mul _
    have h2 : IntegrableOn (fun r : ℝ => (16 : ℝ) ^ d * (r ^ (2 * d) * exp (-c * r))) (Ioi 0) :=
      (integrableOn_pow_mul_exp_neg_mul_Ioi hc_pos (2 * d)).const_mul _
    refine (h1.add h2).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith [hr.out]) _)
      (exp_pos _).le)]
    calc (1 + 2 * r) ^ (2 * d) * exp (-c * r)
        ≤ ((4 : ℝ) ^ d + (16 : ℝ) ^ d * r ^ (2 * d)) * exp (-c * r) :=
          mul_le_mul_of_nonneg_right (one_add_two_mul_pow_two_mul_le hr.out.le d) (exp_pos _).le
      _ = (4 : ℝ) ^ d * exp (-c * r) + (16 : ℝ) ^ d * (r ^ (2 * d) * exp (-c * r)) := by ring
  have htail_int : ∫ r in Ioi (0 : ℝ), (1 + 2 * r) ^ (2 * d) * exp (-c * r) ≤
      12 * (2304 * (d : ℝ) ^ 2) ^ d := by
    have hint1 : IntegrableOn (fun r : ℝ => (4 : ℝ) ^ d * exp (-c * r)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc_pos) 0).const_mul _
    have hint2 : IntegrableOn (fun r : ℝ => (16 : ℝ) ^ d * (r ^ (2 * d) * exp (-c * r))) (Ioi 0) :=
      (integrableOn_pow_mul_exp_neg_mul_Ioi hc_pos (2 * d)).const_mul _
    have hdom_pt : ∀ r ∈ Ioi (0 : ℝ),
        (1 + 2 * r) ^ (2 * d) * exp (-c * r) ≤
          4 ^ d * exp (-c * r) + 16 ^ d * (r ^ (2 * d) * exp (-c * r)) := fun r hr => by
      calc (1 + 2 * r) ^ (2 * d) * exp (-c * r)
          ≤ ((4 : ℝ) ^ d + (16 : ℝ) ^ d * r ^ (2 * d)) * exp (-c * r) :=
            mul_le_mul_of_nonneg_right (one_add_two_mul_pow_two_mul_le hr.out.le d) (exp_pos _).le
        _ = 4 ^ d * exp (-c * r) + 16 ^ d * (r ^ (2 * d) * exp (-c * r)) := by ring
    calc ∫ r in Ioi (0 : ℝ), (1 + 2 * r) ^ (2 * d) * exp (-c * r)
        ≤ ∫ r in Ioi (0 : ℝ), (4 ^ d * exp (-c * r) + 16 ^ d * (r ^ (2 * d) * exp (-c * r))) :=
          setIntegral_mono_on htail_integrable (hint1.add hint2) measurableSet_Ioi hdom_pt
      _ = 4 ^ d * (∫ r in Ioi (0 : ℝ), exp (-c * r)) +
            16 ^ d * (∫ r in Ioi (0 : ℝ), r ^ (2 * d) * exp (-c * r)) := by
          rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
      _ = 4 ^ d * c⁻¹ + 16 ^ d * (((2 * d) ! : ℝ) / c ^ (2 * d + 1)) := by
          rw [integral_exp_mul_Ioi (neg_lt_zero.2 hc_pos) 0,
            integral_pow_mul_exp_neg_mul_Ioi hc_pos (2 * d), mul_zero, exp_zero,
            neg_div_neg_eq, one_div]
      _ ≤ 6 * 4 ^ d + 6 * (2304 * (d : ℝ) ^ 2) ^ d := by
          have hterm1 : (4 : ℝ) ^ d * c⁻¹ ≤ 6 * 4 ^ d := by
            nlinarith [hinv_c, pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) d]
          have hfac2 : ((2 * d) ! : ℝ) ≤ (2 * (d : ℝ)) ^ (2 * d) := by
            exact_mod_cast Nat.factorial_le_pow (2 * d)
          have hcpow : (c ^ (2 * d + 1))⁻¹ ≤ 6 * 36 ^ d := by
            rw [← inv_pow]
            calc c⁻¹ ^ (2 * d + 1) ≤ 6 ^ (2 * d + 1) :=
                  pow_le_pow_left₀ (inv_nonneg.2 hc_pos.le) hinv_c _
              _ = 6 * 36 ^ d := by rw [pow_succ', pow_mul]; norm_num
          have hterm2 : (16 : ℝ) ^ d * (((2 * d) ! : ℝ) / c ^ (2 * d + 1)) ≤
              6 * (2304 * (d : ℝ) ^ 2) ^ d := by
            rw [div_eq_mul_inv]
            calc (16 : ℝ) ^ d * (((2 * d) ! : ℝ) * (c ^ (2 * d + 1))⁻¹)
                ≤ (16 : ℝ) ^ d * ((2 * (d : ℝ)) ^ (2 * d) * (6 * 36 ^ d)) := by
                  gcongr
              _ = 6 * (2304 * (d : ℝ) ^ 2) ^ d := by
                  have h2d : (2 * (d : ℝ)) ^ (2 * d) = (4 * (d : ℝ) ^ 2) ^ d := by
                    rw [pow_mul, mul_pow]; norm_num
                  rw [h2d]
                  have hprod : (16 : ℝ) ^ d * ((4 * (d : ℝ) ^ 2) ^ d * (36 : ℝ) ^ d) =
                      (2304 * (d : ℝ) ^ 2) ^ d := by
                    rw [← mul_pow, ← mul_pow]; congr 1; ring
                  linarith [show (16 : ℝ) ^ d * ((4 * (d : ℝ) ^ 2) ^ d * (6 * 36 ^ d)) =
                    6 * ((16 : ℝ) ^ d * ((4 * (d : ℝ) ^ 2) ^ d * (36 : ℝ) ^ d)) by ring]
          linarith
      _ ≤ 12 * (2304 * (d : ℝ) ^ 2) ^ d := by
          have h4le : (4 : ℝ) ^ d ≤ (2304 * (d : ℝ) ^ 2) ^ d := by
            refine pow_le_pow_left₀ (by norm_num) ?_ d
            have : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
            nlinarith
          linarith
  have hint_q2 : Integrable (fun t : ℝ => q.eval t ^ 2 * w t) :=
    (integrable_eval_mul_of_isLogConcaveDensity hw (q ^ 2)).congr
      (Eventually.of_forall fun t => by simp [eval_pow])
  have hint_mid : ∫ t in Icc a b, q.eval t ^ 2 * w t ≤ M ^ 2 := by
    calc ∫ t in Icc a b, q.eval t ^ 2 * w t
        ≤ ∫ t in Icc a b, M ^ 2 * w t := by
          refine setIntegral_mono_on hint_q2.integrableOn (hw.integrable.const_mul _).integrableOn
            measurableSet_Icc fun t ht => ?_
          have hsq : q.eval t ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs (q.eval t)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hM t ht) 2
          exact mul_le_mul_of_nonneg_right hsq (hw.logConcave.nonneg t)
      _ = M ^ 2 * ∫ t in Icc a b, w t := integral_const_mul _ _
      _ ≤ M ^ 2 * ∫ t, w t :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hw.integrable (Eventually.of_forall hw.logConcave.nonneg))
            (sq_nonneg M)
      _ = M ^ 2 := by rw [hw.integral_eq_one, mul_one]
  have hpow288 : (36 : ℝ) ^ d * (2304 * (d : ℝ) ^ 2) ^ d = (288 * (d : ℝ)) ^ (2 * d) := by
    rw [← mul_pow, pow_mul]
    congr 1; ring
  have hsq_step : ∀ {r : ℝ}, 0 ≤ r → ∀ {y : ℝ}, |y| ≤ (6 * (1 + 2 * r)) ^ d * M →
      y ^ 2 ≤ (36 : ℝ) ^ d * (1 + 2 * r) ^ (2 * d) * M ^ 2 := fun {r} _ {y} hy => by
    rw [← sq_abs y]
    calc |y| ^ 2 ≤ ((6 * (1 + 2 * r)) ^ d * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg y) hy 2
      _ = (36 : ℝ) ^ d * (1 + 2 * r) ^ (2 * d) * M ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2, pow_mul]
          norm_num
  have hint_right : ∫ t in Ioi b, q.eval t ^ 2 * w t ≤
      12 * (288 * (d : ℝ)) ^ (2 * d) * M ^ 2 := by
    rw [integral_Ioi_add_right]
    have hdom_int : IntegrableOn
        (fun r : ℝ => (36 : ℝ) ^ d * M ^ 2 * ((1 + 2 * r) ^ (2 * d) * exp (-c * r))) (Ioi 0) :=
      htail_integrable.const_mul _
    have hint_lhs : IntegrableOn (fun r : ℝ => q.eval (r + b) ^ 2 * w (r + b)) (Ioi 0) :=
      integrableOn_Ioi_add_right hint_q2.integrableOn
    calc ∫ r in Ioi (0 : ℝ), q.eval (r + b) ^ 2 * w (r + b)
        ≤ ∫ r in Ioi (0 : ℝ), (36 : ℝ) ^ d * M ^ 2 * ((1 + 2 * r) ^ (2 * d) * exp (-c * r)) := by
          refine setIntegral_mono_on hint_lhs hdom_int measurableSet_Ioi fun r hr => ?_
          have hq_pt := hpt (r + b) r hr.out.le fun s hs => by
            rw [abs_of_nonneg (by linarith [hr.out, hs.2])]; linarith [hs.1]
          have hsq := hsq_step hr.out.le hq_pt
          have hw_le : w (r + b) ≤ exp (-c * r) := by
            have h1 := htr (r + b) (by linarith [hr.out])
            have h2 : (1 / 2 : ℝ) ^ ((r + b) / 4) = exp (-c * (r + b)) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
              congr 1; dsimp only [c]; ring
            rw [h2] at h1
            exact h1.trans (exp_le_exp.2 (by nlinarith))
          have hnonneg_sq : 0 ≤ (36 : ℝ) ^ d * (1 + 2 * r) ^ (2 * d) * M ^ 2 :=
            mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith [hr.out]) _))
              (sq_nonneg M)
          calc q.eval (r + b) ^ 2 * w (r + b)
              ≤ ((36 : ℝ) ^ d * (1 + 2 * r) ^ (2 * d) * M ^ 2) * exp (-c * r) :=
                mul_le_mul hsq hw_le (hw.logConcave.nonneg _) hnonneg_sq
            _ = (36 : ℝ) ^ d * M ^ 2 * ((1 + 2 * r) ^ (2 * d) * exp (-c * r)) := by ring
      _ = (36 : ℝ) ^ d * M ^ 2 * ∫ r in Ioi (0 : ℝ), (1 + 2 * r) ^ (2 * d) * exp (-c * r) :=
          integral_const_mul _ _
      _ ≤ (36 : ℝ) ^ d * M ^ 2 * (12 * (2304 * (d : ℝ) ^ 2) ^ d) :=
          mul_le_mul_of_nonneg_left htail_int (by positivity)
      _ = 12 * (288 * (d : ℝ)) ^ (2 * d) * M ^ 2 := by
          rw [← hpow288]; ring
  have hint_left : ∫ t in Iio a, q.eval t ^ 2 * w t ≤
      12 * (288 * (d : ℝ)) ^ (2 * d) * M ^ 2 := by
    rw [integral_Iio_sub]
    have hdom_int : IntegrableOn
        (fun r : ℝ => (36 : ℝ) ^ d * M ^ 2 * ((1 + 2 * r) ^ (2 * d) * exp (-c * r))) (Ioi 0) :=
      htail_integrable.const_mul _
    have hint_lhs : IntegrableOn (fun r : ℝ => q.eval (a - r) ^ 2 * w (a - r)) (Ioi 0) :=
      integrableOn_Iio_sub hint_q2.integrableOn
    calc ∫ r in Ioi (0 : ℝ), q.eval (a - r) ^ 2 * w (a - r)
        ≤ ∫ r in Ioi (0 : ℝ), (36 : ℝ) ^ d * M ^ 2 * ((1 + 2 * r) ^ (2 * d) * exp (-c * r)) := by
          refine setIntegral_mono_on hint_lhs hdom_int measurableSet_Ioi fun r hr => ?_
          have hq_pt := hpt (a - r) r hr.out.le fun s hs => by
            rw [abs_of_nonpos (by linarith [hr.out, hs.1])]; linarith [hs.2]
          have hsq := hsq_step hr.out.le hq_pt
          have hw_le : w (a - r) ≤ exp (-c * r) := by
            have h1 := htl (a - r) (by linarith [hr.out])
            have h2 : (1 / 2 : ℝ) ^ (-(a - r) / 4) = exp (-c * (r - a)) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
              congr 1; dsimp only [c]; ring
            rw [h2] at h1
            exact h1.trans (exp_le_exp.2 (by nlinarith))
          have hnonneg_sq : 0 ≤ (36 : ℝ) ^ d * (1 + 2 * r) ^ (2 * d) * M ^ 2 :=
            mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith [hr.out]) _))
              (sq_nonneg M)
          calc q.eval (a - r) ^ 2 * w (a - r)
              ≤ ((36 : ℝ) ^ d * (1 + 2 * r) ^ (2 * d) * M ^ 2) * exp (-c * r) :=
                mul_le_mul hsq hw_le (hw.logConcave.nonneg _) hnonneg_sq
            _ = (36 : ℝ) ^ d * M ^ 2 * ((1 + 2 * r) ^ (2 * d) * exp (-c * r)) := by ring
      _ = (36 : ℝ) ^ d * M ^ 2 * ∫ r in Ioi (0 : ℝ), (1 + 2 * r) ^ (2 * d) * exp (-c * r) :=
          integral_const_mul _ _
      _ ≤ (36 : ℝ) ^ d * M ^ 2 * (12 * (2304 * (d : ℝ) ^ 2) ^ d) :=
          mul_le_mul_of_nonneg_left htail_int (by positivity)
      _ = 12 * (288 * (d : ℝ)) ^ (2 * d) * M ^ 2 := by
          rw [← hpow288]; ring
  have hsplit : ∫ t, q.eval t ^ 2 * w t =
      (∫ t in Iio a, q.eval t ^ 2 * w t) + (∫ t in Icc a b, q.eval t ^ 2 * w t) +
        ∫ t in Ioi b, q.eval t ^ 2 * w t := by
    have hunion1 : Iic b = Iio a ∪ Icc a b := (Iio_union_Icc_eq_Iic (ha0.trans hb0)).symm
    have hdisj1 : Disjoint (Iio a) (Icc a b) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h2.1 h1
    have hunion2 : (univ : Set ℝ) = Iic b ∪ Ioi b := Iic_union_Ioi.symm
    have hdisj2 : Disjoint (Iic b) (Ioi b) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h1 h2
    rw [← setIntegral_univ, hunion2, setIntegral_union hdisj2 measurableSet_Ioi
      hint_q2.integrableOn hint_q2.integrableOn,
      hunion1, setIntegral_union hdisj1 measurableSet_Icc
      hint_q2.integrableOn hint_q2.integrableOn]
  have htot : ∫ t, q.eval t ^ 2 * w t ≤ ((1440 * (d : ℝ)) ^ d * M) ^ 2 := by
    have h288_ge : (1 : ℝ) ≤ (288 * (d : ℝ)) ^ (2 * d) := by
      have : (1 : ℝ) ≤ 288 * (d : ℝ) := by
        have := Nat.one_le_cast (α := ℝ).2 hd; linarith
      exact one_le_pow₀ this
    have h25_le : (25 : ℝ) ≤ 5 ^ (2 * d) := by
      calc (25 : ℝ) = 5 ^ (2 * 1) := by norm_num
        _ ≤ 5 ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc ∫ t, q.eval t ^ 2 * w t
        ≤ 12 * (288 * (d : ℝ)) ^ (2 * d) * M ^ 2 + M ^ 2 +
            12 * (288 * (d : ℝ)) ^ (2 * d) * M ^ 2 := by linarith
      _ ≤ 25 * (288 * (d : ℝ)) ^ (2 * d) * M ^ 2 := by nlinarith [sq_nonneg M]
      _ ≤ 5 ^ (2 * d) * (288 * (d : ℝ)) ^ (2 * d) * M ^ 2 := by
          gcongr
      _ = ((1440 * (d : ℝ)) ^ d * M) ^ 2 := by
          rw [← mul_pow, show (5 : ℝ) * (288 * (d : ℝ)) = 1440 * (d : ℝ) by ring]
          symm
          rw [mul_pow, ← pow_mul, mul_comm d 2]
  exact Real.sqrt_le_iff.2 ⟨by positivity, htot⟩

/-- Exact evaluation of `∑' n : ℕ, (n + 3) * (1 / 2) ^ (n + 1) = 4`. -/
private theorem tsum_add_three_mul_half_pow :
    ∑' n : ℕ, ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ (n + 1) = 4 := by
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) 2 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    convert h using 1
    norm_num
  have h2 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    convert h using 1
    norm_num
  have hsum : HasSum (fun n : ℕ => ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ (n + 1)) 4 := by
    have hc := (h1.mul_right (1 / 2 : ℝ)).add ((h2.mul_left 3).mul_right (1 / 2 : ℝ))
    have hval : (2 : ℝ) * (1 / 2 : ℝ) + 3 * 2 * (1 / 2 : ℝ) = 4 := by norm_num
    rw [hval] at hc
    refine hc.congr_fun fun n => ?_
    rw [pow_succ]; ring
  exact hsum.tsum_eq

/-- Univariate log-concave Carbery–Wright inequality for a normalized density (`w ≤ 1`,
`1 / 2 ≤ w 0`) with strictly positive `L²` norm. -/
private theorem measureReal_abs_eval_le_of_normalized {w : ℝ → ℝ} (hw : IsLogConcaveDensity w)
    (hw1 : ∀ t, w t ≤ 1) (hw0 : 1 / 2 ≤ w 0) {d : ℕ} (hd : 1 ≤ d) {q : ℝ[X]}
    (hq : q.natDegree ≤ d) {α : ℝ} (hα : 0 ≤ α)
    (hL2 : 0 < ∫ t, q.eval t ^ 2 * w t) :
    (volume.withDensity fun t => ENNReal.ofReal (w t)).real {t | |q.eval t| ≤ α} ≤
      carberyWrightConst * (d : ℝ) * (α / √(∫ t, q.eval t ^ 2 * w t)) ^ (1 / (d : ℝ)) := by
  have : IsProbabilityMeasure (volume.withDensity fun t => ENNReal.ofReal (w t)) :=
    hw.isProbabilityMeasure
  set ν := volume.withDensity fun t => ENNReal.ofReal (w t)
  set S₂ := √(∫ t, q.eval t ^ 2 * w t)
  have hS₂_pos : 0 < S₂ := Real.sqrt_pos.2 hL2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨a, b, ha4, ha0, hb0, hb4, hba, htr, htl⟩ :=
    exists_core_interval_of_normalized hw hw1 hw0
  have hne_ab : (Icc a b).Nonempty := ⟨0, ha0, hb0⟩
  have hcomp_ab : IsCompact (Icc a b) := isCompact_Icc
  have hcont_q : Continuous fun t : ℝ => |q.eval t| := q.continuous.abs
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := hcomp_ab.exists_isMaxOn hne_ab hcont_q.continuousOn
  set M := |q.eval x₀|
  have hM0 : 0 ≤ M := abs_nonneg _
  have hM_le : ∀ t ∈ Icc a b, |q.eval t| ≤ M := fun t ht => hx₀_max ht
  have hS₂_le : S₂ ≤ (1440 * (d : ℝ)) ^ d * M :=
    sqrt_integral_sq_mul_le_of_normalized hw ha0 hb0 hba htr htl hd hq hM0 hM_le
  set E : Set ℝ := {t | |q.eval t| ≤ α}
  have hEm : MeasurableSet E := measurableSet_le q.continuous.abs.measurable measurable_const
  have hpiece : ∀ {u v W R : ℝ}, u ≤ v → 0 ≤ W → 0 ≤ R →
      (∀ t ∈ Icc u v, |x₀ - t| ≤ R) → (∀ t ∈ E ∩ Ioo u v, w t ≤ W) →
      ν.real (E ∩ Ioo u v) ≤
        W * (18 * 1440 * R * (d : ℝ) * (α / S₂) ^ (1 / (d : ℝ))) := by
    intro u v W R huv hW0 hR0 hR hW
    have hsub : E ∩ Ioo u v ⊆ Icc u v := Set.inter_subset_right.trans Ioo_subset_Icc_self
    have hmeas : MeasurableSet (E ∩ Ioo u v) := hEm.inter measurableSet_Ioo
    have hν_le : ν.real (E ∩ Ioo u v) ≤ W * volume.real (E ∩ Ioo u v) := by
      have hfin : volume (E ∩ Ioo u v) ≠ ⊤ :=
        ((measure_mono hsub).trans_lt (by simp [Real.volume_Icc])).ne
      have h1 : ν (E ∩ Ioo u v) ≤ ENNReal.ofReal W * volume (E ∩ Ioo u v) := by
        rw [withDensity_apply _ hmeas, ← setLIntegral_const]
        exact setLIntegral_mono_ae measurable_const.aemeasurable
          (Eventually.of_forall fun t ht => ENNReal.ofReal_le_ofReal (hW t ht))
      rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal hW0, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
    refine hν_le.trans (mul_le_mul_of_nonneg_left ?_ hW0)
    rcases (measureReal_nonneg (μ := volume) (s := E ∩ Ioo u v)).eq_or_lt with hvol0 | hvol_pos
    · rw [← hvol0]; positivity
    · have hlag := abs_eval_le_of_measurableSet_bound huv hmeas hsub hvol_pos hd hq hR0 hα
        (fun t ht => ht.1) (fun t ht => hR t (hsub ht))
      have hcomb : S₂ ≤ (18 * 1440 * R * (d : ℝ) / volume.real (E ∩ Ioo u v)) ^ d * α := by
        calc S₂ ≤ (1440 * (d : ℝ)) ^ d * M := hS₂_le
          _ ≤ (1440 * (d : ℝ)) ^ d * ((18 * R / volume.real (E ∩ Ioo u v)) ^ d * α) :=
              mul_le_mul_of_nonneg_left hlag (by positivity)
          _ = (18 * 1440 * R * (d : ℝ) / volume.real (E ∩ Ioo u v)) ^ d * α := by
              rw [← mul_assoc, ← mul_pow]
              congr 2; ring
      have hα_pos : 0 < α := by
        rcases hα.eq_or_lt with rfl | hpos
        · simp at hcomb; linarith
        · exact hpos
      have hratio : S₂ / α ≤ (18 * 1440 * R * (d : ℝ) / volume.real (E ∩ Ioo u v)) ^ d :=
        (div_le_iff₀ hα_pos).2 hcomb
      have hrpow := Real.rpow_le_rpow (by positivity) hratio (inv_nonneg.2 hd_pos.le)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hd_pos.ne',
        Real.rpow_one, Real.div_rpow hS₂_pos.le hα_pos.le] at hrpow
      rw [one_div, Real.div_rpow hα_pos.le hS₂_pos.le]
      have hS₂d : 0 < S₂ ^ (d : ℝ)⁻¹ := Real.rpow_pos_of_pos hS₂_pos _
      have hαd : 0 < α ^ (d : ℝ)⁻¹ := Real.rpow_pos_of_pos hα_pos _
      have hmul1 : S₂ ^ (d : ℝ)⁻¹ * volume.real (E ∩ Ioo u v) ≤
          18 * 1440 * R * (d : ℝ) * α ^ (d : ℝ)⁻¹ := by
        have := (div_le_div_iff₀ hαd hvol_pos).1 hrpow
        linarith
      rw [mul_div_assoc', le_div_iff₀ hS₂d]
      linarith
  set K := 18 * 1440 * (d : ℝ) * (α / S₂) ^ (1 / (d : ℝ))
  have hK0 : 0 ≤ K := by positivity
  have hmid : ν.real (E ∩ Ioo (-4) 4) ≤ 8 * K := by
    have h := hpiece (u := -4) (v := 4) (W := 1) (R := 8) (by norm_num) zero_le_one
      (by norm_num)
      (fun t ht => by
        have hx0_b : -4 ≤ x₀ ∧ x₀ ≤ 4 := ⟨ha4.trans hx₀_mem.1, hx₀_mem.2.trans hb4⟩
        exact abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t _ => hw1 t)
    linarith [show (1 : ℝ) * (18 * 1440 * 8 * (d : ℝ) * (α / S₂) ^ (1 / (d : ℝ))) = 8 * K by
      dsimp only [K]; ring]
  have hright (n : ℕ) :
      ν.real (E ∩ Ioo (4 + 4 * (n : ℝ)) (4 + 4 * ((n : ℝ) + 1))) ≤
        4 * ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ (n + 1) * K := by
    have h := hpiece (u := 4 + 4 * (n : ℝ)) (v := 4 + 4 * ((n : ℝ) + 1))
      (W := (1 / 2 : ℝ) ^ (n + 1)) (R := 4 * ((n : ℝ) + 3))
      (by linarith) (by positivity) (by positivity)
      (fun t ht => by
        have hx0_b : -4 ≤ x₀ ∧ x₀ ≤ 4 := ⟨ha4.trans hx₀_mem.1, hx₀_mem.2.trans hb4⟩
        exact abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t ht => by
        have htb : b < t := by linarith [ht.2.1]
        have h1 := htr t htb
        have hexp : ((n + 1 : ℕ) : ℝ) ≤ t / 4 := by
          push_cast; linarith [ht.2.1]
        exact h1.trans ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp).trans_eq
          (Real.rpow_natCast _ _)))
    linarith [show (1 / 2 : ℝ) ^ (n + 1) *
        (18 * 1440 * (4 * ((n : ℝ) + 3)) * (d : ℝ) * (α / S₂) ^ (1 / (d : ℝ))) =
        4 * ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ (n + 1) * K by dsimp only [K]; ring]
  have hleft (n : ℕ) :
      ν.real (E ∩ Ioo (-(4 + 4 * ((n : ℝ) + 1))) (-(4 + 4 * (n : ℝ)))) ≤
        4 * ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ (n + 1) * K := by
    have h := hpiece (u := -(4 + 4 * ((n : ℝ) + 1))) (v := -(4 + 4 * (n : ℝ)))
      (W := (1 / 2 : ℝ) ^ (n + 1)) (R := 4 * ((n : ℝ) + 3))
      (by linarith) (by positivity) (by positivity)
      (fun t ht => by
        have hx0_b : -4 ≤ x₀ ∧ x₀ ≤ 4 := ⟨ha4.trans hx₀_mem.1, hx₀_mem.2.trans hb4⟩
        exact abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t ht => by
        have hta : t < a := by linarith [ht.2.2]
        have h1 := htl t hta
        have hexp : ((n + 1 : ℕ) : ℝ) ≤ -t / 4 := by
          push_cast; linarith [ht.2.2]
        exact h1.trans ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp).trans_eq
          (Real.rpow_natCast _ _)))
    linarith [show (1 / 2 : ℝ) ^ (n + 1) *
        (18 * 1440 * (4 * ((n : ℝ) + 3)) * (d : ℝ) * (α / S₂) ^ (1 / (d : ℝ))) =
        4 * ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ (n + 1) * K by dsimp only [K]; ring]
  set grid : Set ℝ := Set.range fun k : ℤ => 4 * (k : ℝ)
  have hgrid_null : ν grid = 0 := by
    have hvol0 : volume grid = 0 := (Set.countable_range _).measure_zero volume
    rw [withDensity_apply _ (Set.countable_range _).measurableSet,
      Measure.restrict_eq_zero.2 hvol0, lintegral_zero_measure]
  have hcover : E ⊆ grid ∪ (E ∩ Ioo (-4) 4) ∪
      (⋃ n : ℕ, E ∩ Ioo (4 + 4 * (n : ℝ)) (4 + 4 * ((n : ℝ) + 1))) ∪
      (⋃ n : ℕ, E ∩ Ioo (-(4 + 4 * ((n : ℝ) + 1))) (-(4 + 4 * (n : ℝ)))) := by
    intro t ht
    by_cases hg : t ∈ grid
    · exact Or.inl (Or.inl (Or.inl hg))
    by_cases h1 : -4 < t ∧ t < 4
    · exact Or.inl (Or.inl (Or.inr ⟨ht, h1⟩))
    have ht_ne : ∀ k : ℤ, t ≠ 4 * (k : ℝ) := fun k heq => hg ⟨k, heq.symm⟩
    have ht_ne4 : t ≠ 4 := by simpa using ht_ne 1
    rcases lt_or_gt_of_ne ht_ne4 with hlt4 | hgt4
    · have hltm4 : t < -4 := by
        have hne : t ≠ -4 := by simpa using ht_ne (-1)
        rcases lt_or_gt_of_ne hne with h | h
        · exact h
        · exfalso; exact h1 ⟨h, hlt4⟩
      refine Or.inr (mem_iUnion.2 ?_)
      set n := ⌊(-t - 4) / 4⌋₊
      have hn_le : (n : ℝ) ≤ (-t - 4) / 4 := Nat.floor_le (by linarith)
      have hn_gt : (-t - 4) / 4 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hne_end : t ≠ -(4 + 4 * (n : ℝ)) := by
        have := ht_ne (-(n + 1 : ℤ))
        push_cast at this
        intro heq; apply this; linarith
      refine ⟨n, ht, by linarith, lt_of_le_of_ne (by linarith) hne_end⟩
    · refine Or.inl (Or.inr (mem_iUnion.2 ?_))
      set n := ⌊(t - 4) / 4⌋₊
      have hn_le : (n : ℝ) ≤ (t - 4) / 4 := Nat.floor_le (by linarith)
      have hn_gt : (t - 4) / 4 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hne_end : t ≠ 4 + 4 * (n : ℝ) := by
        have := ht_ne (n + 1 : ℤ)
        push_cast at this
        intro heq; apply this; linarith
      refine ⟨n, ht, lt_of_le_of_ne (by linarith) hne_end.symm, by linarith⟩
  have hsumm : Summable fun n : ℕ => 4 * ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ (n + 1) * K := by
    have h1 : Summable fun n : ℕ => ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ (n + 1) := by
      have ha1 :=
        (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ))
          (by norm_num)).summable.mul_right (1 / 2 : ℝ)
      have ha2 :=
        ((hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).summable.mul_left 3).mul_right (1 / 2 : ℝ)
      exact (ha1.add ha2).congr fun n => by rw [pow_succ]; ring
    exact ((h1.mul_left 4).mul_right K).congr fun n => by ring
  have hsum_r_le : ν.real (⋃ n : ℕ, E ∩ Ioo (4 + 4 * (n : ℝ)) (4 + 4 * ((n : ℝ) + 1))) ≤
      16 * K := by
    have hsr : Summable fun n : ℕ =>
        ν.real (E ∩ Ioo (4 + 4 * (n : ℝ)) (4 + 4 * ((n : ℝ) + 1))) :=
      Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) hright hsumm
    calc ν.real (⋃ n : ℕ, E ∩ Ioo (4 + 4 * (n : ℝ)) (4 + 4 * ((n : ℝ) + 1)))
        ≤ ∑' n : ℕ, ν.real (E ∩ Ioo (4 + 4 * (n : ℝ)) (4 + 4 * ((n : ℝ) + 1))) :=
          measureReal_iUnion_le_tsum ν _ hsr
      _ ≤ ∑' n : ℕ, 4 * ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ (n + 1) * K :=
          Summable.tsum_le_tsum hright hsr hsumm
      _ = 4 * (∑' n : ℕ, ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ (n + 1)) * K := by
          rw [tsum_mul_right]
          congr 1
          rw [← tsum_mul_left]
          congr 1 with n; ring
      _ = 16 * K := by rw [tsum_add_three_mul_half_pow]; ring
  have hsum_l_le : ν.real (⋃ n : ℕ, E ∩ Ioo (-(4 + 4 * ((n : ℝ) + 1))) (-(4 + 4 * (n : ℝ)))) ≤
      16 * K := by
    have hsl : Summable fun n : ℕ =>
        ν.real (E ∩ Ioo (-(4 + 4 * ((n : ℝ) + 1))) (-(4 + 4 * (n : ℝ)))) :=
      Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) hleft hsumm
    calc ν.real (⋃ n : ℕ, E ∩ Ioo (-(4 + 4 * ((n : ℝ) + 1))) (-(4 + 4 * (n : ℝ))))
        ≤ ∑' n : ℕ, ν.real (E ∩ Ioo (-(4 + 4 * ((n : ℝ) + 1))) (-(4 + 4 * (n : ℝ)))) :=
          measureReal_iUnion_le_tsum ν _ hsl
      _ ≤ ∑' n : ℕ, 4 * ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ (n + 1) * K :=
          Summable.tsum_le_tsum hleft hsl hsumm
      _ = 4 * (∑' n : ℕ, ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ (n + 1)) * K := by
          rw [tsum_mul_right]
          congr 1
          rw [← tsum_mul_left]
          congr 1 with n; ring
      _ = 16 * K := by rw [tsum_add_three_mul_half_pow]; ring
  have hgrid_real : ν.real grid = 0 := by simp [measureReal_def, hgrid_null]
  have hE_le : ν.real E ≤ 0 + 8 * K + 16 * K + 16 * K := by
    calc ν.real E
        ≤ ν.real (grid ∪ (E ∩ Ioo (-4) 4) ∪
            (⋃ n : ℕ, E ∩ Ioo (4 + 4 * (n : ℝ)) (4 + 4 * ((n : ℝ) + 1))) ∪
            (⋃ n : ℕ, E ∩ Ioo (-(4 + 4 * ((n : ℝ) + 1))) (-(4 + 4 * (n : ℝ))))) :=
          measureReal_mono hcover
      _ ≤ ν.real (grid ∪ (E ∩ Ioo (-4) 4) ∪
            (⋃ n : ℕ, E ∩ Ioo (4 + 4 * (n : ℝ)) (4 + 4 * ((n : ℝ) + 1)))) +
            ν.real (⋃ n : ℕ, E ∩ Ioo (-(4 + 4 * ((n : ℝ) + 1))) (-(4 + 4 * (n : ℝ)))) :=
          measureReal_union_le _ _
      _ ≤ ν.real (grid ∪ (E ∩ Ioo (-4) 4)) +
            ν.real (⋃ n : ℕ, E ∩ Ioo (4 + 4 * (n : ℝ)) (4 + 4 * ((n : ℝ) + 1))) +
            ν.real (⋃ n : ℕ, E ∩ Ioo (-(4 + 4 * ((n : ℝ) + 1))) (-(4 + 4 * (n : ℝ)))) := by
          linarith [measureReal_union_le (μ := ν) (grid ∪ (E ∩ Ioo (-4) 4))
            (⋃ n : ℕ, E ∩ Ioo (4 + 4 * (n : ℝ)) (4 + 4 * ((n : ℝ) + 1)))]
      _ ≤ ν.real grid + ν.real (E ∩ Ioo (-4) 4) +
            ν.real (⋃ n : ℕ, E ∩ Ioo (4 + 4 * (n : ℝ)) (4 + 4 * ((n : ℝ) + 1))) +
            ν.real (⋃ n : ℕ, E ∩ Ioo (-(4 + 4 * ((n : ℝ) + 1))) (-(4 + 4 * (n : ℝ)))) := by
          linarith [measureReal_union_le (μ := ν) grid (E ∩ Ioo (-4) 4)]
      _ ≤ 0 + 8 * K + 16 * K + 16 * K := by linarith
  calc ν.real E ≤ 40 * K := by linarith
    _ = carberyWrightConst * (d : ℝ) * (α / S₂) ^ (1 / (d : ℝ)) := by
        unfold carberyWrightConst
        dsimp only [K]; ring

/-- **Univariate log-concave Carbery–Wright anti-concentration inequality (homogeneous form)**:
for any 1D log-concave probability density `w`, any polynomial `q : ℝ[X]` of degree at most
`d` (`1 ≤ d`), and any `α ≥ 0`, with `ν = volume.withDensity (ENNReal.ofReal ∘ w)`,
`ν.real {t | |q.eval t| ≤ α} * (√(∫ s, q.eval s ^ 2 ∂ν)) ^ (1 / (d : ℝ)) ≤
  carberyWrightConst * d * α ^ (1 / (d : ℝ))`. -/
theorem measureReal_abs_eval_le_mul_rpow_of_isLogConcaveDensity {w : ℝ → ℝ}
    (hw : IsLogConcaveDensity w) {d : ℕ} (hd : 1 ≤ d) {q : ℝ[X]} (hq : q.natDegree ≤ d)
    {α : ℝ} (hα : 0 ≤ α) :
    let ν := volume.withDensity fun t => ENNReal.ofReal (w t)
    ν.real {t | |q.eval t| ≤ α} * (√(∫ s, q.eval s ^ 2 ∂ν)) ^ (1 / (d : ℝ)) ≤
      carberyWrightConst * (d : ℝ) * α ^ (1 / (d : ℝ)) := by
  intro ν
  have hInt_eq : ∫ s, q.eval s ^ 2 ∂ν = ∫ s, q.eval s ^ 2 * w s := by
    rw [integral_withDensity_eq_integral_toReal_smul (hw.measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hw.logConcave.nonneg s), smul_eq_mul, mul_comm]
  rw [hInt_eq]
  have hnonneg : 0 ≤ ∫ s, q.eval s ^ 2 * w s :=
    integral_nonneg fun s => mul_nonneg (sq_nonneg _) (hw.logConcave.nonneg s)
  rcases hnonneg.eq_or_lt with hzero | hpos
  · have hd_ne : (1 / (d : ℝ)) ≠ 0 := by positivity
    rw [← hzero, Real.sqrt_zero, Real.zero_rpow hd_ne, mul_zero]
    exact mul_nonneg (mul_nonneg carberyWrightConst_pos.le (Nat.cast_nonneg d))
      (Real.rpow_nonneg hα _)
  set M := sSup (range w)
  have hM : 0 < M := hw.sSup_range_pos
  obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := exists_lt_of_lt_csSup (range_nonempty w) (half_lt_self hM)
  set w' := fun u : ℝ => w (t₀ + u / M) / M
  set ν' := volume.withDensity fun u => ENNReal.ofReal (w' u)
  have hw' : IsLogConcaveDensity w' := hw.rescale t₀ hM
  have hw'1 : ∀ u, w' u ≤ 1 := fun u =>
    (div_le_one hM).2 (le_csSup hw.bddAbove_range (mem_range_self _))
  have hw'0 : 1 / 2 ≤ w' 0 := by
    dsimp only [w']
    rw [zero_div, add_zero, le_div_iff₀ hM]
    linarith
  set q' : ℝ[X] := q.comp (C t₀ + C M⁻¹ * X)
  have hq'_eval (u : ℝ) : q'.eval u = q.eval (t₀ + u / M) := by
    simp [q', eval_comp, div_eq_inv_mul]
  have hq'_deg : q'.natDegree ≤ d := by
    calc q'.natDegree ≤ q.natDegree * (C t₀ + C M⁻¹ * X).natDegree := natDegree_comp_le
      _ ≤ q.natDegree * 1 := by
          gcongr
          exact (natDegree_add_le _ _).trans (max_le (by simp)
            (natDegree_mul_le.trans (by simp)))
      _ = q.natDegree := mul_one _
      _ ≤ d := hq
  have hL2_eq : ∫ u, q'.eval u ^ 2 * w' u = ∫ s, q.eval s ^ 2 * w s := by
    simp_rw [hq'_eval]
    have h1 : (fun u : ℝ => q.eval (t₀ + u / M) ^ 2 * w' u) =
        fun u => M⁻¹ * (q.eval (t₀ + M⁻¹ * u) ^ 2 * w (t₀ + M⁻¹ * u)) := by
      funext u; dsimp only [w']; rw [div_eq_inv_mul, div_eq_inv_mul]; ring
    rw [h1, integral_const_mul,
      Measure.integral_comp_mul_left (fun s => q.eval (t₀ + s) ^ 2 * w (t₀ + s)) M⁻¹,
      integral_add_left_eq_self (fun s => q.eval s ^ 2 * w s) t₀,
      inv_inv, abs_of_pos hM, smul_eq_mul, inv_mul_cancel_left₀ hM.ne']
  have hmeas_eq : ν'.real {u | |q'.eval u| ≤ α} = ν.real {t | |q.eval t| ≤ α} := by
    have := hw.isProbabilityMeasure
    have := hw'.isProbabilityMeasure
    have hset_m : MeasurableSet {t : ℝ | |q.eval t| ≤ α} :=
      measurableSet_le q.continuous.abs.measurable measurable_const
    have hset'_m : MeasurableSet {u : ℝ | |q'.eval u| ≤ α} :=
      measurableSet_le q'.continuous.abs.measurable measurable_const
    rw [measureReal_def, measureReal_def, withDensity_apply _ hset'_m, withDensity_apply _ hset_m]
    congr 1
    have h1 :
        ∫⁻ u in {u | |q'.eval u| ≤ α}, ENNReal.ofReal (w' u) =
          ∫⁻ u, ENNReal.ofReal ({u | |q'.eval u| ≤ α}.indicator w' u) := by
      rw [← lintegral_indicator hset'_m]
      congr 1 with u
      by_cases hu : u ∈ {u | |q'.eval u| ≤ α} <;> simp [hu]
    have h2 :
        ∫⁻ t in {t | |q.eval t| ≤ α}, ENNReal.ofReal (w t) =
          ∫⁻ t, ENNReal.ofReal ({t | |q.eval t| ≤ α}.indicator w t) := by
      rw [← lintegral_indicator hset_m]
      congr 1 with t
      by_cases ht : t ∈ {t | |q.eval t| ≤ α} <;> simp [ht]
    rw [h1, h2,
      ← ofReal_integral_eq_lintegral_ofReal (hw'.integrable.indicator hset'_m)
        (Eventually.of_forall fun u => Set.indicator_nonneg (fun _ _ => hw'.logConcave.nonneg _) u),
      ← ofReal_integral_eq_lintegral_ofReal (hw.integrable.indicator hset_m)
        (Eventually.of_forall fun t => Set.indicator_nonneg (fun _ _ => hw.logConcave.nonneg _) t)]
    congr 1
    have hind : (fun u : ℝ => {u | |q'.eval u| ≤ α}.indicator w' u) =
        fun u => M⁻¹ * {t | |q.eval t| ≤ α}.indicator w (t₀ + M⁻¹ * u) := by
      funext u
      by_cases hu : |q.eval (t₀ + M⁻¹ * u)| ≤ α
      · have hu' : |q'.eval u| ≤ α := by simpa [hq'_eval, div_eq_inv_mul] using hu
        simp [hu, hu', w', div_eq_inv_mul]
      · have hu' : ¬ |q'.eval u| ≤ α := by simpa [hq'_eval, div_eq_inv_mul] using hu
        simp [hu, hu']
    rw [hind, integral_const_mul,
      Measure.integral_comp_mul_left (fun s => {t | |q.eval t| ≤ α}.indicator w (t₀ + s)) M⁻¹,
      integral_add_left_eq_self ({t | |q.eval t| ≤ α}.indicator w) t₀,
      inv_inv, abs_of_pos hM, smul_eq_mul, inv_mul_cancel_left₀ hM.ne']
  have hmain := measureReal_abs_eval_le_of_normalized hw' hw'1 hw'0 hd hq'_deg hα (hL2_eq ▸ hpos)
  rw [hmeas_eq, hL2_eq] at hmain
  have hS₂_pos : 0 < √(∫ s, q.eval s ^ 2 * w s) := Real.sqrt_pos.2 hpos
  rw [Real.div_rpow hα hS₂_pos.le, mul_div_assoc'] at hmain
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hS₂_pos _)).1 hmain

/-- **Univariate log-concave Carbery–Wright anti-concentration inequality (`L²`-normalized form)**:
for any 1D log-concave probability density `w`, any polynomial `q : ℝ[X]` of degree at most
`d` (`1 ≤ d`) with positive `L²` norm under `ν = volume.withDensity (ENNReal.ofReal ∘ w)`, and
any `ε ≥ 0`,
`ν.real {t | |q.eval t| ≤ ε * √(∫ s, q.eval s ^ 2 ∂ν)} ≤ carberyWrightConst * d * ε ^ (1 / d)`. -/
theorem measureReal_abs_eval_le_of_isLogConcaveDensity {w : ℝ → ℝ} (hw : IsLogConcaveDensity w)
    {d : ℕ} (hd : 1 ≤ d) {q : ℝ[X]} (hq : q.natDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    (hL2 : 0 < ∫ s, q.eval s ^ 2 ∂(volume.withDensity fun t => ENNReal.ofReal (w t))) :
    let ν := volume.withDensity fun t => ENNReal.ofReal (w t)
    ν.real {t | |q.eval t| ≤ ε * √(∫ s, q.eval s ^ 2 ∂ν)} ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  intro ν
  set S₂ := √(∫ s, q.eval s ^ 2 ∂ν)
  have hS₂_pos : 0 < S₂ := Real.sqrt_pos.2 hL2
  have h := measureReal_abs_eval_le_mul_rpow_of_isLogConcaveDensity hw hd hq
    (mul_nonneg hε hS₂_pos.le)
  rw [Real.mul_rpow hε hS₂_pos.le, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (Real.rpow_pos_of_pos hS₂_pos _)

end UnivariateCarberyWright

end ProbabilityTheory
