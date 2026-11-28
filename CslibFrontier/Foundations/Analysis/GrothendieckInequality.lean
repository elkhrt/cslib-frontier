module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Grothendieck Inequality

This module proves the Gaussian sign-correlation identity and the real Grothendieck inequality with
explicit Krivine constant `π / (2 * log (1 + √2))` for bilinear forms over real inner product
spaces, unconditionally under standard Lean axioms.

## Main definitions

* `CslibFrontier.Foundations.Analysis.realSign`: the `±1`-valued sign function sending nonnegative
  reals to `1` and negative reals to `-1`.
* `CslibFrontier.Foundations.Analysis.krivineConstant`: the explicit constant
  `π / (2 * log (1 + √2))`.

## Main results

* `CslibFrontier.Foundations.Analysis.integral_realSign_inner_mul_stdGaussian`: Gaussian
  sign-correlation identity relating the expectation of `realSign ⟪g, u⟫ * realSign ⟪g, v⟫` under
  the standard Gaussian measure to `(2 / π) * arcsin ⟪u, v⟫`.
* `CslibFrontier.Foundations.Analysis.grothendieck_inequality_real`: real Grothendieck inequality
  bounding `|∑ i, ∑ j, A i j * ⟪u i, v j⟫|` for unit-ball vectors in any real inner product space
  by `krivineConstant * M` from hypercube boundedness `M`.
-/

public section

namespace CslibFrontier.Foundations.Analysis

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix

/-- The `±1`-valued sign function on `ℝ`, sending nonnegative reals to `1` and negative reals
to `-1`. -/
noncomputable def realSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

@[simp]
theorem abs_realSign (t : ℝ) : |realSign t| = 1 := by
  unfold realSign
  split_ifs <;> norm_num

theorem realSign_eq_one_or_neg_one (t : ℝ) : realSign t = 1 ∨ realSign t = -1 := by
  unfold realSign
  split_ifs <;> simp

theorem realSign_mul_pos {r t : ℝ} (hr : 0 < r) : realSign (r * t) = realSign t := by
  unfold realSign
  have h : 0 ≤ r * t ↔ 0 ≤ t := mul_nonneg_iff_right_nonneg_of_pos hr
  simp [h]

theorem realSign_neg_of_ne_zero {t : ℝ} (ht : t ≠ 0) : realSign (-t) = -realSign t := by
  unfold realSign
  by_cases h : 0 ≤ t
  · have hpos : 0 < t := lt_of_le_of_ne h ht.symm
    have hneg : ¬ (0 ≤ -t) := by linarith
    simp [h, hneg]
  · have hpos : 0 ≤ -t := by linarith
    simp [h, hpos]

theorem measurable_realSign : Measurable realSign :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Krivine's constant `π / (2 * log (1 + √2))`. -/
noncomputable def krivineConstant : ℝ :=
  Real.pi / (2 * Real.log (1 + Real.sqrt 2))

/-- The auxiliary parameter `c = log (1 + √2)` satisfying `sinh c = 1` and `0 < c < π / 2`. -/
private noncomputable def krivineParam : ℝ :=
  Real.log (1 + Real.sqrt 2)

private theorem krivineParam_pos : 0 < krivineParam := by
  unfold krivineParam
  apply Real.log_pos
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private theorem sinh_krivineParam : Real.sinh krivineParam = 1 := by
  unfold krivineParam
  rw [Real.sinh_eq]
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  rw [Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by nlinarith
  have hinv : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 :=
    inv_eq_of_mul_eq_one_right hmul
  rw [hinv]
  ring

private theorem krivineParam_lt_pi_div_two : krivineParam < Real.pi / 2 := by
  unfold krivineParam
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  rw [Real.log_lt_iff_lt_exp hpos]
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hexp : 1 + Real.pi / 2 + (Real.pi / 2) ^ 2 / 2 ≤ Real.exp (Real.pi / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ Real.pi / 2 by positivity) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at hsum
    linarith
  nlinarith

/-- Krivine's constant is strictly positive. -/
theorem krivineConstant_pos : 0 < krivineConstant := by
  unfold krivineConstant
  have h1 : 0 < krivineParam := krivineParam_pos
  have h2 : 0 < Real.pi := Real.pi_pos
  unfold krivineParam at h1
  positivity

/-! ### Grothendieck's 2D Gaussian sign-correlation identity -/

/-- The angular integral `∫ φ in (-π/2)..(3π/2), realSign (cos φ) * realSign (cos (φ - θ))`
equals `2π - 4θ` for `θ ∈ [0, π]`. -/
private theorem intervalIntegral_realSign_cos_mul {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    ∫ φ in (-(Real.pi / 2))..(3 * Real.pi / 2),
        realSign (Real.cos φ) * realSign (Real.cos (φ - θ)) =
      2 * Real.pi - 4 * θ := by
  set f : ℝ → ℝ := fun φ ↦ realSign (Real.cos φ) * realSign (Real.cos (φ - θ))
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := by
    intro a b
    have hmeas : Measurable f :=
      (measurable_realSign.comp Real.continuous_cos.measurable).mul
        (measurable_realSign.comp (Real.continuous_cos.comp
          (continuous_id.sub continuous_const)).measurable)
    refine IntegrableOn.intervalIntegrable ?_
    refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const (by simp))
      hmeas.aestronglyMeasurable ?_
    filter_upwards with φ
    simp [f]
  have h12 := intervalIntegral.integral_add_adjacent_intervals
    (hf_int (-(Real.pi / 2)) (θ - Real.pi / 2)) (hf_int (θ - Real.pi / 2) (Real.pi / 2))
  have h123 := intervalIntegral.integral_add_adjacent_intervals
    (hf_int (-(Real.pi / 2)) (Real.pi / 2)) (hf_int (Real.pi / 2) (θ + Real.pi / 2))
  have h1234 := intervalIntegral.integral_add_adjacent_intervals
    (hf_int (-(Real.pi / 2)) (θ + Real.pi / 2)) (hf_int (θ + Real.pi / 2) (3 * Real.pi / 2))
  have hsplit :
      ∫ φ in (-(Real.pi / 2))..(3 * Real.pi / 2), f φ =
        (∫ φ in (-(Real.pi / 2))..(θ - Real.pi / 2), f φ) +
        (∫ φ in (θ - Real.pi / 2)..(Real.pi / 2), f φ) +
        (∫ φ in (Real.pi / 2)..(θ + Real.pi / 2), f φ) +
        (∫ φ in (θ + Real.pi / 2)..(3 * Real.pi / 2), f φ) := by
    linarith
  rw [hsplit]
  have hI1 : ∫ φ in (-(Real.pi / 2))..(θ - Real.pi / 2), f φ = -θ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hcongr : Set.EqOn f (fun _ ↦ (-1 : ℝ)) (Set.Ioo (-(Real.pi / 2)) (θ - Real.pi / 2)) := by
      intro φ hφ
      have hc1 : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨hφ.1, by linarith [hφ.2]⟩
      have hc2 : Real.cos (φ - θ) < 0 := by
        have hcos : Real.cos (φ - θ) = -Real.cos (φ - θ + Real.pi) := by
          rw [Real.cos_add_pi]; ring
        rw [hcos]
        have hpos : 0 < Real.cos (φ - θ + Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
        linarith
      simp only [f, realSign, le_of_lt hc1, ite_true, not_le.mpr hc2, ite_false, mul_neg_one]
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
      MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    simp only [smul_eq_mul]
    ring
  have hI2 : ∫ φ in (θ - Real.pi / 2)..(Real.pi / 2), f φ = Real.pi - θ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hcongr : Set.EqOn f (fun _ ↦ (1 : ℝ)) (Set.Ioo (θ - Real.pi / 2) (Real.pi / 2)) := by
      intro φ hφ
      have hc1 : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
      have hc2 : 0 < Real.cos (φ - θ) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      simp only [f, realSign, le_of_lt hc1, le_of_lt hc2, ite_true, mul_one]
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
      MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    simp only [smul_eq_mul]
    ring
  have hI3 : ∫ φ in (Real.pi / 2)..(θ + Real.pi / 2), f φ = -θ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hcongr : Set.EqOn f (fun _ ↦ (-1 : ℝ)) (Set.Ioo (Real.pi / 2) (θ + Real.pi / 2)) := by
      intro φ hφ
      have hc1 : Real.cos φ < 0 := by
        have hcos : Real.cos φ = -Real.cos (φ - Real.pi) := by
          rw [Real.cos_sub_pi]; ring
        rw [hcos]
        have hpos : 0 < Real.cos (φ - Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
        linarith
      have hc2 : 0 < Real.cos (φ - θ) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      simp only [f, realSign, not_le.mpr hc1, le_of_lt hc2, ite_true, ite_false, neg_one_mul]
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
      MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    simp only [smul_eq_mul]
    ring
  have hI4 : ∫ φ in (θ + Real.pi / 2)..(3 * Real.pi / 2), f φ = Real.pi - θ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hcongr : Set.EqOn f (fun _ ↦ (1 : ℝ)) (Set.Ioo (θ + Real.pi / 2) (3 * Real.pi / 2)) := by
      intro φ hφ
      have hc1 : Real.cos φ < 0 := by
        have hcos : Real.cos φ = -Real.cos (φ - Real.pi) := by
          rw [Real.cos_sub_pi]; ring
        rw [hcos]
        have hpos : 0 < Real.cos (φ - Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
        linarith
      have hc2 : Real.cos (φ - θ) < 0 := by
        have hcos : Real.cos (φ - θ) = -Real.cos (φ - θ - Real.pi) := by
          rw [Real.cos_sub_pi]; ring
        rw [hcos]
        have hpos : 0 < Real.cos (φ - θ - Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
        linarith
      simp only [f, realSign, not_le.mpr hc1, not_le.mpr hc2, ite_false]
      norm_num
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
      MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    simp only [smul_eq_mul]
    ring
  rw [hI1, hI2, hI3, hI4]
  ring

/-- The 1D radial Gaussian integral `∫ r in Ioi 0, r * exp (-r² / 2) = 1`. -/
private theorem integral_Ioi_mul_exp_neg_sq_div_two :
    ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(r ^ 2) / 2) = 1 := by
  have hcont : Continuous (fun x : ℝ ↦ -Real.exp (-(x ^ 2) / 2)) := by fun_prop
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-(x ^ 2) / 2)) (r * Real.exp (-(r ^ 2) / 2)) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2) (-r) r := by
      have := (hasDerivAt_pow 2 r).neg.div_const (2 : ℝ)
      convert this using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2))
        (Real.exp (-(r ^ 2) / 2) * (-r)) r :=
      (Real.hasDerivAt_exp _).comp r h1
    have h3 := h2.neg
    convert h3 using 1
    ring
  have htend : Filter.Tendsto (fun x : ℝ ↦ -Real.exp (-(x ^ 2) / 2)) Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun x : ℝ ↦ -(x ^ 2) / 2) Filter.atTop Filter.atBot := by
      have hsq : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num)
      have hdiv : Filter.Tendsto (fun x : ℝ ↦ x ^ 2 / 2) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_div_const (by norm_num) hsq
      exact (Filter.tendsto_neg_atTop_atBot.comp hdiv).congr fun x ↦ by
        simp [neg_div]
    simpa using (Real.tendsto_exp_atBot.comp hlim).neg
  have hint : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-(r ^ 2) / 2)) (Set.Ioi 0) volume := by
    refine integrableOn_Ioi_deriv_of_nonneg (g := fun x : ℝ ↦ -Real.exp (-(x ^ 2) / 2))
      (a := 0) hcont.continuousWithinAt (fun x hx ↦ hderiv x (le_of_lt hx)) ?_ htend
    intro x hx
    have : (0 : ℝ) < x := hx
    positivity
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun x : ℝ ↦ -Real.exp (-(x ^ 2) / 2))
    (f' := fun r : ℝ ↦ r * Real.exp (-(r ^ 2) / 2)) (a := 0) (m := 0)
    hcont.continuousWithinAt (fun x hx ↦ hderiv x (le_of_lt hx)) hint htend
  simpa using hval

/-- Two-dimensional Gaussian sign-correlation identity for `θ ∈ [0, π]`. -/
private theorem integral_realSign_gaussian2d {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    ∫ p : ℝ × ℝ,
        realSign p.1 * realSign (Real.cos θ * p.1 + Real.sin θ * p.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      1 - 2 * θ / Real.pi := by
  let g : ℝ × ℝ → ℝ := fun p ↦ realSign p.1 * realSign (Real.cos θ * p.1 + Real.sin θ * p.2)
  have hg_meas : Measurable g :=
    (measurable_realSign.comp measurable_fst).mul
      (measurable_realSign.comp ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd)))
  have hg_int_prod : Integrable g ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrable_const _)
      hg_meas.aestronglyMeasurable ?_
    filter_upwards with p
    simp [g]
  have hpdf_mul : ∀ x y : ℝ, gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y =
      (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
    intro x y
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hexp : -(x ^ 2) / 2 + -(y ^ 2) / 2 = -(x ^ 2 + y ^ 2) / 2 := by ring
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2))
          = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
              (Real.exp (-(x ^ 2) / 2) * Real.exp (-(y ^ 2) / 2)) := by ring
      _ = (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
          rw [hsqrt, ← Real.exp_add, hexp]
  have hdens_eq : ∫ p : ℝ × ℝ, g p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ p : ℝ × ℝ, ((2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) * g p := by
    rw [integral_prod _ hg_int_prod]
    have h1 : ∀ x : ℝ, ∫ y : ℝ, g (x, y) ∂(gaussianReal 0 1) =
        ∫ y : ℝ, gaussianPDFReal 0 1 y * g (x, y) := by
      intro x
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
          (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]
    simp_rw [h1]
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
    have h2 : ∫ x : ℝ, (gaussianPDF 0 1 x).toReal • ∫ y : ℝ, gaussianPDFReal 0 1 y * g (x, y) =
        ∫ x : ℝ, ∫ y : ℝ, ((2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2)) * g (x, y) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [← mul_assoc, hpdf_mul x y]
    rw [h2]
    have hint2 : Integrable
        (fun p : ℝ × ℝ ↦ ((2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) * g p)
        (volume.prod volume) := by
      have hint_base :
          Integrable (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2)
            (volume.prod volume) :=
        (integrable_gaussianPDFReal 0 1).mul_prod (integrable_gaussianPDFReal 0 1)
      refine Integrable.mono' hint_base
        ((Measurable.mul (by fun_prop) hg_meas).aestronglyMeasurable) ?_
      filter_upwards with p
      have hbd : |g p| = 1 := by simp [g]
      rw [Real.norm_eq_abs, abs_mul, hbd, mul_one,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ _), hpdf_mul p.1 p.2]
    exact (integral_prod _ hint2).symm
  change ∫ p : ℝ × ℝ, g p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = _
  rw [hdens_eq, ← integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  have hrew : Set.EqOn
      (fun p : ℝ × ℝ ↦ p.1 • (((2 * Real.pi)⁻¹ *
          Real.exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) / 2)) *
          g (polarCoord.symm p)))
      (fun p : ℝ × ℝ ↦ (p.1 * Real.exp (-(p.1 ^ 2) / 2)) *
        ((2 * Real.pi)⁻¹ * (realSign (Real.cos p.2) * realSign (Real.cos (p.2 - θ)))))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    intro ⟨r, φ⟩ ⟨hr, _⟩
    have hrpos : 0 < r := hr
    have hsymm : polarCoord.symm (r, φ) = (r * Real.cos φ, r * Real.sin φ) := rfl
    simp only [g, hsymm, smul_eq_mul]
    have hsq : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      have := Real.cos_sq_add_sin_sq φ
      nlinarith
    have hsub : Real.cos θ * (r * Real.cos φ) + Real.sin θ * (r * Real.sin φ) =
        r * Real.cos (φ - θ) := by
      rw [Real.cos_sub]
      ring
    rw [hsq, hsub, realSign_mul_pos hrpos, realSign_mul_pos hrpos]
    ring
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hrew,
    Measure.volume_eq_prod]
  rw [MeasureTheory.setIntegral_prod_mul
      (f := fun r : ℝ ↦ r * Real.exp (-(r ^ 2) / 2))
      (g := fun φ : ℝ ↦ (2 * Real.pi)⁻¹ * (realSign (Real.cos φ) * realSign (Real.cos (φ - θ)))),
    integral_Ioi_mul_exp_neg_sq_div_two, one_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hper : Function.Periodic
      (fun φ : ℝ ↦ realSign (Real.cos φ) * realSign (Real.cos (φ - θ))) (2 * Real.pi) := by
    intro φ
    have h1 : Real.cos (φ + 2 * Real.pi) = Real.cos φ := Real.cos_add_two_pi φ
    have h2 : Real.cos (φ + 2 * Real.pi - θ) = Real.cos (φ - θ) := by
      rw [show φ + 2 * Real.pi - θ = (φ - θ) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    simp [h1, h2]
  have hshift :
      ∫ φ in (-Real.pi)..Real.pi, realSign (Real.cos φ) * realSign (Real.cos (φ - θ)) =
        ∫ φ in (-(Real.pi / 2))..(3 * Real.pi / 2),
          realSign (Real.cos φ) * realSign (Real.cos (φ - θ)) := by
    have h1 := hper.intervalIntegral_add_eq (t := -Real.pi) (s := -(Real.pi / 2))
    convert h1 using 2 <;> ring
  rw [hshift, intervalIntegral_realSign_cos_mul hθ0 hθπ]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp
  ring

/-- **Grothendieck's Gaussian sign-correlation identity**: for any unit vectors `u, v` in a
finite-dimensional real inner product space `E`,
`∫ g, realSign ⟪g, u⟫_ℝ * realSign ⟪g, v⟫_ℝ ∂(stdGaussian E) = (2 / π) * arcsin ⟪u, v⟫_ℝ`. -/
theorem integral_realSign_inner_mul_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∫ g : E, realSign ⟪g, u⟫_ℝ * realSign ⟪g, v⟫_ℝ ∂(stdGaussian E) =
      (2 / Real.pi) * Real.arcsin ⟪u, v⟫_ℝ := by
  classical
  have hc_abs : |⟪u, v⟫_ℝ| ≤ 1 := by
    simpa [hu, hv] using abs_real_inner_le_norm u v
  have hc_mem : ⟪u, v⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hc_abs
  have harcsin : 1 - 2 * Real.arccos ⟪u, v⟫_ℝ / Real.pi = (2 / Real.pi) * Real.arcsin ⟪u, v⟫_ℝ := by
    have hsum : Real.arccos ⟪u, v⟫_ℝ = Real.pi / 2 - Real.arcsin ⟪u, v⟫_ℝ := by
      have h1 : Real.cos (Real.pi / 2 - Real.arcsin ⟪u, v⟫_ℝ) = ⟪u, v⟫_ℝ := by
        rw [Real.cos_pi_div_two_sub, Real.sin_arcsin hc_mem.1 hc_mem.2]
      conv_lhs => rw [← h1]
      rw [Real.arccos_cos]
      · linarith [Real.arcsin_le_pi_div_two ⟪u, v⟫_ℝ]
      · linarith [Real.neg_pi_div_two_le_arcsin ⟪u, v⟫_ℝ]
    rw [hsum]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp
    ring
  set w₀ := v - ⟪u, v⟫_ℝ • u
  have hwu : ⟪w₀, u⟫_ℝ = 0 := by
    dsimp only [w₀]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
      real_inner_comm]
    ring
  have hw₀_sq : ‖w₀‖ ^ 2 = 1 - ⟪u, v⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w₀, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, hv, conj_trivial, one_pow, mul_one]
    rw [real_inner_comm u v]
    ring
  by_cases hw : w₀ = 0
  · have hv_eq : v = ⟪u, v⟫_ℝ • u := sub_eq_zero.mp hw
    have hc_sq : ⟪u, v⟫_ℝ ^ 2 = 1 := by
      have h0 : ‖w₀‖ ^ 2 = 0 := by simp [hw]
      linarith
    have hc_cases : ⟪u, v⟫_ℝ = 1 ∨ ⟪u, v⟫_ℝ = -1 := sq_eq_one_iff.mp hc_sq
    have horth : Orthonormal ℝ ((↑) : ({u} : Finset E) → E) := by
      rw [orthonormal_iff_ite]
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      simp only [Finset.mem_singleton] at ha hb
      subst ha hb
      simp [hu]
    obtain ⟨U, b, huU, hb⟩ := horth.exists_orthonormalBasis_extension
    have hu_mem : u ∈ U := huU (Finset.mem_singleton_self u)
    let iu : U := ⟨u, hu_mem⟩
    have hbu : b iu = u := by simpa [iu] using congrFun hb iu
    rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map]
    · have hinner_u : ∀ x : U → ℝ, ⟪∑ i : U, x i • b i, u⟫_ℝ = x iu := by
        intro x
        rw [← hbu, sum_inner]
        simp_rw [real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal]
        simp
      have hinner_v : ∀ x : U → ℝ, ⟪∑ i : U, x i • b i, v⟫_ℝ = ⟪u, v⟫_ℝ * x iu := by
        intro x
        conv_lhs => rw [hv_eq]
        rw [inner_smul_right, hinner_u]
      simp_rw [hinner_u, hinner_v]
      have hmp : MeasurePreserving (fun x : U → ℝ ↦ x iu)
          (Measure.pi fun _ : U ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
        measurePreserving_eval (fun _ : U ↦ gaussianReal 0 1) iu
      have h1d : ∫ x : U → ℝ, realSign (x iu) * realSign (⟪u, v⟫_ℝ * x iu)
            ∂(Measure.pi fun _ : U ↦ gaussianReal 0 1) =
          ∫ t : ℝ, realSign t * realSign (⟪u, v⟫_ℝ * t) ∂(gaussianReal 0 1) := by
        symm
        conv_lhs => rw [← hmp.map_eq]
        rw [integral_map hmp.measurable.aemeasurable]
        exact (measurable_realSign.mul
          (measurable_realSign.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
      rw [h1d]
      rcases hc_cases with hc1 | hcm1
      · rw [hc1]
        have hconst : ∀ t : ℝ, realSign t * realSign (1 * t) = 1 := by
          intro t
          rw [one_mul, ← sq, ← sq_abs, abs_realSign, one_pow]
        simp_rw [hconst]
        simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
          Real.arcsin_one]
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp
      · rw [hcm1]
        have hae : (fun t : ℝ ↦ realSign t * realSign (-1 * t)) =ᵐ[gaussianReal 0 1]
            (fun _ : ℝ ↦ (-1 : ℝ)) := by
          have h0 : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
            rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
              MeasureTheory.withDensity_apply _ (measurableSet_singleton 0)]
            simp
          filter_upwards [compl_mem_ae_iff.mpr h0] with t ht
          have ht0 : t ≠ 0 := ht
          rw [neg_one_mul, realSign_neg_of_ne_zero ht0, mul_neg, ← sq, ← sq_abs, abs_realSign,
            one_pow]
        rw [integral_congr_ae hae]
        simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
          Real.arcsin_neg, Real.arcsin_one]
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp
    · exact Measurable.aemeasurable (by fun_prop)
    · exact ((measurable_realSign.comp (continuous_id.inner continuous_const).measurable).mul
        (measurable_realSign.comp
          (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
  · have hw_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw
    set w := ‖w₀‖⁻¹ • w₀
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hw_pos)]
    have huw : ⟪u, w⟫_ℝ = 0 := by
      rw [inner_smul_right, real_inner_comm, hwu, mul_zero]
    have huv_ne : u ≠ w := by
      intro heq
      have : ⟪u, w⟫_ℝ = 1 := by rw [← heq, real_inner_self_eq_norm_sq, hu, one_pow]
      linarith
    have horth : Orthonormal ℝ ((↑) : ({u, w} : Finset E) → E) := by
      rw [orthonormal_iff_ite]
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · simp [hu]
      · simp [huw, huv_ne]
      · simp [real_inner_comm, huw, huv_ne.symm]
      · simp [hw_norm]
    obtain ⟨U, b, huwU, hb⟩ := horth.exists_orthonormalBasis_extension
    let iu : U := ⟨u, huwU (Finset.mem_insert_self u {w})⟩
    let iw : U := ⟨w, huwU (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))⟩
    have hbu : b iu = u := by simpa [iu] using congrFun hb iu
    have hbw : b iw = w := by simpa [iw] using congrFun hb iw
    have hi_ne : iu ≠ iw := fun h ↦ huv_ne (congrArg Subtype.val h)
    have hθ_cos : Real.cos (Real.arccos ⟪u, v⟫_ℝ) = ⟪u, v⟫_ℝ :=
      Real.cos_arccos hc_mem.1 hc_mem.2
    have hθ_sin : Real.sin (Real.arccos ⟪u, v⟫_ℝ) = ‖w₀‖ := by
      rw [Real.sin_arccos, ← hw₀_sq, Real.sqrt_sq (norm_nonneg w₀)]
    have hv_decomp : v = Real.cos (Real.arccos ⟪u, v⟫_ℝ) • u +
        Real.sin (Real.arccos ⟪u, v⟫_ℝ) • w := by
      rw [hθ_cos, hθ_sin]
      simp only [w, smul_smul, mul_inv_cancel₀ (ne_of_gt hw_pos), one_smul, w₀]
      abel
    rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map]
    · have hinner_u : ∀ x : U → ℝ, ⟪∑ i : U, x i • b i, u⟫_ℝ = x iu := by
        intro x
        rw [← hbu, sum_inner]
        simp_rw [real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal]
        simp
      have hinner_w : ∀ x : U → ℝ, ⟪∑ i : U, x i • b i, w⟫_ℝ = x iw := by
        intro x
        rw [← hbw, sum_inner]
        simp_rw [real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal]
        simp
      have hinner_v : ∀ x : U → ℝ,
          ⟪∑ i : U, x i • b i, v⟫_ℝ =
            Real.cos (Real.arccos ⟪u, v⟫_ℝ) * x iu +
              Real.sin (Real.arccos ⟪u, v⟫_ℝ) * x iw := by
        intro x
        conv_lhs => rw [hv_decomp]
        rw [inner_add_right, inner_smul_right, inner_smul_right, hinner_u, hinner_w]
      simp_rw [hinner_u, hinner_v]
      have hmp : MeasurePreserving (fun x : U → ℝ ↦ (x iu, x iw))
          (Measure.pi fun _ : U ↦ gaussianReal 0 1)
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
        let p : U → Prop := fun s ↦ s = iu ∨ s = iw
        have hS1 : MeasurePreserving
            (fun (x : U → ℝ) (s : Subtype p) ↦ x s.1)
            (Measure.pi fun _ : U ↦ gaussianReal 0 1)
            (Measure.pi fun _ : Subtype p ↦ gaussianReal 0 1) :=
          measurePreserving_fst.comp
            (measurePreserving_piEquivPiSubtypeProd (fun _ : U ↦ gaussianReal 0 1) p)
        let e : Subtype p ≃ Fin 2 :=
          { toFun := fun s ↦ if s.1 = iu then 0 else 1
            invFun := fun k ↦ if k = 0 then ⟨iu, Or.inl rfl⟩ else ⟨iw, Or.inr rfl⟩
            left_inv := fun ⟨s, hs⟩ ↦ by
              rcases hs with rfl | rfl
              · simp
              · simp [hi_ne.symm]
            right_inv := fun k ↦ by
              fin_cases k
              · simp
              · simp [hi_ne.symm] }
        have hS2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) e)
            (Measure.pi fun _ : Subtype p ↦ gaussianReal 0 1)
            (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
          simpa using measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ gaussianReal 0 1) e
        have hS3 : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))
            (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
            ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
          measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)
        have hcomp := (hS3.comp hS2).comp hS1
        have hfun : (fun x : U → ℝ ↦ (x iu, x iw)) =
            (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)) ∘
              (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) e) ∘
              (fun (x : U → ℝ) (s : Subtype p) ↦ x s.1) := by
          funext x
          have he0 : e ⟨iu, Or.inl rfl⟩ = 0 := by simp [e]
          have he1 : e ⟨iw, Or.inr rfl⟩ = 1 := by simp [e, hi_ne.symm]
          apply Prod.ext
          · change x iu = (Equiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) e) (fun s ↦ x s.1) 0
            rw [← he0, Equiv.piCongrLeft_apply_apply]
          · change x iw = (Equiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) e) (fun s ↦ x s.1) 1
            rw [← he1, Equiv.piCongrLeft_apply_apply]
        rwa [hfun]
      have h2d : ∫ x : U → ℝ,
            realSign (x iu) *
              realSign (Real.cos (Real.arccos ⟪u, v⟫_ℝ) * x iu +
                Real.sin (Real.arccos ⟪u, v⟫_ℝ) * x iw)
            ∂(Measure.pi fun _ : U ↦ gaussianReal 0 1) =
          ∫ p : ℝ × ℝ,
            realSign p.1 *
              realSign (Real.cos (Real.arccos ⟪u, v⟫_ℝ) * p.1 +
                Real.sin (Real.arccos ⟪u, v⟫_ℝ) * p.2)
            ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
        symm
        conv_lhs => rw [← hmp.map_eq]
        rw [integral_map hmp.measurable.aemeasurable]
        exact ((measurable_realSign.comp measurable_fst).mul
          (measurable_realSign.comp ((measurable_const.mul measurable_fst).add
            (measurable_const.mul measurable_snd)))).aestronglyMeasurable
      rw [h2d, integral_realSign_gaussian2d (Real.arccos_nonneg _) (Real.arccos_le_pi _), harcsin]
    · exact Measurable.aemeasurable (by fun_prop)
    · exact ((measurable_realSign.comp (continuous_id.inner continuous_const).measurable).mul
        (measurable_realSign.comp
          (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable

/-! ### Krivine's real Grothendieck inequality -/

/-- The Hadamard `k`-th power of a real positive semidefinite matrix is positive semidefinite. -/
private theorem posSemidef_hadamard_pow {α : Type*} [Finite α] {M : Matrix α α ℝ}
    (hM : M.PosSemidef) (k : ℕ) :
    (Matrix.of fun a b ↦ M a b ^ k).PosSemidef := by
  let _ : Fintype α := Fintype.ofFinite α
  induction k with
  | zero =>
    have h1 : (Matrix.of fun (_ _ : α) ↦ (1 : ℝ)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; simp, fun x ↦ ?_⟩
      have hsum : star x ⬝ᵥ ((Matrix.of fun (_ _ : α) ↦ (1 : ℝ)) *ᵥ x) = (∑ i : α, x i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply, one_mul, sq,
          Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hsum]
      exact sq_nonneg _
    simpa using h1
  | succ k ih =>
    have hmul : (Matrix.of fun a b ↦ M a b ^ (k + 1)) =
        (Matrix.of fun a b ↦ M a b ^ k).hadamard M := by
      ext a b
      simp [Matrix.hadamard, pow_succ]
    rw [hmul]
    exact ih.hadamard hM

/-- Krivine's lifting lemma: given unit vectors `u : ι → H`, `v : κ → H` in a real inner product
space, there exist unit vectors `ũ : ι → EuclideanSpace ℝ (ι ⊕ κ)` and
`ṽ : κ → EuclideanSpace ℝ (ι ⊕ κ)` with `⟪ũ i, ṽ j⟫_ℝ = sin (c * ⟪u i, v j⟫_ℝ)`. -/
private theorem exists_krivine_unit_vectors
    {ι κ H : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : ι → H) (v : κ → H) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ∃ (u' : ι → EuclideanSpace ℝ (ι ⊕ κ)) (v' : κ → EuclideanSpace ℝ (ι ⊕ κ)),
      (∀ i, ‖u' i‖ = 1) ∧ (∀ j, ‖v' j‖ = 1) ∧
      ∀ i j, ⟪u' i, v' j⟫_ℝ = Real.sin (krivineParam * ⟪u i, v j⟫_ℝ) := by
  classical
  let c := krivineParam
  let G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.of fun a b ↦
    match a, b with
    | Sum.inl i, Sum.inl i' => Real.sinh (c * ⟪u i, u i'⟫_ℝ)
    | Sum.inr j, Sum.inr j' => Real.sinh (c * ⟪v j, v j'⟫_ℝ)
    | Sum.inl i, Sum.inr j => Real.sin (c * ⟪u i, v j⟫_ℝ)
    | Sum.inr j, Sum.inl i => Real.sin (c * ⟪u i, v j⟫_ℝ)
  have hG_herm : G.IsHermitian := by
    ext a b
    cases a <;> cases b <;> simp [G, real_inner_comm]
  have hG_psd : G.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hG_herm, fun x ↦ ?_⟩
    let term : ℕ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fun k ↦
      let w : ι ⊕ κ → H := Sum.elim u (fun j ↦ ((-1 : ℝ) ^ k) • v j)
      let M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.of fun a b ↦ ⟪w a, w b⟫_ℝ
      (c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) •
        (Matrix.of fun a b ↦ M a b ^ (2 * k + 1))
    have hterm_psd : ∀ k, (term k).PosSemidef := by
      intro k
      let w : ι ⊕ κ → H := Sum.elim u (fun j ↦ ((-1 : ℝ) ^ k) • v j)
      have hM : (Matrix.of fun a b ↦ ⟪w a, w b⟫_ℝ).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by ext a b; simp [real_inner_comm], fun y ↦ ?_⟩
        have hq : star y ⬝ᵥ ((Matrix.of fun a b ↦ ⟪w a, w b⟫_ℝ) *ᵥ y) =
            ‖∑ a : ι ⊕ κ, y a • w a‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply,
            Finset.mul_sum, inner_sum, real_inner_smul_left, real_inner_smul_right]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          ring
        rw [hq]
        exact sq_nonneg _
      have hpow := posSemidef_hadamard_pow hM (2 * k + 1)
      have hcoeff : 0 ≤ c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
        have hc0 : 0 ≤ c := le_of_lt krivineParam_pos
        positivity
      exact hpow.smul hcoeff
    have hquad_nonneg : ∀ N : ℕ, 0 ≤ ∑ k ∈ range N, star x ⬝ᵥ ((term k) *ᵥ x) :=
      fun N ↦ Finset.sum_nonneg fun k _ ↦
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hterm_psd k)).2 x
    have hconv_entry : ∀ a b : ι ⊕ κ,
        HasSum (fun k : ℕ ↦ term k a b) (G a b) := by
      intro a b
      cases a with
      | inl i =>
        cases b with
        | inl i' =>
          have h := Real.hasSum_sinh (c * ⟪u i, u i'⟫_ℝ)
          refine h.congr_fun fun k ↦ ?_
          simp only [term, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Sum.elim_inl]
          rw [mul_pow]
          ring
        | inr j =>
          have h := Real.hasSum_sin (c * ⟪u i, v j⟫_ℝ)
          refine h.congr_fun fun k ↦ ?_
          simp only [term, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Sum.elim_inl,
            Sum.elim_inr, inner_smul_right]
          have hneg : ((-1 : ℝ) ^ k) ^ (2 * k + 1) = (-1 : ℝ) ^ k := by
            rw [← pow_mul, mul_comm k (2 * k + 1), pow_mul]
            have hodd : ((-1 : ℝ) ^ (2 * k + 1)) = -1 := by simp [pow_add, pow_mul]
            rw [hodd]
          rw [mul_pow, hneg, mul_pow]
          ring
      | inr j =>
        cases b with
        | inl i =>
          have h := Real.hasSum_sin (c * ⟪u i, v j⟫_ℝ)
          refine h.congr_fun fun k ↦ ?_
          simp only [term, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Sum.elim_inl,
            Sum.elim_inr, real_inner_smul_left, real_inner_comm (v j) (u i)]
          have hneg : ((-1 : ℝ) ^ k) ^ (2 * k + 1) = (-1 : ℝ) ^ k := by
            rw [← pow_mul, mul_comm k (2 * k + 1), pow_mul]
            have hodd : ((-1 : ℝ) ^ (2 * k + 1)) = -1 := by simp [pow_add, pow_mul]
            rw [hodd]
          rw [mul_pow, hneg, mul_pow]
          ring
        | inr j' =>
          have h := Real.hasSum_sinh (c * ⟪v j, v j'⟫_ℝ)
          refine h.congr_fun fun k ↦ ?_
          simp only [term, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Sum.elim_inr,
            real_inner_smul_left, inner_smul_right]
          have hsq : ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]
            norm_num
          have hrew : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * ⟪v j, v j'⟫_ℝ) = ⟪v j, v j'⟫_ℝ := by
            rw [← mul_assoc, hsq, one_mul]
          rw [hrew, mul_pow]
          ring
    have hquad_sum : HasSum (fun k : ℕ ↦ star x ⬝ᵥ ((term k) *ᵥ x)) (star x ⬝ᵥ (G *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine hasSum_sum fun a _ ↦ hasSum_sum fun b _ ↦ ?_
      have h := (hconv_entry a b).mul_left (x a * x b)
      convert h using 1
      · funext k; ring
      · ring
    exact ge_of_tendsto hquad_sum.tendsto_sum_nat (Filter.Eventually.of_forall hquad_nonneg)
  have heig_nonneg : ∀ r : ι ⊕ κ, 0 ≤ hG_herm.eigenvalues r :=
    hG_herm.posSemidef_iff_eigenvalues_nonneg.mp hG_psd
  let z : ι ⊕ κ → EuclideanSpace ℝ (ι ⊕ κ) := fun a ↦
    WithLp.toLp 2 fun r ↦ Real.sqrt (hG_herm.eigenvalues r) * hG_herm.eigenvectorBasis r a
  have hz_inner : ∀ a b : ι ⊕ κ, ⟪z a, z b⟫_ℝ = G a b := by
    intro a b
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, z]
    have hstep : ∑ r : ι ⊕ κ,
        (Real.sqrt (hG_herm.eigenvalues r) * hG_herm.eigenvectorBasis r b) *
          (Real.sqrt (hG_herm.eigenvalues r) * hG_herm.eigenvectorBasis r a) =
        ∑ r : ι ⊕ κ,
          hG_herm.eigenvectorBasis r a *
            (hG_herm.eigenvalues r * hG_herm.eigenvectorBasis r b) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsq : Real.sqrt (hG_herm.eigenvalues r) * Real.sqrt (hG_herm.eigenvalues r) =
          hG_herm.eigenvalues r := Real.mul_self_sqrt (heig_nonneg r)
      calc
        (Real.sqrt (hG_herm.eigenvalues r) * hG_herm.eigenvectorBasis r b) *
            (Real.sqrt (hG_herm.eigenvalues r) * hG_herm.eigenvectorBasis r a)
            = (Real.sqrt (hG_herm.eigenvalues r) * Real.sqrt (hG_herm.eigenvalues r)) *
                (hG_herm.eigenvectorBasis r a * hG_herm.eigenvectorBasis r b) := by ring
        _ = hG_herm.eigenvectorBasis r a *
              (hG_herm.eigenvalues r * hG_herm.eigenvectorBasis r b) := by rw [hsq]; ring
    rw [hstep]
    have hspec := congrFun (congrFun hG_herm.spectral_theorem a) b
    simpa [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_apply, mul_assoc] using hspec.symm
  refine ⟨fun i ↦ z (Sum.inl i), fun j ↦ z (Sum.inr j), ?_, ?_, ?_⟩
  · intro i
    have hsq : ‖z (Sum.inl i)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hz_inner]
      simp only [G, Matrix.of_apply, real_inner_self_eq_norm_sq, hu i, one_pow, mul_one, c,
        sinh_krivineParam]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (z (Sum.inl i))])
  · intro j
    have hsq : ‖z (Sum.inr j)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hz_inner]
      simp only [G, Matrix.of_apply, real_inner_self_eq_norm_sq, hv j, one_pow, mul_one, c,
        sinh_krivineParam]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (z (Sum.inr j))])
  · intro i j
    rw [hz_inner]
    rfl

/-- **Krivine's real Grothendieck inequality** (unit-sphere form): for any finite real matrix `A`,
any real inner product space `H`, and any unit vectors `u : ι → H`, `v : κ → H`, if
`|∑ i, ∑ j, A i j * x i * y j| ≤ M` for all `x : ι → {-1, 1}` and `y : κ → {-1, 1}`, then
`|∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ| ≤ krivineConstant * M`. -/
theorem grothendieck_inequality_real_of_norm_eq_one
    {ι κ H : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Matrix ι κ ℝ) {M : ℝ}
    (hM : ∀ (x : ι → ℝ) (y : κ → ℝ),
      (∀ i, x i = 1 ∨ x i = -1) → (∀ j, y j = 1 ∨ y j = -1) →
      |∑ i, ∑ j, A i j * x i * y j| ≤ M)
    (u : ι → H) (v : κ → H) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    |∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ| ≤ krivineConstant * M := by
  classical
  obtain ⟨u', v', hu', hv', hinner⟩ := exists_krivine_unit_vectors u v hu hv
  let E := EuclideanSpace ℝ (ι ⊕ κ)
  have hid : ∀ i j,
      ∫ g : E, realSign ⟪g, u' i⟫_ℝ * realSign ⟪g, v' j⟫_ℝ ∂(stdGaussian E) =
        (2 * krivineParam / Real.pi) * ⟪u i, v j⟫_ℝ := by
    intro i j
    rw [integral_realSign_inner_mul_stdGaussian (hu' i) (hv' j), hinner i j]
    have hc_le : |krivineParam * ⟪u i, v j⟫_ℝ| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos krivineParam_pos]
      have h1 : |⟪u i, v j⟫_ℝ| ≤ 1 := by
        simpa [hu i, hv j] using abs_real_inner_le_norm (u i) (v j)
      have h2 := le_of_lt krivineParam_lt_pi_div_two
      nlinarith [krivineParam_pos]
    rw [Real.arcsin_sin (abs_le.mp hc_le).1 (abs_le.mp hc_le).2]
    ring
  have hint_ij : ∀ i j,
      Integrable (fun g : E ↦ A i j * (realSign ⟪g, u' i⟫_ℝ * realSign ⟪g, v' j⟫_ℝ))
        (stdGaussian E) := by
    intro i j
    refine Integrable.mono' (g := fun _ : E ↦ |A i j|) (integrable_const _) ?_ ?_
    · exact (measurable_const.mul ((measurable_realSign.comp
        (continuous_id.inner continuous_const).measurable).mul
        (measurable_realSign.comp
          (continuous_id.inner continuous_const).measurable))).aestronglyMeasurable
    · filter_upwards with g
      simp
  have hsum_int :
      (2 * krivineParam / Real.pi) * (∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ) =
        ∫ g : E, (∑ i, ∑ j, A i j * realSign ⟪g, u' i⟫_ℝ * realSign ⟪g, v' j⟫_ℝ)
          ∂(stdGaussian E) := by
    rw [Finset.mul_sum]
    have h1 : ∀ i, (2 * krivineParam / Real.pi) * ∑ j, A i j * ⟪u i, v j⟫_ℝ =
        ∫ g : E, (∑ j, A i j * (realSign ⟪g, u' i⟫_ℝ * realSign ⟪g, v' j⟫_ℝ)) ∂(stdGaussian E) := by
      intro i
      rw [integral_finsetSum _ (fun j _ ↦ hint_ij i j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, hid i j]
      ring
    simp_rw [h1]
    have hint_i : ∀ i : ι,
        Integrable (fun g : E ↦ ∑ j, A i j * (realSign ⟪g, u' i⟫_ℝ * realSign ⟪g, v' j⟫_ℝ))
          (stdGaussian E) := by
      intro i
      refine Finset.induction_on (univ : Finset κ) (by simp) fun j s hjs ih ↦ ?_
      have heq : (fun g : E ↦
            ∑ b ∈ insert j s, A i b * (realSign ⟪g, u' i⟫_ℝ * realSign ⟪g, v' b⟫_ℝ)) =
          fun g ↦ A i j * (realSign ⟪g, u' i⟫_ℝ * realSign ⟪g, v' j⟫_ℝ) +
            ∑ b ∈ s, A i b * (realSign ⟪g, u' i⟫_ℝ * realSign ⟪g, v' b⟫_ℝ) := by
        funext g; exact Finset.sum_insert hjs
      rw [heq]
      exact (hint_ij i j).add ih
    rw [← integral_finsetSum _ (fun i _ ↦ hint_i i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hbound :
      |(2 * krivineParam / Real.pi) * (∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ)| ≤ M := by
    rw [hsum_int]
    calc
      |∫ g : E, (∑ i, ∑ j, A i j * realSign ⟪g, u' i⟫_ℝ * realSign ⟪g, v' j⟫_ℝ)
          ∂(stdGaussian E)|
          ≤ ∫ g : E, |∑ i, ∑ j, A i j * realSign ⟪g, u' i⟫_ℝ * realSign ⟪g, v' j⟫_ℝ|
              ∂(stdGaussian E) := abs_integral_le_integral_abs
      _ ≤ ∫ _g : E, M ∂(stdGaussian E) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const M) (Filter.Eventually.of_forall fun g ↦ ?_)
            exact hM (fun i ↦ realSign ⟪g, u' i⟫_ℝ) (fun j ↦ realSign ⟪g, v' j⟫_ℝ)
              (fun i ↦ realSign_eq_one_or_neg_one _) (fun j ↦ realSign_eq_one_or_neg_one _)
      _ = M := by
            simp [Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hfac_pos : 0 < 2 * krivineParam / Real.pi := by
    have := krivineParam_pos
    have := Real.pi_pos
    positivity
  rw [abs_mul, abs_of_pos hfac_pos] at hbound
  have hle : |∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ| ≤ M / (2 * krivineParam / Real.pi) :=
    (le_div_iff₀' hfac_pos).mpr hbound
  refine hle.trans_eq ?_
  unfold krivineConstant krivineParam
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hc : Real.log (1 + Real.sqrt 2) ≠ 0 := ne_of_gt krivineParam_pos
  field_simp

/-- **Krivine's real Grothendieck inequality** (unit-ball form): for any finite real matrix `A`,
any real inner product space `H`, and any vectors `u : ι → H`, `v : κ → H` with `‖u i‖ ≤ 1` and
`‖v j‖ ≤ 1`, if `|∑ i, ∑ j, A i j * x i * y j| ≤ M` on `{-1, 1}`, then
`|∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ| ≤ krivineConstant * M`. -/
theorem grothendieck_inequality_real
    {ι κ H : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Matrix ι κ ℝ) {M : ℝ}
    (hM : ∀ (x : ι → ℝ) (y : κ → ℝ),
      (∀ i, x i = 1 ∨ x i = -1) → (∀ j, y j = 1 ∨ y j = -1) →
      |∑ i, ∑ j, A i j * x i * y j| ≤ M)
    (u : ι → H) (v : κ → H) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ| ≤ krivineConstant * M := by
  let u' : ι → WithLp 2 (H × WithLp 2 (ℝ × ℝ)) := fun i ↦
    WithLp.toLp 2 (u i, WithLp.toLp 2 (Real.sqrt (1 - ‖u i‖ ^ 2), 0))
  let v' : κ → WithLp 2 (H × WithLp 2 (ℝ × ℝ)) := fun j ↦
    WithLp.toLp 2 (v j, WithLp.toLp 2 (0, Real.sqrt (1 - ‖v j‖ ^ 2)))
  have hu' : ∀ i, ‖u' i‖ = 1 := by
    intro i
    have h1 : 0 ≤ 1 - ‖u i‖ ^ 2 := by nlinarith [hu i, norm_nonneg (u i)]
    have hsq : ‖u' i‖ ^ 2 = 1 := by
      simp [u', WithLp.prod_norm_sq_eq_of_L2, Real.sq_sqrt h1]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (u' i)])
  have hv' : ∀ j, ‖v' j‖ = 1 := by
    intro j
    have h1 : 0 ≤ 1 - ‖v j‖ ^ 2 := by nlinarith [hv j, norm_nonneg (v j)]
    have hsq : ‖v' j‖ ^ 2 = 1 := by
      simp [v', WithLp.prod_norm_sq_eq_of_L2, Real.sq_sqrt h1]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (v' j)])
  have hinner : ∀ i j, ⟪u' i, v' j⟫_ℝ = ⟪u i, v j⟫_ℝ := by
    intro i j
    simp [u', v', WithLp.prod_inner_apply]
  simpa [hinner] using grothendieck_inequality_real_of_norm_eq_one A hM u' v' hu' hv'

end CslibFrontier.Foundations.Analysis
