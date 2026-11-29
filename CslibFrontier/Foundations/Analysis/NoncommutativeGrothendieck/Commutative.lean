/-
Copyright (c) 2026 Lean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.BilinearForms
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Commutative Grothendieck inequalities and Krivine vector-to-sign rounding

This module establishes the commutative Grothendieck inequalities and Gaussian hyperplane rounding
bounds for finite-dimensional real and complex bilinear forms:

1. **Gaussian hyperplane sign identity**: for unit vectors `u, v` in a finite-dimensional real inner
   product space `E` and `g` distributed according to `ProbabilityTheory.stdGaussian E`,
   `∫ g, realSign ⟪g, u⟫ * realSign ⟪g, v⟫ = (2 / π) * Real.arcsin ⟪u, v⟫`
   (`Cslib.Analysis.Grothendieck.integral_sign_inner_mul_sign_inner_stdGaussian`).
2. **Randomized hyperplane rounding bound**: for any finite real matrix `M` and unit vectors
   `u_i, v_j`, `|(2 / π) * ∑ i, ∑ j, M i j * Real.arcsin ⟪u i, v j⟫| ≤ signBilinNorm M`
   (`Cslib.Analysis.Grothendieck.abs_arcsin_vecBilinForm_le_signBilinNorm`).
3. **Positive-semidefinite Grothendieck inequality**: for any positive semidefinite real matrix `M`
   and vectors `u_i` of norm at most `1`, `vecBilinForm M u u ≤ (π / 2) * signBilinNorm M`
   (`Cslib.Analysis.Grothendieck.vecBilinForm_posSemidef_le_pi_div_two`).
4. **Real commutative Grothendieck inequality (Krivine constant)**: with
   `krivineConstant = π / (2 * Real.log (1 + √2))`, every finite real matrix `M` and vectors
   `u_i, v_j` of norm at most `1` in any real inner product space satisfy
   `|vecBilinForm M u v| ≤ krivineConstant * signBilinNorm M`
   (`Cslib.Analysis.Grothendieck.grothendieck_real_inequality`), together with the numeric upper
   bound `krivineConstant < 9 / 5` and the `√2` lower bound from `chshMatrix`.
5. **Complex commutative Grothendieck inequalities**: bounds for real matrices evaluated on complex
   vectors (`Cslib.Analysis.Grothendieck.grothendieck_realMatrix_complexVectors`) and general
   complex matrices on complex vectors
   (`Cslib.Analysis.Grothendieck.grothendieck_complex_inequality`).

## Main definitions

* `Cslib.Analysis.Grothendieck.realSign`: `±1`-valued sign rounding function on `ℝ`.
* `Cslib.Analysis.Grothendieck.krivineCoeff`: `Real.log (1 + √2)`, the unique positive root of
  `Real.sinh c = 1`.
* `Cslib.Analysis.Grothendieck.krivineConstant`: `π / (2 * Real.log (1 + √2))`.

## Main results

* `Cslib.Analysis.Grothendieck.integral_sign_inner_mul_sign_inner_stdGaussian`: exact Gaussian
  hyperplane sign correlation `(2 / π) * Real.arcsin ⟪u, v⟫`.
* `Cslib.Analysis.Grothendieck.integral_sign_vecBilinForm_stdGaussian`,
  `Cslib.Analysis.Grothendieck.abs_arcsin_vecBilinForm_le_signBilinNorm`: Gaussian rounding
  expectation and `arcsin` bilinear bound.
* `Cslib.Analysis.Grothendieck.vecBilinForm_posSemidef_le_pi_div_two`: `π / 2` bound for positive
  semidefinite real forms.
* `Cslib.Analysis.Grothendieck.grothendieck_real_inequality`: real Grothendieck inequality with
  constant `krivineConstant`.
* `Cslib.Analysis.Grothendieck.sqrt_two_le_of_grothendieck_bound`: sharpness lower bound `√2 ≤ K`.
* `Cslib.Analysis.Grothendieck.grothendieck_complex_inequality`: complex Grothendieck inequality.
-/

@[expose] public section

namespace Cslib.Analysis.Grothendieck

open Finset Matrix MeasureTheory ProbabilityTheory Real Set Filter
open Cslib.BitString (signVal)
open scoped BigOperators Real Topology NNReal ENNReal Nat

/-! ### Real `±1` sign function -/

/-- Real `±1` sign function mapping nonnegative reals to `1` and negative reals to `-1`. -/
noncomputable def realSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

@[simp] theorem realSign_of_nonneg {t : ℝ} (ht : 0 ≤ t) : realSign t = 1 :=
  ite_eq_left_iff.mpr fun h => absurd ht h

@[simp] theorem realSign_of_neg {t : ℝ} (ht : t < 0) : realSign t = -1 :=
  ite_eq_right_iff.mpr fun h => absurd ht (not_lt.mpr h)

theorem realSign_eq_signVal (t : ℝ) : realSign t = signVal (decide (t < 0)) := by
  by_cases h : t < 0
  · simp [realSign, not_le.mpr h, h]
  · simp [realSign, not_lt.mp h, h]

@[simp] theorem abs_realSign (t : ℝ) : |realSign t| = 1 := by
  rw [realSign_eq_signVal, Cslib.BitString.abs_signVal]

@[simp] theorem realSign_mul_self (t : ℝ) : realSign t * realSign t = 1 := by
  rw [realSign_eq_signVal, Cslib.BitString.signVal_mul_self]

theorem realSign_neg_of_ne_zero {t : ℝ} (ht : t ≠ 0) : realSign (-t) = -realSign t := by
  rcases lt_or_gt_of_ne ht with h | h
  · rw [realSign_of_neg h, realSign_of_nonneg (by linarith)]
    ring
  · rw [realSign_of_nonneg h.le, realSign_of_neg (by linarith)]

theorem realSign_mul_pos {r t : ℝ} (hr : 0 < r) : realSign (r * t) = realSign t := by
  by_cases ht : 0 ≤ t
  · rw [realSign_of_nonneg (mul_nonneg hr.le ht), realSign_of_nonneg ht]
  · push Not at ht
    rw [realSign_of_neg (mul_neg_of_pos_of_neg hr ht), realSign_of_neg ht]

@[fun_prop] theorem measurable_realSign : Measurable realSign :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-! ### Gaussian hyperplane sign correlation identity -/

private theorem radial_gaussian_integral :
    ∫ r in Ioi (0 : ℝ), r * rexp (-(r ^ 2) / 2) = 1 := by
  have hderiv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -rexp (-(x ^ 2) / 2)) (r * rexp (-(r ^ 2) / 2)) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-r) r := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      convert (hsq.neg.div_const 2) using 1
      ring
    convert h1.exp.neg using 1
    ring
  have htend : Tendsto (fun x : ℝ => -rexp (-(x ^ 2) / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -(x ^ 2) / 2) atTop atBot := by
      have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hneg : Tendsto (fun x : ℝ => -(x ^ 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hsq
      exact Tendsto.atBot_div_const (by norm_num : (0 : ℝ) < 2) hneg
    have h2 : Tendsto (fun x : ℝ => rexp (-(x ^ 2) / 2)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp h1
    simpa using h2.neg
  have hpos : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r * rexp (-(r ^ 2) / 2) := fun r hr =>
    mul_nonneg (le_of_lt hr) (exp_nonneg _)
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend
  simpa using hint

private theorem angular_sign_integral {θ : ℝ} (hθ1 : -(π / 2) < θ) (hθ2 : θ < π / 2) :
    ∫ α in Ioo (-π) π, realSign (cos α) * realSign (sin (α + θ)) = 4 * θ := by
  let f : ℝ → ℝ := fun α => realSign (cos α) * realSign (sin (α + θ))
  have hf_meas : Measurable f :=
    (measurable_realSign.comp measurable_cos).mul
      (measurable_realSign.comp (measurable_sin.comp (measurable_id.add_const θ)))
  have hf_bdd : ∀ α, ‖f α‖ ≤ 1 := fun α => by
    simp only [f, Real.norm_eq_abs, abs_mul, abs_realSign, mul_one, le_refl]
  have hf_int (a b : ℝ) : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    exact MeasureTheory.Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ hf_bdd)
  have hper2 : Function.Periodic f (2 * π) := fun α => by
    simp only [f, cos_add_two_pi, add_right_comm α (2 * π) θ, sin_add_two_pi]
  have hioo : ∫ α in Ioo (-π) π, f α = ∫ α in (-π)..π, f α := by
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]
  rw [hioo]
  have hshift : ∫ α in (-π)..π, f α = ∫ α in (-(π / 2))..(3 * π / 2), f α := by
    have h1 := hper2.intervalIntegral_add_eq (-π) (-(π / 2))
    have h2 : (-π) + 2 * π = π := by ring
    have h3 : (-(π / 2)) + 2 * π = 3 * π / 2 := by ring
    rw [h2, h3] at h1
    exact h1
  rw [hshift]
  have hsplit : ∫ α in (-(π / 2))..(3 * π / 2), f α =
      (∫ α in (-(π / 2))..(π / 2), f α) + ∫ α in (π / 2)..(3 * π / 2), f α :=
    (intervalIntegral.integral_add_adjacent_intervals (hf_int _ _) (hf_int _ _)).symm
  rw [hsplit]
  have hsecond : ∫ α in (π / 2)..(3 * π / 2), f α = ∫ α in (-(π / 2))..(π / 2), f α := by
    have hcomp := intervalIntegral.integral_comp_add_right f π (a := -(π / 2)) (b := π / 2)
    have ha : -(π / 2) + π = π / 2 := by ring
    have hb : π / 2 + π = 3 * π / 2 := by ring
    rw [ha, hb] at hcomp
    rw [← hcomp, intervalIntegral.integral_of_le (by linarith [pi_pos]),
      intervalIntegral.integral_of_le (by linarith [pi_pos]),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have h0 : volume ({-θ} : Set ℝ) = 0 := measure_singleton (-θ)
    filter_upwards [compl_mem_ae_iff.mpr h0] with α hα hmem
    have hcos_pos : 0 < cos α := cos_pos_of_mem_Ioo hmem
    have hsin_ne : sin (α + θ) ≠ 0 := by
      rcases lt_or_gt_of_ne hα with hlt | hgt
      · exact (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hmem.1])).ne
      · exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hmem.2])).ne'
    simp only [f, cos_add_pi, add_right_comm α π θ, sin_add_pi,
      realSign_neg_of_ne_zero hcos_pos.ne', realSign_neg_of_ne_zero hsin_ne, neg_mul_neg]
  rw [hsecond]
  have hhalf : ∫ α in (-(π / 2))..(π / 2), f α = 2 * θ := by
    have hsp : ∫ α in (-(π / 2))..(π / 2), f α =
        (∫ α in (-(π / 2))..(-θ), f α) + ∫ α in (-θ)..(π / 2), f α :=
      (intervalIntegral.integral_add_adjacent_intervals (hf_int _ _) (hf_int _ _)).symm
    rw [hsp]
    have hleft : ∫ α in (-(π / 2))..(-θ), f α = ∫ _α in (-(π / 2))..(-θ), (-1 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun α hα => ?_
      have hcos_pos : 0 < cos α := cos_pos_of_mem_Ioo ⟨hα.1, by linarith [hα.2]⟩
      have hsin_neg : sin (α + θ) < 0 :=
        sin_neg_of_neg_of_neg_pi_lt (by linarith [hα.2]) (by linarith [hα.1])
      simp only [f, realSign_of_nonneg hcos_pos.le, realSign_of_neg hsin_neg, one_mul]
    have hright : ∫ α in (-θ)..(π / 2), f α = ∫ _α in (-θ)..(π / 2), (1 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun α hα => ?_
      have hcos_pos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [hα.1], hα.2⟩
      have hsin_pos : 0 < sin (α + θ) :=
        sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])
      simp only [f, realSign_of_nonneg hcos_pos.le, realSign_of_nonneg hsin_pos.le, one_mul]
    rw [hleft, hright, intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [hhalf]
  ring

private theorem integral_sign_twoDim_gaussian {θ : ℝ} (hθ1 : -(π / 2) < θ) (hθ2 : θ < π / 2) :
    ∫ p : ℝ × ℝ, realSign p.1 * realSign (p.1 * sin θ + p.2 * cos θ)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = (2 / π) * θ := by
  let g : ℝ × ℝ → ℝ := fun p => realSign p.1 * realSign (p.1 * sin θ + p.2 * cos θ)
  have hg_meas : Measurable g :=
    (measurable_realSign.comp measurable_fst).mul
      (measurable_realSign.comp ((measurable_fst.mul_const _).add (measurable_snd.mul_const _)))
  have hg_bdd : ∀ p, ‖g p‖ ≤ 1 := fun p => by
    simp only [g, Real.norm_eq_abs, abs_mul, abs_realSign, mul_one, le_refl]
  have hg_int : Integrable g ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ hg_bdd)
  have hprod : ∫ p : ℝ × ℝ, g p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ p : ℝ × ℝ, (gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2) * g p ∂volume := by
    rw [integral_prod _ hg_int]
    have hinner (x : ℝ) :
        ∫ y, g (x, y) ∂(gaussianReal 0 1) = ∫ y, gaussianPDFReal 0 1 y * g (x, y) := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
          (ae_of_all _ fun _ => gaussianPDF_lt_top)]
      simp [toReal_gaussianPDF, smul_eq_mul]
    simp_rw [hinner]
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp_rw [toReal_gaussianPDF, smul_eq_mul, ← integral_const_mul]
    have hF_int : Integrable (fun p : ℝ × ℝ =>
        (gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2) * g p)
        (volume.prod volume) := by
      have hpdf_prod : Integrable (fun p : ℝ × ℝ =>
          gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2) (volume.prod volume) :=
        (integrable_gaussianPDFReal 0 1).mul_prod (integrable_gaussianPDFReal 0 1)
      have hmeasF : Measurable (fun p : ℝ × ℝ =>
          (gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2) * g p) :=
        ((measurable_gaussianPDFReal 0 1).comp measurable_fst |>.mul
          ((measurable_gaussianPDFReal 0 1).comp measurable_snd)).mul hg_meas
      refine hpdf_prod.mono hmeasF.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg
        (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))]
      have hb := hg_bdd p
      rw [Real.norm_eq_abs] at hb
      exact mul_le_of_le_one_right
        (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)) hb
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    rw [hvol, integral_prod _ hF_int]
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => by ring))
  rw [hprod, ← integral_comp_polarCoord_symm]
  have hpolar :
      ∫ p in polarCoord.target,
        p.1 • ((gaussianPDFReal 0 1 (polarCoord.symm p).1 *
            gaussianPDFReal 0 1 (polarCoord.symm p).2) * g (polarCoord.symm p)) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        ((2 * π)⁻¹ * (p.1 * rexp (-(p.1 ^ 2) / 2))) *
          (realSign (cos p.2) * realSign (sin (p.2 + θ))) := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    rcases p with ⟨r, α⟩
    rcases hp with ⟨hr, _⟩
    dsimp only [Set.mem_Ioi] at hr
    have hpdf : gaussianPDFReal 0 1 (r * cos α) * gaussianPDFReal 0 1 (r * sin α) =
        (2 * π)⁻¹ * rexp (-(r ^ 2) / 2) := by
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      have hsq : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      have hexp : -(r * cos α) ^ 2 / 2 + -(r * sin α) ^ 2 / 2 = -(r ^ 2) / 2 := by
        have hsc := cos_sq_add_sin_sq α
        linear_combination -(r ^ 2 / 2) * hsc
      calc (√(2 * π))⁻¹ * rexp (-(r * cos α) ^ 2 / 2) *
            ((√(2 * π))⁻¹ * rexp (-(r * sin α) ^ 2 / 2))
          = ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) *
              (rexp (-(r * cos α) ^ 2 / 2) * rexp (-(r * sin α) ^ 2 / 2)) := by ring
        _ = (2 * π)⁻¹ * rexp (-(r * cos α) ^ 2 / 2 + -(r * sin α) ^ 2 / 2) := by
            rw [hsq, ← Real.exp_add]
        _ = (2 * π)⁻¹ * rexp (-(r ^ 2) / 2) := by rw [hexp]
    have hg_polar : g (r * cos α, r * sin α) = realSign (cos α) * realSign (sin (α + θ)) := by
      simp only [g, realSign_mul_pos hr]
      have hsin : r * cos α * sin θ + r * sin α * cos θ = r * sin (α + θ) := by
        rw [sin_add]; ring
      rw [hsin, realSign_mul_pos hr]
    simp only [polarCoord_symm_apply, smul_eq_mul, hpdf, hg_polar]
    ring
  rw [hpolar]
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hvol,
    setIntegral_prod_mul (μ := volume) (ν := volume)
      (f := fun r : ℝ => (2 * π)⁻¹ * (r * rexp (-(r ^ 2) / 2)))
      (g := fun α : ℝ => realSign (cos α) * realSign (sin (α + θ))),
    integral_const_mul, radial_gaussian_integral, angular_sign_integral hθ1 hθ2]
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp
  ring

private theorem map_two_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e₁ e₂ : E} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = 0) :
    (stdGaussian E).map (fun g => (inner ℝ g e₁, inner ℝ g e₂)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let T : E →L[ℝ] ℝ × ℝ :=
    (innerSL ℝ e₁).prod (innerSL ℝ e₂)
  have hT_eq : (fun g : E => (inner ℝ g e₁, inner ℝ g e₂)) = ⇑T := by
    ext g <;> simp [T, real_inner_comm]
  rw [hT_eq]
  apply Measure.ext_of_charFunDual
  ext L
  have hL : ∀ p : ℝ × ℝ, L p = L (1, 0) * p.1 + L (0, 1) * p.2 := fun p => by
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [charFunDual_map, charFunDual_stdGaussian]
  have hcomp_norm : ‖L.comp T‖ ^ 2 = L (1, 0) ^ 2 + L (0, 1) ^ 2 := by
    let w : E := L (1, 0) • e₁ + L (0, 1) • e₂
    have hLw : ∀ g : E, (L.comp T) g = inner ℝ w g := fun g => by
      rw [ContinuousLinearMap.comp_apply, hL (T g)]
      change L (1, 0) * inner ℝ e₁ g + L (0, 1) * inner ℝ e₂ g = inner ℝ w g
      simp only [w, inner_add_left, inner_smul_left, conj_trivial]
    have hnorm : ‖L.comp T‖ = ‖w‖ := by
      have heq : L.comp T = innerSL ℝ w := by
        ext g
        exact hLw g
      rw [heq]
      exact (InnerProductSpace.toDual ℝ E).norm_map w
    have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, h12]
    rw [hnorm, ← real_inner_self_eq_norm_sq]
    simp only [w, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, h12, h21, real_inner_self_eq_norm_sq, h1, h2]
    ring
  rw [charFunDual_apply]
  have hprod_eval :
      ∫ p : ℝ × ℝ, Complex.exp ((L p : ℂ) * Complex.I)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
        (∫ x : ℝ, Complex.exp (((L (1, 0) * x : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 1)) *
        (∫ y : ℝ, Complex.exp (((L (0, 1) * y : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 1)) := by
    have hrew : (fun p : ℝ × ℝ => Complex.exp ((L p : ℂ) * Complex.I)) =
        fun p => Complex.exp (((L (1, 0) * p.1 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((L (0, 1) * p.2 : ℝ) : ℂ) * Complex.I) := by
      ext p
      rw [hL p, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hrew]
    exact integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun x : ℝ => Complex.exp (((L (1, 0) * x : ℝ) : ℂ) * Complex.I))
      (fun y : ℝ => Complex.exp (((L (0, 1) * y : ℝ) : ℂ) * Complex.I))
  rw [hprod_eval]
  have h1d (a : ℝ) :
      ∫ x : ℝ, Complex.exp (((a * x : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 1) =
        Complex.exp (-((a ^ 2 : ℝ) : ℂ) / 2) := by
    have hc := charFun_gaussianReal (μ := 0) (v := 1) a
    rw [charFun_apply_real] at hc
    simpa [mul_comm, neg_div] using hc
  rw [h1d (L (1, 0)), h1d (L (0, 1)), ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_pow, hcomp_norm]
  push_cast
  ring

private theorem map_one_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) :
    (stdGaussian E).map (fun g => inner ℝ g u) = gaussianReal 0 1 := by
  have hfn : (fun g : E => inner ℝ g u) = ⇑(innerSL ℝ u) := by
    ext g; simp [real_inner_comm]
  rw [hfn]
  apply Measure.ext_of_charFunDual
  ext L
  have hL : ∀ t : ℝ, L t = L 1 * t := fun t => by
    have ht : t = t • (1 : ℝ) := by simp
    conv_lhs => rw [ht]
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_apply]
  have hnorm : ‖L.comp (innerSL ℝ u)‖ = |L 1| := by
    have heq : L.comp (innerSL ℝ u) = innerSL ℝ (L 1 • u) := by
      ext g
      rw [ContinuousLinearMap.comp_apply, hL ((innerSL ℝ u) g)]
      simp only [innerSL_apply_apply, inner_smul_left, conj_trivial]
    rw [heq]
    exact ((InnerProductSpace.toDual ℝ E).norm_map (L 1 • u)).trans (by
      rw [norm_smul, Real.norm_eq_abs, hu, mul_one])
  rw [← Complex.ofReal_pow, hnorm, sq_abs]
  have hc := charFun_gaussianReal (μ := 0) (v := 1) (L 1)
  rw [charFun_apply_real] at hc
  have hrew : (fun x : ℝ => Complex.exp ((L x : ℂ) * Complex.I)) =
      fun x : ℝ => Complex.exp ((L 1 * x : ℝ) * Complex.I) := by
    ext x; rw [hL x]
  rw [hrew]
  simpa [mul_comm, neg_div] using hc.symm

/-- **Grothendieck's Gaussian hyperplane sign identity**: for unit vectors `u, v` in a
finite-dimensional real inner product space `E`,
`∫ g, realSign ⟪g, u⟫ * realSign ⟪g, v⟫ ∂(stdGaussian E) = (2 / π) * Real.arcsin ⟪u, v⟫`. -/
theorem integral_sign_inner_mul_sign_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∫ g : E, realSign (inner ℝ g u) * realSign (inner ℝ g v) ∂(stdGaussian E) =
      (2 / π) * Real.arcsin (inner ℝ u v) := by
  have hcs : |inner ℝ u v| ≤ 1 := by
    simpa [hu, hv] using abs_real_inner_le_norm u v
  rcases eq_or_lt_of_le hcs with habs | habs
  · rcases eq_or_eq_neg_of_abs_eq habs with h1 | hm1
    · have huv : v = u := by
        have hnorm : ‖u - v‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hu, hv, h1]; ring
        exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))).symm
      rw [h1, huv, Real.arcsin_one]
      have hconst : (fun g : E => realSign (inner ℝ g u) * realSign (inner ℝ g u)) = fun _ => 1 :=
        funext fun g => realSign_mul_self _
      rw [hconst, integral_const]
      simp only [probReal_univ, one_smul]
      have hpi : π ≠ 0 := pi_ne_zero
      field_simp
    · have huv : v = -u := by
        have hnorm : ‖u + v‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, hu, hv, hm1]; ring
        exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
      rw [hm1, huv, Real.arcsin_neg, Real.arcsin_one]
      have hae : ∀ᵐ g ∂(stdGaussian E), inner ℝ g u ≠ 0 := by
        have hzero : (stdGaussian E) {g : E | inner ℝ g u = 0} = 0 := by
          have hpre : {g : E | inner ℝ g u = 0} = (fun g : E => inner ℝ g u) ⁻¹' {0} := rfl
          rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
            map_one_inner_stdGaussian hu]
          have : NullSingletonClass (gaussianReal 0 1) :=
            nullSingletonClass_gaussianReal one_ne_zero
          exact measure_singleton 0
        exact compl_mem_ae_iff.mpr hzero
      have heq : (fun g : E => realSign (inner ℝ g u) * realSign (inner ℝ g (-u))) =ᵐ[stdGaussian E]
          fun _ => (-1 : ℝ) := by
        filter_upwards [hae] with g hg
        rw [inner_neg_right, realSign_neg_of_ne_zero hg, mul_neg, realSign_mul_self]
      rw [integral_congr_ae heq, integral_const]
      simp only [probReal_univ, one_smul]
      have hpi : π ≠ 0 := pi_ne_zero
      field_simp
  · have hlt1 : -(1 : ℝ) < inner ℝ u v := (abs_lt.mp habs).1
    have hlt2 : inner ℝ u v < 1 := (abs_lt.mp habs).2
    let θ : ℝ := Real.arcsin (inner ℝ u v)
    have hθ1 : -(π / 2) < θ := by
      dsimp only [θ]
      rw [← Real.arcsin_neg_one]
      exact Real.arcsin_lt_arcsin (le_refl (-1)) hlt1 hlt2.le
    have hθ2 : θ < π / 2 := by
      dsimp only [θ]
      rw [← Real.arcsin_one]
      exact Real.arcsin_lt_arcsin hlt1.le hlt2 (le_refl 1)
    have hsin : sin θ = inner ℝ u v := Real.sin_arcsin hlt1.le hlt2.le
    have hcos_pos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨hθ1, hθ2⟩
    let e₁ : E := u
    let e₂ : E := (cos θ)⁻¹ • (v - sin θ • u)
    have he1 : ‖e₁‖ = 1 := hu
    have he12 : inner ℝ e₁ e₂ = 0 := by
      simp only [e₁, e₂, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hu,
        one_pow, mul_one, hsin, sub_self, mul_zero]
    have he2 : ‖e₂‖ = 1 := by
      have hsq : ‖v - sin θ • u‖ ^ 2 = cos θ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, hv, inner_smul_right,
          real_inner_comm u v, ← hsin]
        have hsc := sin_sq_add_cos_sq θ
        nlinarith [sq_abs (sin θ)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcos_pos)]
      have hnv : ‖v - sin θ • u‖ = cos θ := by
        apply (sq_eq_sq₀ (norm_nonneg _) hcos_pos.le).mp
        exact hsq
      rw [hnv, inv_mul_cancel₀ hcos_pos.ne']
    have hv_eq : v = sin θ • e₁ + cos θ • e₂ := by
      simp only [e₁, e₂, smul_smul, mul_inv_cancel₀ hcos_pos.ne', one_smul]
      abel
    have hrew : (fun g : E => realSign (inner ℝ g u) * realSign (inner ℝ g v)) =
        fun g => (fun p : ℝ × ℝ => realSign p.1 * realSign (p.1 * sin θ + p.2 * cos θ))
          (inner ℝ g e₁, inner ℝ g e₂) := by
      ext g
      conv_lhs => rw [hv_eq]
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      simp only [e₁]
      ring_nf
    rw [hrew]
    have hmeas_φ : AEMeasurable (fun g : E => (inner ℝ g e₁, inner ℝ g e₂)) (stdGaussian E) :=
      (by fun_prop : Measurable (fun g : E => (inner ℝ g e₁, inner ℝ g e₂))).aemeasurable
    have hmeas_F : AEStronglyMeasurable
        (fun p : ℝ × ℝ => realSign p.1 * realSign (p.1 * sin θ + p.2 * cos θ))
        ((stdGaussian E).map (fun g : E => (inner ℝ g e₁, inner ℝ g e₂))) :=
      ((measurable_realSign.comp measurable_fst).mul
        (measurable_realSign.comp ((measurable_fst.mul_const _).add
          (measurable_snd.mul_const _)))).aestronglyMeasurable
    rw [← integral_map hmeas_φ hmeas_F, map_two_inner_stdGaussian he1 he2 he12]
    exact integral_sign_twoDim_gaussian hθ1 hθ2

/-! ### Randomized Gaussian hyperplane rounding bounds -/

section HyperplaneRounding

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Expected value of randomized Gaussian hyperplane rounding**: for unit vectors `u_i, v_j` in
a finite-dimensional real inner product space `E`,
`𝔼_{g ~ stdGaussian E}[bilinForm M (sgn ⟪g, u·⟫) (sgn ⟪g, v·⟫)]` equals
`(2 / π) * ∑ M_{ij} arcsin ⟪u_i, v_j⟫`. -/
theorem integral_sign_vecBilinForm_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Matrix ι κ ℝ) {u : ι → E} {v : κ → E}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ∫ g : E,
      bilinForm M (fun i => realSign (inner ℝ g (u i))) (fun j => realSign (inner ℝ g (v j)))
      ∂(stdGaussian E) =
      (2 / π) * ∑ i : ι, ∑ j : κ, M i j * Real.arcsin (inner ℝ (u i) (v j)) := by
  have hint_term (i : ι) (j : κ) :
      Integrable (fun g : E =>
        M i j * realSign (inner ℝ g (u i)) * realSign (inner ℝ g (v j))) (stdGaussian E) := by
    have hm : Measurable (fun g : E =>
        M i j * realSign (inner ℝ g (u i)) * realSign (inner ℝ g (v j))) :=
      (measurable_const.mul
        (measurable_realSign.comp (continuous_id.inner continuous_const).measurable)).mul
        (measurable_realSign.comp (continuous_id.inner continuous_const).measurable)
    refine Integrable.of_bound hm.aestronglyMeasurable |M i j| (ae_of_all _ fun g => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_realSign, mul_one, le_refl]
  unfold bilinForm
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_term i j]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint_term i j, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hassoc : (fun g : E => M i j * realSign (inner ℝ g (u i)) * realSign (inner ℝ g (v j))) =
      fun g => M i j * (realSign (inner ℝ g (u i)) * realSign (inner ℝ g (v j))) :=
    funext fun g => mul_assoc _ _ _
  rw [hassoc, integral_const_mul, integral_sign_inner_mul_sign_inner_stdGaussian (hu i) (hv j)]
  ring

/-- **Arcsine bilinear rounding bound**: for any finite real matrix `M` and unit vectors `u_i, v_j`
in any real inner product space,
`|(2 / π) * ∑ i, ∑ j, M i j * Real.arcsin ⟪u i, v j⟫| ≤ signBilinNorm M`. -/
theorem abs_arcsin_vecBilinForm_le_signBilinNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : Matrix ι κ ℝ) {u : ι → E} {v : κ → E}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    |(2 / π) * ∑ i : ι, ∑ j : κ, M i j * Real.arcsin (inner ℝ (u i) (v j))| ≤
      signBilinNorm M := by
  obtain ⟨d, u', v', hu', hv', hinn, _⟩ := exists_euclidean_realization_real u v
  have hrew : ∑ i : ι, ∑ j : κ, M i j * Real.arcsin (inner ℝ (u i) (v j)) =
      ∑ i : ι, ∑ j : κ, M i j * Real.arcsin (inner ℝ (u' i) (v' j)) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hinn i j]
  rw [hrew, ← integral_sign_vecBilinForm_stdGaussian M
    (fun i => (hu' i).trans (hu i)) (fun j => (hv' j).trans (hv j))]
  have hpt : ∀ g : EuclideanSpace ℝ (Fin d),
      ‖bilinForm M (fun i => realSign (inner ℝ g (u' i)))
          (fun j => realSign (inner ℝ g (v' j)))‖ ≤ signBilinNorm M := fun g => by
    rw [Real.norm_eq_abs]
    exact abs_bilinForm_le_signBilinNorm M (fun i => by simp) (fun j => by simp)
  have hnorm := norm_integral_le_of_norm_le_const (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
    (ae_of_all _ hpt)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hnorm

end HyperplaneRounding

/-! ### Positive-semidefinite Grothendieck inequality (`π / 2`) -/

section PSDGrothendieck

private theorem smeval_ascPochhammer_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ (ascPochhammer ℕ n).smeval r := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
      Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C]
    simp only [pow_zero, pow_one, nsmul_eq_mul, mul_one]
    exact mul_nonneg ih (by positivity)

private theorem arcsin_series_coeff_nonneg (n : ℕ) :
    0 ≤ Ring.choose ((1 / 2 : ℝ) + n - 1) n := by
  have hmc : Ring.choose ((1 / 2 : ℝ) + n - 1) n = Ring.multichoose (1 / 2 : ℝ) n := by
    rw [Ring.multichoose_eq]
  rw [hmc]
  have hfac := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) n
  have hnn : 0 ≤ (n ! : ℝ) * Ring.multichoose (1 / 2 : ℝ) n := by
    rw [← nsmul_eq_mul, hfac]
    exact smeval_ascPochhammer_nonneg (by norm_num) n
  exact nonneg_of_mul_nonneg_right hnn (by positivity)

private theorem hasSum_one_div_sqrt_one_sub_sq {s : ℝ} (hs : |s| < 1) :
    HasSum (fun n : ℕ => Ring.choose ((1 / 2 : ℝ) + n - 1) n * s ^ (2 * n))
      (1 / √(1 - s ^ 2)) := by
  have hfps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)
  have hmem : s ^ 2 ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one, abs_of_nonneg (sq_nonneg s)]
    have hlt : |s| ^ 2 < 1 := by nlinarith [abs_nonneg s, hs]
    rwa [sq_abs] at hlt
  have hsum := hfps.hasSum hmem
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    ← Real.sqrt_eq_rpow] at hsum
  refine hsum.congr_fun fun n => ?_
  rw [pow_mul, mul_comm]

private theorem hasSum_arcsin_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ => Ring.choose ((1 / 2 : ℝ) + n - 1) n / (2 * n + 1 : ℝ) * t ^ (2 * n + 1))
      (Real.arcsin t) := by
  have hint_arcsin : ∫ s in (0 : ℝ)..t, 1 / √(1 - s ^ 2) = Real.arcsin t := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt Real.arcsin (1 / √(1 - s ^ 2)) s := fun s hs => by
      have hs_abs : |s| < 1 := by
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] at ht ⊢ <;> constructor <;> linarith
      simpa [one_div] using Real.hasDerivAt_arcsin (by linarith [(abs_lt.mp hs_abs).1])
        (by linarith [(abs_lt.mp hs_abs).2])
    have hcont : ContinuousOn (fun s : ℝ => 1 / √(1 - s ^ 2)) (uIcc (0 : ℝ) t) := by
      refine ContinuousOn.div continuousOn_const ?_ fun s hs => ?_
      · exact Continuous.continuousOn (by fun_prop)
      · have hs_abs : |s| < 1 := by
          rw [Set.mem_uIcc] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] at ht ⊢ <;> constructor <;> linarith
        exact (Real.sqrt_pos.mpr (by nlinarith [sq_abs s, abs_nonneg s])).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    simpa [Real.arcsin_zero] using hftc
  rw [← hint_arcsin]
  let a : ℕ → ℝ := fun n => Ring.choose ((1 / 2 : ℝ) + n - 1) n
  have ha_nn : ∀ n, 0 ≤ a n := arcsin_series_coeff_nonneg
  have hsum_abs : Summable (fun n : ℕ => a n * |t| ^ (2 * n)) :=
    (hasSum_one_div_sqrt_one_sub_sq (s := |t|) (by simpa using ht)).summable
  have hterm_int (n : ℕ) :
      ∫ s in (0 : ℝ)..t, a n * s ^ (2 * n) = a n / (2 * n + 1 : ℝ) * t ^ (2 * n + 1) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    ring
  have hswap : HasSum (fun n : ℕ => ∫ s in (0 : ℝ)..t, a n * s ^ (2 * n))
      (∫ s in (0 : ℝ)..t, ∑' n : ℕ, a n * s ^ (2 * n)) := by
    have htend : Tendsto (fun N : ℕ => ∫ s in (0 : ℝ)..t, ∑ n ∈ range N, a n * s ^ (2 * n))
        atTop (𝓝 (∫ s in (0 : ℝ)..t, ∑' n : ℕ, a n * s ^ (2 * n))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => ∑' n : ℕ, a n * |t| ^ (2 * n)) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun N =>
          (Continuous.aestronglyMeasurable (by fun_prop)).restrict
      · refine Eventually.of_forall fun N => ae_of_all _ fun s hs => ?_
        have hs_le : |s| ≤ |t| := by
          rw [Set.mem_uIoc] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rw [abs_le] <;> constructor <;> linarith [le_abs_self t, neg_abs_le t]
        calc ‖∑ n ∈ range N, a n * s ^ (2 * n)‖
            ≤ ∑ n ∈ range N, ‖a n * s ^ (2 * n)‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ range N, a n * |t| ^ (2 * n) := by
              refine sum_le_sum fun n _ => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nn n), abs_pow]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs_le _) (ha_nn n)
          _ ≤ ∑' n : ℕ, a n * |t| ^ (2 * n) :=
              hsum_abs.sum_le_tsum (range N) fun n _ =>
                mul_nonneg (ha_nn n) (pow_nonneg (abs_nonneg t) _)
      · exact intervalIntegrable_const
      · refine ae_of_all _ fun s hs => ?_
        have hs_lt : |s| < 1 := by
          rw [Set.mem_uIoc] at hs
          have hs_le : |s| ≤ |t| := by
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              rw [abs_le] <;> constructor <;> linarith [le_abs_self t, neg_abs_le t]
          exact hs_le.trans_lt ht
        exact (hasSum_one_div_sqrt_one_sub_sq hs_lt).summable.hasSum.tendsto_sum_nat
    have heq : (fun N : ℕ => ∫ s in (0 : ℝ)..t, ∑ n ∈ range N, a n * s ^ (2 * n)) =
        fun N : ℕ => ∑ n ∈ range N, ∫ s in (0 : ℝ)..t, a n * s ^ (2 * n) := by
      ext N
      exact intervalIntegral.integral_finsetSum fun n _ =>
        Continuous.intervalIntegrable (by fun_prop) _ _
    rw [heq] at htend
    exact hasSum_iff_tendsto_nat_of_summable_norm (by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (hsum_abs.mul_left |t|)
      rw [hterm_int n, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (ha_nn n),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * n + 1), abs_pow, pow_succ']
      have hdiv : a n / (2 * n + 1 : ℝ) ≤ a n :=
        div_le_self (ha_nn n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      calc a n / (2 * n + 1 : ℝ) * (|t| * |t| ^ (2 * n))
          ≤ a n * (|t| * |t| ^ (2 * n)) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = |t| * (a n * |t| ^ (2 * n)) := by ring) |>.mpr htend
  have hcongr : ∫ s in (0 : ℝ)..t, ∑' n : ℕ, a n * s ^ (2 * n) =
      ∫ s in (0 : ℝ)..t, 1 / √(1 - s ^ 2) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs_lt : |s| < 1 := by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] at ht ⊢ <;> constructor <;> linarith
    exact (hasSum_one_div_sqrt_one_sub_sq hs_lt).tsum_eq
  rw [hcongr] at hswap
  exact hswap.congr_fun fun n => (hterm_int n).symm

/-- The `m`-fold Euclidean tensor power of a vector `u ∈ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def tensorPow {d : ℕ} (m : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin m → Fin d) :=
  WithLp.toLp 2 fun f => ∏ r : Fin m, u.ofLp (f r)

/-- Inner product of tensor powers equals the `m`-th power of the inner product. -/
theorem inner_tensorPow {d : ℕ} (m : ℕ) (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (tensorPow m u) (tensorPow m v) = inner ℝ u v ^ m := by
  simp only [tensorPow, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hprod : (∏ _r : Fin m, ∑ a : Fin d, v.ofLp a * u.ofLp a) =
      ∑ f : Fin m → Fin d, ∏ r : Fin m, v.ofLp (f r) * u.ofLp (f r) :=
    Fintype.prod_sum (fun (_ : Fin m) (a : Fin d) => v.ofLp a * u.ofLp a)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  rw [hprod]
  refine sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]

theorem norm_sq_tensorPow {d : ℕ} (m : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    ‖tensorPow m u‖ ^ 2 = (‖u‖ ^ 2) ^ m := by
  rw [← real_inner_self_eq_norm_sq, inner_tensorPow, real_inner_self_eq_norm_sq]

private theorem gram_posSemidef {ι : Type*} {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ι → E) :
    (Matrix.of fun i j => inner ℝ (u i) (u j)).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, real_inner_comm]
  · simp only [star_trivial, Matrix.of_apply, Finsupp.sum]
    have hnorm : 0 ≤ ‖∑ i ∈ x.support, x i • u i‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq, sum_inner] at hnorm
    refine hnorm.trans_eq ?_
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    ring

private theorem sum_posSemidef_inner_pow_nonneg {ι : Type*} [Fintype ι] {d : ℕ}
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (u : ι → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    0 ≤ ∑ i : ι, ∑ j : ι, M i j * inner ℝ (u i) (u j) ^ m := by
  let G : Matrix ι ι ℝ := Matrix.of fun i j => inner ℝ (tensorPow m (u i)) (tensorPow m (u j))
  have hG : G.PosSemidef := gram_posSemidef (fun i => tensorPow m (u i))
  have htr : 0 ≤ (M * G).trace := hM.trace_mul_nonneg hG
  refine htr.trans_eq ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, G, Matrix.of_apply, inner_tensorPow]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (u j) (u i)]

/-- For a positive semidefinite real matrix `M` and vectors `u_i` of norm at most `1`, applying
`Real.arcsin` entrywise to the Gram matrix cannot decrease the bilinear form. -/
theorem vecBilinForm_le_arcsin_of_posSemidef {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {u : ι → E} (hu : ∀ i, ‖u i‖ ≤ 1) :
    vecBilinForm M u u ≤ ∑ i : ι, ∑ j : ι, M i j * Real.arcsin (inner ℝ (u i) (u j)) := by
  obtain ⟨d, u', _, hu', _, _, hinn⟩ := exists_euclidean_realization_real u u
  have hrew1 : vecBilinForm M u u = ∑ i : ι, ∑ j : ι, M i j * inner ℝ (u' i) (u' j) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hinn i j]
  have hrew2 : ∑ i : ι, ∑ j : ι, M i j * Real.arcsin (inner ℝ (u i) (u j)) =
      ∑ i : ι, ∑ j : ι, M i j * Real.arcsin (inner ℝ (u' i) (u' j)) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hinn i j]
  rw [hrew1, hrew2]
  have hrad : ∀ r : ℝ, 0 < r → r < 1 →
      ∑ i : ι, ∑ j : ι, M i j * (r * inner ℝ (u' i) (u' j)) ≤
        ∑ i : ι, ∑ j : ι, M i j * Real.arcsin (r * inner ℝ (u' i) (u' j)) := by
    intro r hr0 hr1
    let a : ℕ → ℝ := fun n => Ring.choose ((1 / 2 : ℝ) + n - 1) n / (2 * n + 1 : ℝ)
    have ha0 : a 0 = 1 := by simp [a]
    have ha_nn : ∀ n, 0 ≤ a n := fun n => div_nonneg (arcsin_series_coeff_nonneg n) (by positivity)
    have hsum_ij (i j : ι) :
        HasSum (fun n : ℕ => M i j * (a n * (r * inner ℝ (u' i) (u' j)) ^ (2 * n + 1)))
          (M i j * Real.arcsin (r * inner ℝ (u' i) (u' j))) := by
      have hlt : |r * inner ℝ (u' i) (u' j)| < 1 := by
        rw [abs_mul, abs_of_pos hr0]
        have hcs : |inner ℝ (u' i) (u' j)| ≤ 1 := by
          calc |inner ℝ (u' i) (u' j)| ≤ ‖u' i‖ * ‖u' j‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * 1 := mul_le_mul ((hu' i).trans_le (hu i)) ((hu' j).trans_le (hu j))
                (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        nlinarith
      exact (hasSum_arcsin_of_abs_lt_one hlt).mul_left (M i j)
    have hsum_tot :
        HasSum (fun n : ℕ =>
            a n * r ^ (2 * n + 1) * ∑ i : ι, ∑ j : ι, M i j * inner ℝ (u' i) (u' j) ^ (2 * n + 1))
          (∑ i : ι, ∑ j : ι, M i j * Real.arcsin (r * inner ℝ (u' i) (u' j))) := by
      have hs := hasSum_sum fun i (_ : i ∈ (univ : Finset ι)) =>
        hasSum_sum fun j (_ : j ∈ (univ : Finset ι)) => hsum_ij i j
      refine hs.congr_fun fun n => ?_
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_pow]
      ring
    have hterm_nn (n : ℕ) :
        0 ≤ a n * r ^ (2 * n + 1) *
          ∑ i : ι, ∑ j : ι, M i j * inner ℝ (u' i) (u' j) ^ (2 * n + 1) :=
      mul_nonneg (mul_nonneg (ha_nn n) (pow_nonneg hr0.le _))
        (sum_posSemidef_inner_pow_nonneg hM u' (2 * n + 1))
    have hle := hsum_tot.summable.le_tsum 0 (fun n _ => hterm_nn n)
    rw [hsum_tot.tsum_eq] at hle
    simpa only [ha0, mul_zero, zero_add, pow_one, one_mul, mul_sum, mul_left_comm] using hle
  have hseq : ∀ k : ℕ,
      let r : ℝ := 1 - 1 / ((k : ℝ) + 2)
      ∑ i : ι, ∑ j : ι, M i j * (r * inner ℝ (u' i) (u' j)) ≤
        ∑ i : ι, ∑ j : ι, M i j * Real.arcsin (r * inner ℝ (u' i) (u' j)) := fun k => by
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    exact hrad (1 - 1 / ((k : ℝ) + 2))
      (by rw [sub_pos, div_lt_one hk]; linarith [Nat.cast_nonneg (α := ℝ) k])
      (by rw [sub_lt_self_iff]; positivity)
  have hr_tend : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
    simpa using tendsto_const_nhds.sub h0
  have hlhs : Tendsto (fun k : ℕ => ∑ i : ι, ∑ j : ι,
      M i j * ((1 - 1 / ((k : ℝ) + 2)) * inner ℝ (u' i) (u' j))) atTop
      (𝓝 (∑ i : ι, ∑ j : ι, M i j * inner ℝ (u' i) (u' j))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    simpa using tendsto_const_nhds.mul (hr_tend.mul tendsto_const_nhds)
  have hrhs : Tendsto (fun k : ℕ => ∑ i : ι, ∑ j : ι,
      M i j * Real.arcsin ((1 - 1 / ((k : ℝ) + 2)) * inner ℝ (u' i) (u' j))) atTop
      (𝓝 (∑ i : ι, ∑ j : ι, M i j * Real.arcsin (inner ℝ (u' i) (u' j)))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    have hinner := hr_tend.mul (tendsto_const_nhds (x := inner ℝ (u' i) (u' j)))
    rw [one_mul] at hinner
    exact tendsto_const_nhds.mul (Real.continuous_arcsin.continuousAt.tendsto.comp hinner)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hseq)

/-- **Positive-semidefinite Grothendieck inequality (`π / 2` bound)**: for any positive semidefinite
real matrix `M` and vectors `u_i` of norm at most `1` in a real inner product space,
`vecBilinForm M u u ≤ (π / 2) * signBilinNorm M`. -/
theorem vecBilinForm_posSemidef_le_pi_div_two {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {u : ι → E} (hu : ∀ i, ‖u i‖ ≤ 1) :
    vecBilinForm M u u ≤ (π / 2) * signBilinNorm M := by
  classical
  obtain ⟨d, u', _, hu', _, _, hinn⟩ := exists_euclidean_realization_real u u
  -- Pad each vector `u' i` with its own orthogonal coordinate to obtain exact unit vectors.
  let w : ι → EuclideanSpace ℝ (Fin d ⊕ ι) := fun i =>
    WithLp.toLp 2 (Sum.elim (u' i).ofLp fun k => if k = i then √(1 - ‖u' i‖ ^ 2) else 0)
  have hu'_le (i : ι) : ‖u' i‖ ≤ 1 := (hu' i).trans_le (hu i)
  have h1_sub (i : ι) : 0 ≤ 1 - ‖u' i‖ ^ 2 := by nlinarith [norm_nonneg (u' i), hu'_le i]
  have hw_norm (i : ι) : ‖w i‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    have h1 : (∑ r : Fin d, (w i).ofLp (Sum.inl r) ^ 2) = ‖u' i‖ ^ 2 := by
      simpa [w] using (EuclideanSpace.real_norm_sq_eq (u' i)).symm
    have h2 : (∑ k : ι, (w i).ofLp (Sum.inr k) ^ 2) = 1 - ‖u' i‖ ^ 2 := by
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [w, hk]) (by simp)]
      simp only [w, Sum.elim_inr, ↓reduceIte]
      exact Real.sq_sqrt (h1_sub i)
    rw [h1, h2]; ring
  have hw_inner (i j : ι) :
      inner ℝ (w i) (w j) = inner ℝ (u i) (u j) + if i = j then 1 - ‖u' i‖ ^ 2 else 0 := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type, ← hinn i j, PiLp.inner_apply]
    congr 1
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [w, hk]) (by simp)]
      simp only [w, Sum.elim_inr, ↓reduceIte, RCLike.inner_apply, conj_trivial]
      exact Real.mul_self_sqrt (h1_sub i)
    · rw [ite_eq_right_iff.mpr fun h => absurd h hij]
      refine sum_eq_zero fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp [w, hij]
      · simp [w, hki]
  have hle_w : vecBilinForm M u u ≤ vecBilinForm M w w := by
    unfold vecBilinForm
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [hw_inner i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_add]
      have hdiag : 0 ≤ M i i := hM.diag_nonneg
      linarith [mul_nonneg hdiag (h1_sub i)]
    · simp [hij]
  have harcsin := vecBilinForm_le_arcsin_of_posSemidef hM (fun i => (hw_norm i).le)
  have hbound := abs_arcsin_vecBilinForm_le_signBilinNorm M hw_norm hw_norm
  have hpi : 0 < π := pi_pos
  have hpos : (2 / π) * ∑ i : ι, ∑ j : ι, M i j * Real.arcsin (inner ℝ (w i) (w j)) ≤
      signBilinNorm M := (le_abs_self _).trans hbound
  have hmul : ∑ i : ι, ∑ j : ι, M i j * Real.arcsin (inner ℝ (w i) (w j)) ≤
      (π / 2) * signBilinNorm M := by
    have := mul_le_mul_of_nonneg_left hpos (by positivity : (0 : ℝ) ≤ π / 2)
    have hc : (π / 2) * (2 / π) = 1 := by field_simp
    rwa [← mul_assoc, hc, one_mul] at this
  exact hle_w.trans (harcsin.trans hmul)

end PSDGrothendieck

/-! ### Krivine's tensor-power proof of the real commutative Grothendieck inequality -/

/-- The Krivine scaling parameter `c = log (1 + √2)`, the unique positive root of `sinh c = 1`. -/
noncomputable def krivineCoeff : ℝ :=
  Real.log (1 + √2)

/-- Krivine's upper bound `π / (2 * log (1 + √2))` on the real Grothendieck constant. -/
noncomputable def krivineConstant : ℝ :=
  π / (2 * krivineCoeff)

theorem sinh_krivineCoeff : Real.sinh krivineCoeff = 1 := by
  have hpos : 0 < 1 + √2 := by positivity
  have hmul : (1 + √2) * (√2 - 1) = 1 := by nlinarith [Real.sq_sqrt zero_le_two]
  have hinv : (1 + √2)⁻¹ = √2 - 1 := (eq_inv_of_mul_eq_one_right hmul).symm
  rw [Real.sinh_eq, krivineCoeff, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
  ring

theorem krivineCoeff_pos : 0 < krivineCoeff := by
  apply Real.log_pos
  linarith [Real.sqrt_pos.mpr zero_lt_two]

theorem krivineCoeff_lt_one : krivineCoeff < 1 := by
  rw [krivineCoeff, Real.log_lt_iff_lt_exp (by positivity)]
  have hsq : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hexp : (5 / 2 : ℝ) < Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  linarith

theorem krivineCoeff_lt_pi_div_two : krivineCoeff < π / 2 := by
  linarith [krivineCoeff_lt_one, Real.pi_gt_three]

theorem krivineConstant_pos : 0 < krivineConstant :=
  div_pos pi_pos (mul_pos zero_lt_two krivineCoeff_pos)

/-- Numeric upper bound `krivineConstant < 9 / 5` (`1.8`). -/
theorem krivineConstant_lt_nine_fifths : krivineConstant < 9 / 5 := by
  have h78 : (7 / 8 : ℝ) < krivineCoeff := by
    rw [krivineCoeff, Real.lt_log_iff_exp_lt (by positivity)]
    have hbound := Real.exp_bound (x := (7 / 8 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    have hle : Real.exp (7 / 8) ≤ (∑ m ∈ range 6, (7 / 8 : ℝ) ^ m / m !) +
        |(7 / 8 : ℝ)| ^ 6 * ((6 + 1 : ℕ) / ((6 : ℕ)! * 6)) := by
      have := (abs_sub_le_iff.mp hbound).1
      linarith
    have hnum : (∑ m ∈ range 6, (7 / 8 : ℝ) ^ m / m !) +
        |(7 / 8 : ℝ)| ^ 6 * ((6 + 1 : ℕ) / ((6 : ℕ)! * 6)) < 241 / 100 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hsqrt : (141 / 100 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  rw [krivineConstant, div_lt_iff₀ (mul_pos zero_lt_two krivineCoeff_pos)]
  have hpi : π < 3.15 := Real.pi_lt_d2
  nlinarith

private theorem krivine_partial_sum_sq_le_one (N : ℕ) :
    ∑ k ∈ range (N + 1), krivineCoeff ^ (2 * k + 1) / ((2 * k + 1)! : ℝ) ≤ 1 := by
  have hs := Real.hasSum_sinh krivineCoeff
  rw [sinh_krivineCoeff] at hs
  exact hs.summable.sum_le_tsum (range (N + 1)) (fun k _ =>
    div_nonneg (pow_nonneg krivineCoeff_pos.le _) (by positivity)) |>.trans_eq hs.tsum_eq

section RealGrothendieck

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Real Commutative Grothendieck Inequality (Krivine's bound)**: for any finite real matrix `M`
and vectors `u_i, v_j` of norm at most `1` in any real inner product space `E`,
`|∑ i, ∑ j, M i j * ⟪u i, v j⟫| ≤ (π / (2 * log (1 + √2))) * signBilinNorm M`. -/
theorem grothendieck_real_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Matrix ι κ ℝ) {u : ι → E} {v : κ → E}
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |vecBilinForm M u v| ≤ krivineConstant * signBilinNorm M := by
  obtain ⟨d, u', v', hu', hv', hinn, _⟩ := exists_euclidean_realization_real u v
  have hrew : vecBilinForm M u v = vecBilinForm M u' v' :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hinn i j]
  rw [hrew]
  have hu'_le (i : ι) : ‖u' i‖ ≤ 1 := (hu' i).trans_le (hu i)
  have hv'_le (j : κ) : ‖v' j‖ ≤ 1 := (hv' j).trans_le (hv j)
  let c : ℝ := krivineCoeff
  let S (N : ℕ) (t : ℝ) : ℝ :=
    ∑ k ∈ range (N + 1), (-1 : ℝ) ^ k * (c * t) ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)
  have hN_bound (N : ℕ) :
      |(2 / π) * ∑ i : ι, ∑ j : κ, M i j * Real.arcsin (S N (inner ℝ (u' i) (v' j)))| ≤
        signBilinNorm M := by
    let Ind := (Σ k : Fin (N + 1), (Fin (2 * k.1 + 1) → Fin d))
    let coeff (k : Fin (N + 1)) : ℝ := √(c ^ (2 * k.1 + 1) / ((2 * k.1 + 1)! : ℝ))
    have hcoeff_sq (k : Fin (N + 1)) : coeff k ^ 2 = c ^ (2 * k.1 + 1) / ((2 * k.1 + 1)! : ℝ) :=
      Real.sq_sqrt (div_nonneg (pow_nonneg krivineCoeff_pos.le _) (by positivity))
    let U0 (i : ι) : EuclideanSpace ℝ Ind :=
      WithLp.toLp 2 fun kf => coeff kf.1 * (tensorPow (2 * kf.1.1 + 1) (u' i)).ofLp kf.2
    let V0 (j : κ) : EuclideanSpace ℝ Ind :=
      WithLp.toLp 2 fun kf =>
        (-1 : ℝ) ^ kf.1.1 * coeff kf.1 * (tensorPow (2 * kf.1.1 + 1) (v' j)).ofLp kf.2
    have hU0_sq (i : ι) : ‖U0 i‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]
      calc ∑ k : Fin (N + 1), ∑ f : Fin (2 * k.1 + 1) → Fin d,
              (coeff k * (tensorPow (2 * k.1 + 1) (u' i)).ofLp f) ^ 2
          = ∑ k : Fin (N + 1), coeff k ^ 2 * ‖tensorPow (2 * k.1 + 1) (u' i)‖ ^ 2 := by
              refine sum_congr rfl fun k _ => ?_
              rw [EuclideanSpace.real_norm_sq_eq, mul_sum]
              exact sum_congr rfl fun f _ => by ring
        _ ≤ ∑ k : Fin (N + 1), coeff k ^ 2 := by
              refine sum_le_sum fun k _ => ?_
              rw [norm_sq_tensorPow]
              have h1 : (‖u' i‖ ^ 2) ^ (2 * k.1 + 1) ≤ 1 :=
                pow_le_one₀ (sq_nonneg _) (by nlinarith [norm_nonneg (u' i), hu'_le i])
              exact mul_le_of_le_one_right (sq_nonneg _) h1
        _ = ∑ k ∈ range (N + 1), c ^ (2 * k + 1) / ((2 * k + 1)! : ℝ) := by
              rw [← Fin.sum_univ_eq_sum_range (fun k => c ^ (2 * k + 1) / ((2 * k + 1)! : ℝ))]
              exact sum_congr rfl fun k _ => hcoeff_sq k
        _ ≤ 1 := krivine_partial_sum_sq_le_one N
    have hV0_sq (j : κ) : ‖V0 j‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]
      calc ∑ k : Fin (N + 1), ∑ f : Fin (2 * k.1 + 1) → Fin d,
              ((-1 : ℝ) ^ k.1 * coeff k * (tensorPow (2 * k.1 + 1) (v' j)).ofLp f) ^ 2
          = ∑ k : Fin (N + 1), coeff k ^ 2 * ‖tensorPow (2 * k.1 + 1) (v' j)‖ ^ 2 := by
              refine sum_congr rfl fun k _ => ?_
              rw [EuclideanSpace.real_norm_sq_eq, mul_sum]
              refine sum_congr rfl fun f _ => ?_
              have hneg : ((-1 : ℝ) ^ k.1) ^ 2 = 1 := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              calc ((-1 : ℝ) ^ k.1 * coeff k * (tensorPow (2 * k.1 + 1) (v' j)).ofLp f) ^ 2
                  = ((-1 : ℝ) ^ k.1) ^ 2 * (coeff k ^ 2 *
                      (tensorPow (2 * k.1 + 1) (v' j)).ofLp f ^ 2) := by ring
                _ = coeff k ^ 2 * (tensorPow (2 * k.1 + 1) (v' j)).ofLp f ^ 2 := by
                      rw [hneg, one_mul]
        _ ≤ ∑ k : Fin (N + 1), coeff k ^ 2 := by
              refine sum_le_sum fun k _ => ?_
              rw [norm_sq_tensorPow]
              have h1 : (‖v' j‖ ^ 2) ^ (2 * k.1 + 1) ≤ 1 :=
                pow_le_one₀ (sq_nonneg _) (by nlinarith [norm_nonneg (v' j), hv'_le j])
              exact mul_le_of_le_one_right (sq_nonneg _) h1
        _ = ∑ k ∈ range (N + 1), c ^ (2 * k + 1) / ((2 * k + 1)! : ℝ) := by
              rw [← Fin.sum_univ_eq_sum_range (fun k => c ^ (2 * k + 1) / ((2 * k + 1)! : ℝ))]
              exact sum_congr rfl fun k _ => hcoeff_sq k
        _ ≤ 1 := krivine_partial_sum_sq_le_one N
    let U (i : ι) : EuclideanSpace ℝ (Ind ⊕ Bool) :=
      WithLp.toLp 2 (Sum.elim (U0 i).ofLp fun b => if b then 0 else √(1 - ‖U0 i‖ ^ 2))
    let V (j : κ) : EuclideanSpace ℝ (Ind ⊕ Bool) :=
      WithLp.toLp 2 (Sum.elim (V0 j).ofLp fun b => if b then √(1 - ‖V0 j‖ ^ 2) else 0)
    have hU_norm (i : ι) : ‖U i‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_bool]
      have h1 : (∑ kf : Ind, (U i).ofLp (Sum.inl kf) ^ 2) = ‖U0 i‖ ^ 2 :=
        (EuclideanSpace.real_norm_sq_eq (U0 i)).symm
      rw [h1]
      simp only [U, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true, zero_pow two_ne_zero,
        Real.sq_sqrt (sub_nonneg.mpr (hU0_sq i))]
      ring
    have hV_norm (j : κ) : ‖V j‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_bool]
      have h1 : (∑ kf : Ind, (V j).ofLp (Sum.inl kf) ^ 2) = ‖V0 j‖ ^ 2 :=
        (EuclideanSpace.real_norm_sq_eq (V0 j)).symm
      rw [h1]
      simp only [V, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true, zero_pow two_ne_zero,
        Real.sq_sqrt (sub_nonneg.mpr (hV0_sq j))]
      ring
    have hUV_inner (i : ι) (j : κ) : inner ℝ (U i) (V j) = S N (inner ℝ (u' i) (v' j)) := by
      rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [U, V, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true, RCLike.inner_apply,
        conj_trivial, mul_zero, zero_mul, add_zero]
      rw [Fintype.sum_sigma]
      rw [show S N (inner ℝ (u' i) (v' j)) =
          ∑ k : Fin (N + 1), (-1 : ℝ) ^ k.1 * (c * inner ℝ (u' i) (v' j)) ^ (2 * k.1 + 1) /
            ((2 * k.1 + 1)! : ℝ) from
        (Fin.sum_univ_eq_sum_range _ (N + 1)).symm]
      refine sum_congr rfl fun k _ => ?_
      have hinner_k :
          ∑ f : Fin (2 * k.1 + 1) → Fin d,
            (tensorPow (2 * k.1 + 1) (v' j)).ofLp f * (tensorPow (2 * k.1 + 1) (u' i)).ofLp f =
          inner ℝ (u' i) (v' j) ^ (2 * k.1 + 1) := by
        simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using
          inner_tensorPow (2 * k.1 + 1) (u' i) (v' j)
      calc ∑ f : Fin (2 * k.1 + 1) → Fin d,
              ((-1 : ℝ) ^ k.1 * coeff k * (tensorPow (2 * k.1 + 1) (v' j)).ofLp f) *
                (coeff k * (tensorPow (2 * k.1 + 1) (u' i)).ofLp f)
          = (-1 : ℝ) ^ k.1 * coeff k ^ 2 *
              ∑ f : Fin (2 * k.1 + 1) → Fin d,
                (tensorPow (2 * k.1 + 1) (v' j)).ofLp f *
                  (tensorPow (2 * k.1 + 1) (u' i)).ofLp f := by
              rw [mul_sum]
              exact sum_congr rfl fun f _ => by ring
        _ = (-1 : ℝ) ^ k.1 * (c ^ (2 * k.1 + 1) / ((2 * k.1 + 1)! : ℝ)) *
              inner ℝ (u' i) (v' j) ^ (2 * k.1 + 1) := by
              rw [hcoeff_sq k, hinner_k]
        _ = (-1 : ℝ) ^ k.1 * (c * inner ℝ (u' i) (v' j)) ^ (2 * k.1 + 1) /
              ((2 * k.1 + 1)! : ℝ) := by
              rw [mul_pow]; ring
    have hbd := abs_arcsin_vecBilinForm_le_signBilinNorm M hU_norm hV_norm
    simpa only [hUV_inner] using hbd
  have hlim_S (t : ℝ) : Tendsto (fun N : ℕ => S N t) atTop (𝓝 (Real.sin (c * t))) := by
    have hs := (Real.hasSum_sin (c * t)).tendsto_sum_nat
    exact hs.comp (tendsto_add_atTop_nat 1)
  have harcsin_sin (i : ι) (j : κ) :
      Real.arcsin (Real.sin (c * inner ℝ (u' i) (v' j))) = c * inner ℝ (u' i) (v' j) := by
    have hcs : |inner ℝ (u' i) (v' j)| ≤ 1 := by
      calc |inner ℝ (u' i) (v' j)| ≤ ‖u' i‖ * ‖v' j‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul (hu'_le i) (hv'_le j) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hle : |c * inner ℝ (u' i) (v' j)| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos krivineCoeff_pos]
      exact (mul_le_of_le_one_right krivineCoeff_pos.le hcs).trans krivineCoeff_lt_pi_div_two.le
    exact Real.arcsin_sin (abs_le.mp hle).1 (abs_le.mp hle).2
  have htend :
      Tendsto (fun N : ℕ =>
        |(2 / π) * ∑ i : ι, ∑ j : κ, M i j * Real.arcsin (S N (inner ℝ (u' i) (v' j)))|)
        atTop (𝓝 |(2 / π) * ∑ i : ι, ∑ j : κ, M i j * (c * inner ℝ (u' i) (v' j))|) := by
    refine (Continuous.tendsto continuous_abs _).comp ?_
    refine tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_)
    rw [← harcsin_sin i j]
    exact tendsto_const_nhds.mul
      (Real.continuous_arcsin.continuousAt.tendsto.comp (hlim_S (inner ℝ (u' i) (v' j))))
  have hlim_le :
      |(2 / π) * ∑ i : ι, ∑ j : κ, M i j * (c * inner ℝ (u' i) (v' j))| ≤ signBilinNorm M :=
    le_of_tendsto htend (Eventually.of_forall hN_bound)
  have hfactor : (2 / π) * ∑ i : ι, ∑ j : κ, M i j * (c * inner ℝ (u' i) (v' j)) =
      (2 * c / π) * vecBilinForm M u' v' := by
    unfold vecBilinForm
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [hfactor, abs_mul, abs_of_pos (div_pos (mul_pos zero_lt_two krivineCoeff_pos) pi_pos)]
    at hlim_le
  have hmul := mul_le_mul_of_nonneg_left hlim_le krivineConstant_pos.le
  have hcancel : krivineConstant * (2 * c / π) = 1 := by
    unfold krivineConstant
    change (π / (2 * c)) * (2 * c / π) = 1
    have hc : c ≠ 0 := krivineCoeff_pos.ne'
    have hpi : π ≠ 0 := pi_ne_zero
    field_simp [hc, hpi]
  rwa [← mul_assoc, hcancel, one_mul] at hmul

/-- **Sharpness lower bound on the real Grothendieck constant**: any constant `K` valid for all
real matrices and unit vectors in `ℝ²` satisfies `√2 ≤ K` (witnessed by `chshMatrix`). -/
theorem sqrt_two_le_of_grothendieck_bound {K : ℝ}
    (hK : ∀ (M : Matrix Bool Bool ℝ) (u v : Bool → EuclideanSpace ℝ (Fin 2)),
      (∀ i, ‖u i‖ ≤ 1) → (∀ j, ‖v j‖ ≤ 1) → |vecBilinForm M u v| ≤ K * signBilinNorm M) :
    √2 ≤ K := by
  have h := hK chshMatrix chshOptU chshOptV
    (fun i => (norm_chshOptU i).le) (fun j => (norm_chshOptV j).le)
  rw [vecBilinForm_chshMatrix_opt, signBilinNorm_chshMatrix, abs_of_pos (by positivity)] at h
  linarith

/-- In particular, `√2 ≤ krivineConstant`. -/
theorem sqrt_two_le_krivineConstant : √2 ≤ krivineConstant :=
  sqrt_two_le_of_grothendieck_bound fun M _ _ hu hv => grothendieck_real_inequality M hu hv

end RealGrothendieck

/-! ### Complex commutative Grothendieck inequalities -/

section ComplexGrothendieck

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Realification of a finite-dimensional complex Euclidean vector `w ∈ ℂ^d` into
`ℝ^(Fin d × Bool)`, preserving Euclidean norm and turning `Re ⟪w₁, w₂⟫_ℂ` into the real inner
product. -/
private noncomputable def complexToRealVec {d : ℕ} (w : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℝ (Fin d × Bool) :=
  WithLp.toLp 2 fun rb => bif rb.2 then (w.ofLp rb.1).im else (w.ofLp rb.1).re

private theorem inner_complexToRealVec {d : ℕ} (w₁ w₂ : EuclideanSpace ℂ (Fin d)) :
    inner ℝ (complexToRealVec w₁) (complexToRealVec w₂) = (inner ℂ w₁ w₂).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool]
  simp only [complexToRealVec, Bool.cond_true, Bool.cond_false, RCLike.inner_apply, conj_trivial,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem norm_complexToRealVec {d : ℕ} (w : EuclideanSpace ℂ (Fin d)) :
    ‖complexToRealVec w‖ = ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, inner_complexToRealVec]
  simp [sq]

/-- **Grothendieck inequality for a real matrix evaluated on complex vectors**: preserves the exact
real Krivine constant `krivineConstant`. -/
theorem grothendieck_realMatrix_complexVectors {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (M : Matrix ι κ ℝ) {u : ι → E} {v : κ → E}
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖∑ i : ι, ∑ j : κ, (M i j : ℂ) * inner ℂ (u i) (v j)‖ ≤
      krivineConstant * signBilinNorm M := by
  set S : ℂ := ∑ i : ι, ∑ j : κ, (M i j : ℂ) * inner ℂ (u i) (v j)
  by_cases hS : S = 0
  · simp [hS, mul_nonneg krivineConstant_pos.le (signBilinNorm_nonneg M)]
  · let ζ : ℂ := star S / (‖S‖ : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      simp only [ζ, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr hS), div_self (norm_pos_iff.mpr hS).ne']
    have hS_re : ‖S‖ = (ζ * S).re := by
      have hmul : ζ * S = (‖S‖ : ℂ) := by
        dsimp only [ζ]
        rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, sq]
        have hne : (‖S‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hS).ne'
        push_cast
        field_simp [hne]
      rw [hmul, Complex.ofReal_re]
    obtain ⟨d, u', v', hu', hv', hinn⟩ := exists_euclidean_realization_complex u v
    have hre_eq : (ζ * S).re =
        vecBilinForm M (fun i => complexToRealVec (u' i))
          (fun j => complexToRealVec (ζ • v' j)) := by
      rw [show ζ * S = ∑ i : ι, ∑ j : κ, (M i j : ℂ) * inner ℂ (u' i) (ζ • v' j) by
        dsimp only [S]
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [inner_smul_right, hinn i j]
        ring]
      rw [Complex.re_sum]
      unfold vecBilinForm
      refine sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Complex.re_ofReal_mul, inner_complexToRealVec]
    rw [hS_re, hre_eq]
    refine (le_abs_self _).trans (grothendieck_real_inequality M
      (fun i => by rw [norm_complexToRealVec, hu' i]; exact hu i)
      (fun j => by rw [norm_complexToRealVec, norm_smul, hζ_norm, one_mul, hv' j]; exact hv j))

/-- **Complex Commutative Grothendieck Inequality**: for any finite complex matrix `M` and vectors
`u_i, v_j` of norm at most `1` in any complex inner product space `E`,
`‖complexVecBilinForm M u v‖ ≤ 2 * krivineConstant * complexDiscBilinNorm M`. -/
theorem grothendieck_complex_inequality {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (M : Matrix ι κ ℂ) {u : ι → E} {v : κ → E}
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖complexVecBilinForm M u v‖ ≤ 2 * krivineConstant * complexDiscBilinNorm M := by
  have hsplit : complexVecBilinForm M u v =
      (∑ i : ι, ∑ j : κ, ((M.map Complex.re) i j : ℂ) * inner ℂ (u i) (v j)) +
      Complex.I * (∑ i : ι, ∑ j : κ, ((M.map Complex.im) i j : ℂ) * inner ℂ (u i) (v j)) := by
    unfold complexVecBilinForm
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [Matrix.map_apply]
    conv_lhs => rw [← Complex.re_add_im (M i j)]
    ring
  rw [hsplit]
  have h1 := grothendieck_realMatrix_complexVectors (M.map Complex.re) hu hv
  have h2 := grothendieck_realMatrix_complexVectors (M.map Complex.im) hu hv
  have hr := signBilinNorm_re_le_complexDiscBilinNorm M
  have hi := signBilinNorm_im_le_complexDiscBilinNorm M
  calc ‖(∑ i, ∑ j, ((M.map Complex.re) i j : ℂ) * inner ℂ (u i) (v j)) +
        Complex.I * (∑ i, ∑ j, ((M.map Complex.im) i j : ℂ) * inner ℂ (u i) (v j))‖
      ≤ ‖∑ i, ∑ j, ((M.map Complex.re) i j : ℂ) * inner ℂ (u i) (v j)‖ +
        ‖Complex.I * (∑ i, ∑ j, ((M.map Complex.im) i j : ℂ) * inner ℂ (u i) (v j))‖ :=
        norm_add_le _ _
    _ = ‖∑ i, ∑ j, ((M.map Complex.re) i j : ℂ) * inner ℂ (u i) (v j)‖ +
        ‖∑ i, ∑ j, ((M.map Complex.im) i j : ℂ) * inner ℂ (u i) (v j)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ krivineConstant * signBilinNorm (M.map Complex.re) +
        krivineConstant * signBilinNorm (M.map Complex.im) := add_le_add h1 h2
    _ ≤ krivineConstant * complexDiscBilinNorm M +
        krivineConstant * complexDiscBilinNorm M :=
        add_le_add (mul_le_mul_of_nonneg_left hr krivineConstant_pos.le)
          (mul_le_mul_of_nonneg_left hi krivineConstant_pos.le)
    _ = 2 * krivineConstant * complexDiscBilinNorm M := by ring

end ComplexGrothendieck

end Cslib.Analysis.Grothendieck
