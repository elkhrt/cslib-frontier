/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Tail Bounds and Stein Kernel for Berry–Esseen

This module develops the Gaussian Mills ratio, CDF derivative, and Stein equation solution
`steinSol` / `steinDeriv` used in the proof of the Berry–Esseen theorem
(`CslibFrontier.Foundations.Probability.BerryEsseen`).
-/

public section

namespace CslibFrontier.Foundations.Probability

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal Topology

private theorem setIntegral_comp_add_right_Ioi (f : ℝ → ℝ) (a d : ℝ) :
    ∫ s in Ioi a, f (s + d) = ∫ t in Ioi (a + d), f t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (fun t => (Ioi (a + d)).indicator f t) d]
  congr 1
  ext s
  simp only [Set.indicator, mem_Ioi]
  by_cases hs : a < s
  · have hs' : a + d < s + d := by linarith
    simp [hs, hs']
  · have hs' : ¬ a + d < s + d := by linarith
    simp [hs, hs']

/-- Standard normal upper tail bound `e^{x²/2} ∫_x^∞ e^{-t²/2} dt ≤ √(π / 2)` for `x ≥ 0`. -/
private theorem exp_mul_integral_Ioi_gaussian_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (x ^ 2 / 2) * ∫ t in Ioi x, Real.exp (-(t ^ 2 / 2)) ≤ √(Real.pi / 2) := by
  have hint : IntegrableOn (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) (Ioi 0) volume := by
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
    exact (h.congr (ae_of_all _ fun s => by dsimp; congr 1; ring)).integrableOn
  have hshift : Real.exp (x ^ 2 / 2) * ∫ t in Ioi x, Real.exp (-(t ^ 2 / 2)) =
      ∫ s in Ioi (0 : ℝ), Real.exp (-(x * s + s ^ 2 / 2)) := by
    rw [← integral_const_mul]
    have hcomp := setIntegral_comp_add_right_Ioi (fun t : ℝ => Real.exp (x ^ 2 / 2) *
      Real.exp (-(t ^ 2 / 2))) 0 x
    rw [zero_add] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hshift]
  have hle : ∫ s in Ioi (0 : ℝ), Real.exp (-(x * s + s ^ 2 / 2)) ≤
      ∫ s in Ioi (0 : ℝ), Real.exp (-(s ^ 2 / 2)) := by
    refine setIntegral_mono_on ?_ hint measurableSet_Ioi fun s hs => ?_
    · refine hint.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hs])
    · exact Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hs])
  refine hle.trans_eq ?_
  have hfull := integral_gaussian (1 / 2 : ℝ)
  have heven : ∫ s in Ioi (0 : ℝ), Real.exp (-(s ^ 2 / 2)) =
      (∫ s : ℝ, Real.exp (-(1 / 2 : ℝ) * s ^ 2)) / 2 := by
    have h1 : ∀ s : ℝ, Real.exp (-(s ^ 2 / 2)) = Real.exp (-(1 / 2 : ℝ) * s ^ 2) := fun s => by
      congr 1; ring
    simp_rw [h1]
    have hint_all : Integrable (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * s ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
      hint_all.integrableOn hint_all.integrableOn
    have hneg : ∫ s in Iic (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * s ^ 2) =
        ∫ s in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
      have hcomp := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun s : ℝ =>
        Real.exp (-(1 / 2 : ℝ) * s ^ 2))
      rw [neg_zero] at hcomp
      rw [← hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      congr 1; ring
    linarith
  rw [heven, hfull, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  have h2 : (2 : ℝ) = √4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  conv_lhs => rhs; rw [h2]
  rw [← Real.sqrt_div (by positivity)]
  congr 1
  ring

/-- Mills ratio bound: `x * e^{x²/2} ∫_x^∞ e^{-t²/2} dt ≤ 1` for `x ≥ 0`. -/
private theorem mul_exp_mul_integral_Ioi_gaussian_le_one {x : ℝ} (hx : 0 ≤ x) :
    x * (Real.exp (x ^ 2 / 2) * ∫ t in Ioi x, Real.exp (-(t ^ 2 / 2))) ≤ 1 := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hint_exp : IntegrableOn (fun s : ℝ => x * Real.exp (-(x * s))) (Ioi 0) volume := by
    have h := integrableOn_exp_mul_Ioi (show -x < 0 by linarith) 0
    exact (h.const_mul x).congr (ae_of_all _ fun s => by dsimp; simp [neg_mul])
  have hshift : x * (Real.exp (x ^ 2 / 2) * ∫ t in Ioi x, Real.exp (-(t ^ 2 / 2))) =
      ∫ s in Ioi (0 : ℝ), x * Real.exp (-(x * s + s ^ 2 / 2)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    have hcomp := setIntegral_comp_add_right_Ioi
      (fun t : ℝ => x * (Real.exp (x ^ 2 / 2) * Real.exp (-(t ^ 2 / 2)))) 0 x
    rw [zero_add] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [← Real.exp_add]
    congr 2
    ring
  rw [hshift]
  have hle : ∫ s in Ioi (0 : ℝ), x * Real.exp (-(x * s + s ^ 2 / 2)) ≤
      ∫ s in Ioi (0 : ℝ), x * Real.exp (-(x * s)) := by
    refine setIntegral_mono_on ?_ hint_exp measurableSet_Ioi fun s _ => ?_
    · refine hint_exp.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])) hx
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])) hx
  refine hle.trans_eq ?_
  rw [integral_const_mul]
  have heval := integral_exp_mul_Ioi (show -x < 0 by linarith) 0
  have heq : ∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) = ∫ s in Ioi (0 : ℝ), Real.exp (-x * s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ => by congr 1; ring
  rw [heq, heval]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hxpos.ne']

/-- Gaussian CDF as normalized integral of `exp(-t²/2)` over `Iic x`. -/
private theorem cdf_gaussianReal_eq_integral (x : ℝ) :
    cdf (gaussianReal 0 1) x = (√(2 * Real.pi))⁻¹ * ∫ t in Iic x, Real.exp (-(t ^ 2 / 2)) := by
  rw [cdf_eq_real, Measure.real_def,
    gaussianReal_apply_eq_integral (μ := 0) (v := 1) one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ =>
      gaussianPDFReal_nonneg 0 1 t),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  rw [neg_div]

/-- Gaussian upper tail `1 - Φ(x)` as normalized integral of `exp(-t²/2)` over `Ioi x`. -/
private theorem one_sub_cdf_gaussianReal_eq_integral (x : ℝ) :
    1 - cdf (gaussianReal 0 1) x =
      (√(2 * Real.pi))⁻¹ * ∫ t in Ioi x, Real.exp (-(t ^ 2 / 2)) := by
  have hint : Integrable (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) :=
    (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).congr
      (ae_of_all _ fun t => by dsimp; congr 1; ring)
  have htot : ∫ t : ℝ, Real.exp (-(t ^ 2 / 2)) = √(2 * Real.pi) := by
    have h1 := integral_gaussian (1 / 2 : ℝ)
    have heq : ∫ t : ℝ, Real.exp (-(t ^ 2 / 2)) = ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) :=
      integral_congr_ae (ae_of_all _ fun t => by dsimp; congr 1; ring)
    rw [heq, h1, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := x) hint.integrableOn hint.integrableOn
  rw [htot] at hsplit
  rw [cdf_gaussianReal_eq_integral]
  have hpos : √(2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [hpos]
  linarith

/-- Gaussian CDF symmetry: `Φ(-x) = 1 - Φ(x)`. -/
theorem cdf_gaussianReal_neg (x : ℝ) :
    cdf (gaussianReal 0 1) (-x) = 1 - cdf (gaussianReal 0 1) x := by
  rw [cdf_gaussianReal_eq_integral, one_sub_cdf_gaussianReal_eq_integral]
  congr 1
  have hcomp := integral_comp_neg_Ioi (c := x) (f := fun t : ℝ => Real.exp (-(t ^ 2 / 2)))
  rw [← hcomp]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  congr 1; ring

/-- Clean helper: `cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) 0 = ∫ t in 0..y, pdf t`. -/
theorem cdf_gaussianReal_sub_zero (y : ℝ) :
    cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) 0 =
      ∫ t in (0 : ℝ)..y, gaussianPDFReal 0 1 t := by
  have hint : Integrable (fun t : ℝ => gaussianPDFReal 0 1 t) := integrable_gaussianPDFReal 0 1
  rw [cdf_eq_real, cdf_eq_real, Measure.real_def, Measure.real_def,
    gaussianReal_apply_eq_integral (μ := 0) (v := 1) one_ne_zero,
    gaussianReal_apply_eq_integral (μ := 0) (v := 1) one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ =>
      gaussianPDFReal_nonneg 0 1 t),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ =>
      gaussianPDFReal_nonneg 0 1 t)]
  rcases le_total 0 y with hy | hy
  · rw [intervalIntegral.integral_of_le hy]
    have hsplit : Iic y = Iic (0 : ℝ) ∪ Ioc 0 y := (Set.Iic_union_Ioc_eq_Iic hy).symm
    rw [hsplit, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hint.integrableOn hint.integrableOn]
    ring
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hy]
    have hsplit : Iic (0 : ℝ) = Iic y ∪ Ioc y 0 := (Set.Iic_union_Ioc_eq_Iic hy).symm
    rw [hsplit, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hint.integrableOn hint.integrableOn]
    ring

/-- Derivative of the standard normal CDF `Φ` is `gaussianPDFReal 0 1`. -/
theorem hasDerivAt_cdf_gaussianReal (x : ℝ) :
    HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 x) x := by
  have hfun : cdf (gaussianReal 0 1) =
      fun y => cdf (gaussianReal 0 1) 0 + ∫ t in (0 : ℝ)..y, gaussianPDFReal 0 1 t := by
    ext y
    linarith [cdf_gaussianReal_sub_zero y]
  have hcont_pdf : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal; fun_prop
  rw [hfun]
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hcont_pdf.intervalIntegrable 0 x)
    (hcont_pdf.stronglyMeasurableAtFilter _ _)
    hcont_pdf.continuousAt
  have h := (hasDerivAt_const x (cdf (gaussianReal 0 1) 0)).add hd
  rw [zero_add] at h
  exact h

/-- Stein solution `f_a(w)` for the indicator `1_{w < a}` under `N(0, 1)`. -/
@[expose] noncomputable def steinSol (a w : ℝ) : ℝ :=
  if w ≤ a then
    √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) a) *
      cdf (gaussianReal 0 1) w
  else
    √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) a *
      (1 - cdf (gaussianReal 0 1) w)

/-- Pointwise Stein derivative `df_a(w) = w f_a(w) + 1_{w < a} - Φ(a)`. -/
@[expose] noncomputable def steinDeriv (a w : ℝ) : ℝ :=
  w * steinSol a w + (if w < a then 1 else 0) - cdf (gaussianReal 0 1) a

theorem steinDeriv_eq (a w : ℝ) :
    steinDeriv a w = w * steinSol a w + (if w < a then 1 else 0) - cdf (gaussianReal 0 1) a :=
  rfl

theorem steinSol_nonneg (a w : ℝ) : 0 ≤ steinSol a w := by
  unfold steinSol
  have h0a := cdf_nonneg (gaussianReal 0 1) a
  have h1a := cdf_le_one (gaussianReal 0 1) a
  have h0w := cdf_nonneg (gaussianReal 0 1) w
  have h1w := cdf_le_one (gaussianReal 0 1) w
  split_ifs <;> positivity

theorem steinSol_le_two (a w : ℝ) : steinSol a w ≤ 2 := by
  have hsqrt_le : √(Real.pi / 2) ≤ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    linarith [Real.pi_lt_four]
  have htail_pos : ∀ x : ℝ, 0 ≤ x →
      √(2 * Real.pi) * Real.exp (x ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) x) ≤ √(Real.pi / 2) := by
    intro x hx
    rw [one_sub_cdf_gaussianReal_eq_integral]
    have hpos : √(2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have heq : √(2 * Real.pi) * Real.exp (x ^ 2 / 2) *
        ((√(2 * Real.pi))⁻¹ * ∫ t in Ioi x, Real.exp (-(t ^ 2 / 2))) =
        Real.exp (x ^ 2 / 2) * ∫ t in Ioi x, Real.exp (-(t ^ 2 / 2)) := by
      field_simp [hpos]
    rw [heq]
    exact exp_mul_integral_Ioi_gaussian_le hx
  have htail_neg : ∀ x : ℝ, x ≤ 0 →
      √(2 * Real.pi) * Real.exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x ≤ √(Real.pi / 2) := by
    intro x hx
    have h := htail_pos (-x) (by linarith)
    rw [neg_sq, cdf_gaussianReal_neg, sub_sub_cancel] at h
    exact h
  have h0a := cdf_nonneg (gaussianReal 0 1) a
  have h1a := cdf_le_one (gaussianReal 0 1) a
  have h0w := cdf_nonneg (gaussianReal 0 1) w
  have h1w := cdf_le_one (gaussianReal 0 1) w
  have hmono : Monotone (cdf (gaussianReal 0 1)) := monotone_cdf (gaussianReal 0 1)
  unfold steinSol
  split_ifs with hwa
  · rcases le_or_gt w 0 with hw0 | hw0
    · calc √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) a) *
            cdf (gaussianReal 0 1) w
          ≤ √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * 1 * cdf (gaussianReal 0 1) w := by
            have : 1 - cdf (gaussianReal 0 1) a ≤ 1 := by linarith
            gcongr
        _ = √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w := by ring
        _ ≤ √(Real.pi / 2) := htail_neg w hw0
        _ ≤ 2 := hsqrt_le
    · have ha : 1 - cdf (gaussianReal 0 1) a ≤ 1 - cdf (gaussianReal 0 1) w := by
        linarith [hmono hwa]
      calc √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) a) *
            cdf (gaussianReal 0 1) w
          ≤ √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) w) * 1 := by
            have hnn : 0 ≤ √(2 * Real.pi) * Real.exp (w ^ 2 / 2) := by positivity
            have h1 : √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) a) ≤
                √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) w) :=
              mul_le_mul_of_nonneg_left ha hnn
            nlinarith [mul_le_mul h1 h1w h0w (by positivity)]
        _ = √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) w) := by ring
        _ ≤ √(Real.pi / 2) := htail_pos w hw0.le
        _ ≤ 2 := hsqrt_le
  · push Not at hwa
    rcases le_or_gt 0 w with hw0 | hw0
    · calc √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) a *
            (1 - cdf (gaussianReal 0 1) w)
          ≤ √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * 1 * (1 - cdf (gaussianReal 0 1) w) := by
            have hnn : 0 ≤ 1 - cdf (gaussianReal 0 1) w := by linarith
            gcongr
        _ = √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) w) := by ring
        _ ≤ √(Real.pi / 2) := htail_pos w hw0
        _ ≤ 2 := hsqrt_le
    · have ha : cdf (gaussianReal 0 1) a ≤ cdf (gaussianReal 0 1) w := hmono hwa.le
      calc √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) a *
            (1 - cdf (gaussianReal 0 1) w)
          ≤ √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w * 1 := by
            have hnn : 0 ≤ √(2 * Real.pi) * Real.exp (w ^ 2 / 2) := by positivity
            have h1 : √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) a ≤
                √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w :=
              mul_le_mul_of_nonneg_left ha hnn
            have h2 : 1 - cdf (gaussianReal 0 1) w ≤ 1 := by linarith
            have h3 : 0 ≤ 1 - cdf (gaussianReal 0 1) w := by linarith
            exact mul_le_mul h1 h2 h3 (by positivity)
        _ = √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w := by ring
        _ ≤ √(Real.pi / 2) := htail_neg w hw0.le
        _ ≤ 2 := hsqrt_le

theorem abs_mul_steinSol_le_one (a w : ℝ) : |w * steinSol a w| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (steinSol_nonneg a w)]
  have hmills_pos : ∀ x : ℝ, 0 ≤ x →
      x * (√(2 * Real.pi) * Real.exp (x ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) x)) ≤ 1 := by
    intro x hx
    rw [one_sub_cdf_gaussianReal_eq_integral]
    have hpos : √(2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have heq : x * (√(2 * Real.pi) * Real.exp (x ^ 2 / 2) *
        ((√(2 * Real.pi))⁻¹ * ∫ t in Ioi x, Real.exp (-(t ^ 2 / 2)))) =
        x * (Real.exp (x ^ 2 / 2) * ∫ t in Ioi x, Real.exp (-(t ^ 2 / 2))) := by
      field_simp [hpos]
    rw [heq]
    exact mul_exp_mul_integral_Ioi_gaussian_le_one hx
  have hmills_neg : ∀ x : ℝ, x ≤ 0 →
      (-x) * (√(2 * Real.pi) * Real.exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x) ≤ 1 := by
    intro x hx
    have h := hmills_pos (-x) (by linarith)
    rw [neg_sq, cdf_gaussianReal_neg, sub_sub_cancel] at h
    exact h
  have h0a := cdf_nonneg (gaussianReal 0 1) a
  have h1a := cdf_le_one (gaussianReal 0 1) a
  have h0w := cdf_nonneg (gaussianReal 0 1) w
  have h1w := cdf_le_one (gaussianReal 0 1) w
  have hmono : Monotone (cdf (gaussianReal 0 1)) := monotone_cdf (gaussianReal 0 1)
  unfold steinSol
  split_ifs with hwa
  · rcases le_or_gt w 0 with hw0 | hw0
    · rw [abs_of_nonpos hw0]
      calc (-w) * (√(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) a) *
            cdf (gaussianReal 0 1) w)
          ≤ (-w) * (√(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            have : 1 - cdf (gaussianReal 0 1) a ≤ 1 := by linarith
            calc √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) a) *
                  cdf (gaussianReal 0 1) w
                ≤ √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * 1 * cdf (gaussianReal 0 1) w := by gcongr
              _ = √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w := by ring
        _ ≤ 1 := hmills_neg w hw0
    · rw [abs_of_pos hw0]
      have ha : 1 - cdf (gaussianReal 0 1) a ≤ 1 - cdf (gaussianReal 0 1) w := by
        linarith [hmono hwa]
      calc w * (√(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) a) *
            cdf (gaussianReal 0 1) w)
          ≤ w * (√(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) w)) := by
            refine mul_le_mul_of_nonneg_left ?_ hw0.le
            have hnn : 0 ≤ √(2 * Real.pi) * Real.exp (w ^ 2 / 2) := by positivity
            have h1 : √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) a) ≤
                √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) w) :=
              mul_le_mul_of_nonneg_left ha hnn
            nlinarith [mul_le_mul h1 h1w h0w (by positivity)]
        _ ≤ 1 := hmills_pos w hw0.le
  · push Not at hwa
    rcases le_or_gt 0 w with hw0 | hw0
    · rw [abs_of_nonneg hw0]
      calc w * (√(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) a *
            (1 - cdf (gaussianReal 0 1) w))
          ≤ w * (√(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) w)) := by
            refine mul_le_mul_of_nonneg_left ?_ hw0
            have hnn : 0 ≤ 1 - cdf (gaussianReal 0 1) w := by linarith
            calc √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) a *
                  (1 - cdf (gaussianReal 0 1) w)
                ≤ √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * 1 * (1 - cdf (gaussianReal 0 1) w) := by
                  gcongr
              _ = √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) w) := by ring
        _ ≤ 1 := hmills_pos w hw0
    · rw [abs_of_neg hw0]
      have ha : cdf (gaussianReal 0 1) a ≤ cdf (gaussianReal 0 1) w := hmono hwa.le
      calc (-w) * (√(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) a *
            (1 - cdf (gaussianReal 0 1) w))
          ≤ (-w) * (√(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            have hnn : 0 ≤ √(2 * Real.pi) * Real.exp (w ^ 2 / 2) := by positivity
            have h1 : √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) a ≤
                √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w :=
              mul_le_mul_of_nonneg_left ha hnn
            have h2 : 1 - cdf (gaussianReal 0 1) w ≤ 1 := by linarith
            have h3 : 0 ≤ 1 - cdf (gaussianReal 0 1) w := by linarith
            nlinarith [mul_le_mul h1 h2 h3 (by positivity)]
        _ ≤ 1 := hmills_neg w hw0.le

theorem abs_steinDeriv_le_two (a w : ℝ) : |steinDeriv a w| ≤ 2 := by
  unfold steinDeriv
  have h1 := abs_mul_steinSol_le_one a w
  have h0 := cdf_nonneg (gaussianReal 0 1) a
  have hle := cdf_le_one (gaussianReal 0 1) a
  have h2 : |(if w < a then (1 : ℝ) else 0) - cdf (gaussianReal 0 1) a| ≤ 1 := by
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  calc |w * steinSol a w + (if w < a then 1 else 0) - cdf (gaussianReal 0 1) a|
      = |w * steinSol a w + ((if w < a then 1 else 0) - cdf (gaussianReal 0 1) a)| := by ring_nf
    _ ≤ |w * steinSol a w| + |(if w < a then 1 else 0) - cdf (gaussianReal 0 1) a| :=
        abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

theorem continuous_steinSol (a : ℝ) : Continuous (steinSol a) := by
  have hcont_cdf : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_cdf_gaussianReal x).continuousAt
  have h1 : Continuous (fun w : ℝ =>
      √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) a) *
        cdf (gaussianReal 0 1) w) := by fun_prop
  have h2 : Continuous (fun w : ℝ =>
      √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) a *
        (1 - cdf (gaussianReal 0 1) w)) := by fun_prop
  refine Continuous.if_le h1 h2 continuous_id continuous_const fun w hw => ?_
  subst hw
  ring

theorem hasDerivAt_steinSol_of_ne {a w : ℝ} (hw : w ≠ a) :
    HasDerivAt (steinSol a) (steinDeriv a w) w := by
  have hpos : √(2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hpdf_eq : gaussianPDFReal 0 1 w = (√(2 * Real.pi))⁻¹ * Real.exp (-(w ^ 2 / 2)) := by
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    congr 1; congr 1; ring
  have hexp_d : HasDerivAt (fun x : ℝ => Real.exp (x ^ 2 / 2)) (w * Real.exp (w ^ 2 / 2)) w := by
    have hd : HasDerivAt (fun x : ℝ => x ^ 2 / 2) w w := by
      convert (hasDerivAt_pow 2 w).div_const 2 using 1
      ring
    simpa [mul_comm] using hd.exp
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · have hEq : steinSol a =ᶠ[𝓝 w] fun x =>
        √(2 * Real.pi) * Real.exp (x ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) a) *
          cdf (gaussianReal 0 1) x := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      simp [steinSol, le_of_lt (mem_Iio.mp hx)]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
    have hprod := ((hexp_d.const_mul (√(2 * Real.pi))).mul_const
      (1 - cdf (gaussianReal 0 1) a)).mul (hasDerivAt_cdf_gaussianReal w)
    convert hprod using 1
    simp only [steinDeriv, steinSol, hlt.le, hlt, ↓reduceIte, hpdf_eq]
    have hcancel : Real.exp (w ^ 2 / 2) * Real.exp (-(w ^ 2 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc w * (√(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) a) *
            cdf (gaussianReal 0 1) w) + 1 - cdf (gaussianReal 0 1) a
        = w * (√(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) a) *
            cdf (gaussianReal 0 1) w) +
          (√(2 * Real.pi) * (√(2 * Real.pi))⁻¹) * (Real.exp (w ^ 2 / 2) * Real.exp (-(w ^ 2 / 2))) *
            (1 - cdf (gaussianReal 0 1) a) := by
          rw [mul_inv_cancel₀ hpos, hcancel]; ring
      _ = √(2 * Real.pi) * (w * Real.exp (w ^ 2 / 2)) * (1 - cdf (gaussianReal 0 1) a) *
            cdf (gaussianReal 0 1) w +
          √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) a) *
            ((√(2 * Real.pi))⁻¹ * Real.exp (-(w ^ 2 / 2))) := by ring
  · have hEq : steinSol a =ᶠ[𝓝 w] fun x =>
        √(2 * Real.pi) * Real.exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) a *
          (1 - cdf (gaussianReal 0 1) x) := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      simp [steinSol, not_le.mpr (mem_Ioi.mp hx)]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
    have h1sub : HasDerivAt (fun x => 1 - cdf (gaussianReal 0 1) x) (-gaussianPDFReal 0 1 w) w := by
      have hd := (hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_cdf_gaussianReal w)
      rw [zero_sub] at hd
      exact hd
    have hprod := ((hexp_d.const_mul (√(2 * Real.pi))).mul_const
      (cdf (gaussianReal 0 1) a)).mul h1sub
    convert hprod using 1
    simp only [steinDeriv, steinSol, not_le.mpr hgt, not_lt.mpr hgt.le, ↓reduceIte, hpdf_eq]
    have hcancel : Real.exp (w ^ 2 / 2) * Real.exp (-(w ^ 2 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc w * (√(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) a *
            (1 - cdf (gaussianReal 0 1) w)) + 0 - cdf (gaussianReal 0 1) a
        = w * (√(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) a *
            (1 - cdf (gaussianReal 0 1) w)) -
          (√(2 * Real.pi) * (√(2 * Real.pi))⁻¹) * (Real.exp (w ^ 2 / 2) * Real.exp (-(w ^ 2 / 2))) *
            cdf (gaussianReal 0 1) a := by
          rw [mul_inv_cancel₀ hpos, hcancel]; ring
      _ = √(2 * Real.pi) * (w * Real.exp (w ^ 2 / 2)) * cdf (gaussianReal 0 1) a *
            (1 - cdf (gaussianReal 0 1) w) +
          √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) a *
            -((√(2 * Real.pi))⁻¹ * Real.exp (-(w ^ 2 / 2))) := by ring

theorem intervalIntegrable_steinDeriv (a u v : ℝ) :
    IntervalIntegrable (steinDeriv a) volume u v := by
  have hmeas : Measurable (steinDeriv a) := by
    unfold steinDeriv
    have hc1 : Measurable (steinSol a) := (continuous_steinSol a).measurable
    have hc2 : Measurable (fun w : ℝ => if w < a then (1 : ℝ) else 0) :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    exact ((measurable_id.mul hc1).add hc2).sub measurable_const
  refine (IntervalIntegrable.mono_fun' (g := fun _ => (2 : ℝ)) intervalIntegrable_const
    hmeas.aestronglyMeasurable ?_)
  exact ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using abs_steinDeriv_le_two a w

theorem steinSol_sub_eq_integral (a u v : ℝ) :
    steinSol a v - steinSol a u = ∫ t in u..v, steinDeriv a t := by
  have hsub_le : ∀ x y : ℝ, x ≤ y → steinSol a y - steinSol a x = ∫ t in x..y, steinDeriv a t := by
    intro x y hxy
    by_cases ha : a ∈ Ioo x y
    · have h1 : steinSol a a - steinSol a x = ∫ t in x..a, steinDeriv a t := by
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.1.le
          (continuous_steinSol a).continuousOn
          (fun t ht => hasDerivAt_steinSol_of_ne (ne_of_lt ht.2))
          (intervalIntegrable_steinDeriv a x a)).symm
      have h2 : steinSol a y - steinSol a a = ∫ t in a..y, steinDeriv a t := by
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2.le
          (continuous_steinSol a).continuousOn
          (fun t ht => hasDerivAt_steinSol_of_ne (ne_of_gt ht.1))
          (intervalIntegrable_steinDeriv a a y)).symm
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_steinDeriv a x a) (intervalIntegrable_steinDeriv a a y), ← h1, ← h2]
      ring
    · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
        (continuous_steinSol a).continuousOn
        (fun t ht => hasDerivAt_steinSol_of_ne (fun h => ha (h ▸ ht)))
        (intervalIntegrable_steinDeriv a x y)).symm
  rcases le_total u v with huv | hvu
  · exact hsub_le u v huv
  · rw [intervalIntegral.integral_symm, ← hsub_le v u hvu]
    ring

theorem abs_steinSol_sub_le (a u v : ℝ) :
    |steinSol a v - steinSol a u| ≤ 2 * |v - u| := by
  rw [steinSol_sub_eq_integral]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v)
    (f := steinDeriv a) (C :=
      2) (fun t _ => by simpa [Real.norm_eq_abs] using abs_steinDeriv_le_two a t)
  simpa [Real.norm_eq_abs, mul_comm] using h

theorem abs_steinDeriv_sub_le (a u h : ℝ) :
    |steinDeriv a (u + h) - steinDeriv a u| ≤
      2 * (1 + |u|) * |h| + (if u ∈ Icc (a - |h|) (a + |h|) then 1 else 0) := by
  have hlin : |(u + h) * steinSol a (u + h) - u * steinSol a u| ≤ 2 * (1 + |u|) * |h| := by
    have hsplit : (u + h) * steinSol a (u + h) - u * steinSol a u =
        h * steinSol a (u + h) + u * (steinSol a (u + h) - steinSol a u) := by ring
    rw [hsplit]
    calc |h * steinSol a (u + h) + u * (steinSol a (u + h) - steinSol a u)|
        ≤ |h * steinSol a (u + h)| + |u * (steinSol a (u + h) - steinSol a u)| := abs_add_le _ _
      _ = |h| * steinSol a (u + h) + |u| * |steinSol a (u + h) - steinSol a u| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (steinSol_nonneg a (u + h))]
      _ ≤ |h| * 2 + |u| * (2 * |(u + h) - u|) := by
          gcongr
          · exact steinSol_le_two a (u + h)
          · exact abs_steinSol_sub_le a u (u + h)
      _ = 2 * (1 + |u|) * |h| := by simp [add_sub_cancel_left]; ring
  have hind : |(if u + h < a then (1 : ℝ) else 0) - (if u < a then 1 else 0)| ≤
      (if u ∈ Icc (a - |h|) (a + |h|) then 1 else 0) := by
    by_cases hmem : u ∈ Icc (a - |h|) (a + |h|)
    · simp only [hmem, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hmem, ↓reduceIte]
      have hcases : u < a - |h| ∨ a + |h| < u := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hmem
        exact hmem
      rcases hcases with hlt | hgt
      · have h1 : u < a := by linarith [abs_nonneg h]
        have h2 : u + h < a := by linarith [le_abs_self h]
        simp [h1, h2]
      · have h1 : ¬ u < a := by linarith [abs_nonneg h]
        have h2 : ¬ u + h < a := by linarith [neg_abs_le h]
        simp [h1, h2]
  have hdiff : steinDeriv a (u + h) - steinDeriv a u =
      ((u + h) * steinSol a (u + h) - u * steinSol a u) +
        ((if u + h < a then 1 else 0) - (if u < a then 1 else 0)) := by
    unfold steinDeriv; ring
  rw [hdiff]
  exact (abs_add_le _ _).trans (add_le_add hlin hind)

theorem measurable_steinDeriv (a : ℝ) : Measurable (steinDeriv a) := by
  unfold steinDeriv
  exact ((measurable_id.mul (continuous_steinSol a).measurable).add
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)).sub measurable_const


end CslibFrontier.Foundations.Probability
