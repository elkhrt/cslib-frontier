module

public import CslibFrontier.Foundations.Probability.Gaussian.Borell
import CslibFrontier.Foundations.Probability.Gaussian.NoiseSemigroup
public import CslibFrontier.Foundations.Probability.Gaussian.NoiseSmooth
public import CslibFrontier.Foundations.Probability.Gaussian.OrnsteinUhlenbeck
import CslibFrontier.Foundations.Probability.Gaussian.QuadrantDeriv
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# One-Dimensional Ornstein–Uhlenbeck Heat Flow for Borell's Inequality

This module establishes the one-dimensional Ornstein–Uhlenbeck heat-flow monotonicity of the
Mossel–Neeman Lyapunov functional `borellPsi`, showing that `r ↦ borellPsi ρ f g r` is antitone on
`(0, 1)`. The boundary limits `r → 0⁺`, `r → 1⁻`, tensorization, and applications live in
`CslibFrontier.Foundations.Probability.Gaussian.BorellTwoFunction`.

## Main definitions

* `ProbabilityTheory.ouKernel`: the one-dimensional Ornstein–Uhlenbeck transition density.
* `ProbabilityTheory.ou1D`: the one-dimensional Ornstein–Uhlenbeck semigroup `P_r f`.
* `ProbabilityTheory.borellPsi`: the Mossel–Neeman heat-flow functional along `r ∈ (0, 1)`.

## Main results

* `ProbabilityTheory.ou1D_eq_gaussianNoiseOp`: identification of `ou1D` with `gaussianNoiseOp`.
* `ProbabilityTheory.antitoneOn_borellPsi`: antitonicity of `borellPsi ρ f g` on `(0, 1)`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

/-! ### One-dimensional Ornstein–Uhlenbeck kernel and heat equation -/

/-- The one-dimensional Ornstein–Uhlenbeck transition density
`(2 π (1 - r²))⁻¹/² exp(-(y - r x)² / (2 (1 - r²)))`. -/
noncomputable def ouKernel (r x y : ℝ) : ℝ :=
  (√(2 * π * (1 - r ^ 2)))⁻¹ * rexp (-(y - r * x) ^ 2 / (2 * (1 - r ^ 2)))

theorem ouKernel_eq (r x y : ℝ) :
    ouKernel r x y =
      (√(2 * π * (1 - r ^ 2)))⁻¹ * rexp (-(y - r * x) ^ 2 / (2 * (1 - r ^ 2))) := by
  rw [ouKernel]

private noncomputable def ouKernelDx (r x y : ℝ) : ℝ :=
  r * (y - r * x) / (1 - r ^ 2) * ouKernel r x y

private noncomputable def ouKernelDxx (r x y : ℝ) : ℝ :=
  r ^ 2 * ((y - r * x) ^ 2 - (1 - r ^ 2)) / (1 - r ^ 2) ^ 2 * ouKernel r x y

private noncomputable def ouKernelDr (r x y : ℝ) : ℝ :=
  (r * (1 - r ^ 2) + x * (y - r * x) * (1 - r ^ 2) - r * (y - r * x) ^ 2) / (1 - r ^ 2) ^ 2 *
    ouKernel r x y

/-- The one-dimensional Ornstein–Uhlenbeck semigroup `(P_r f)(x) = ∫ f(y) ouKernel r x y dy`. -/
noncomputable def ou1D (r : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, f y * ouKernel r x y

theorem ou1D_eq (r : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ou1D r f x = ∫ y, f y * ouKernel r x y := by
  rw [ou1D]

private theorem one_sub_sq_pos {r : ℝ} (hr : |r| < 1) : 0 < 1 - r ^ 2 :=
  sub_pos.2 ((sq_lt_one_iff_abs_lt_one r).2 hr)

private theorem ouKernel_eq_gaussianPDFReal {r : ℝ} (hr : |r| < 1) (x y : ℝ) :
    ouKernel r x y = gaussianPDFReal (r * x) (1 - r ^ 2).toNNReal y := by
  have hv : 0 ≤ 1 - r ^ 2 := (one_sub_sq_pos hr).le
  simp only [ouKernel, gaussianPDFReal_def, Real.coe_toNNReal _ hv]

private theorem gaussianReal_map_noisy1D (a : ℝ) {r : ℝ} (hr : |r| < 1) :
    (gaussianReal 0 1).map (fun z => a + √(1 - r ^ 2) * z) =
      gaussianReal a (1 - r ^ 2).toNNReal := by
  have hv : 0 ≤ 1 - r ^ 2 := (one_sub_sq_pos hr).le
  rw [show (fun z => a + √(1 - r ^ 2) * z) = (fun s => a + s) ∘ fun z => √(1 - r ^ 2) * z
      from rfl, ← Measure.map_map (measurable_const_add a) (measurable_const_mul _),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  exact congrArg₂ _ (by ring) (Subtype.ext (by simp [Real.sq_sqrt hv, Real.coe_toNNReal _ hv]))

private theorem integral_mul_ouKernel_eq_gaussianReal {r : ℝ} (hr : |r| < 1) (x : ℝ)
    {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ y, h y * ouKernel r x y =
      ∫ z, h (r * x + √(1 - r ^ 2) * z) ∂gaussianReal 0 1 := by
  have hv : (1 - r ^ 2).toNNReal ≠ 0 := by
    simpa [sub_pos] using (sq_lt_one_iff_abs_lt_one r).2 hr
  rw [← integral_map (by fun_prop : Measurable fun z => r * x + √(1 - r ^ 2) * z).aemeasurable
    hh.aestronglyMeasurable, gaussianReal_map_noisy1D (r * x) hr,
    gaussianReal_of_var_ne_zero _ hv,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [toReal_gaussianPDF, smul_eq_mul, ouKernel_eq_gaussianPDFReal hr, mul_comm]

private theorem ou1D_eq_gaussianReal {r : ℝ} (hr : |r| < 1) {f : ℝ → ℝ} (hf : Measurable f)
    (x : ℝ) :
    ou1D r f x = ∫ z, f (r * x + √(1 - r ^ 2) * z) ∂gaussianReal 0 1 :=
  integral_mul_ouKernel_eq_gaussianReal hr x hf

theorem ou1D_eq_gaussianNoiseOp {r : ℝ} (hr : |r| < 1) {f : ℝ → ℝ} (hf : Measurable f)
    (x : ℝ) :
    ou1D r f x = gaussianNoiseOp r (fun z : Fin 1 → ℝ => f (z 0)) (fun _ => x) := by
  rw [ou1D_eq_gaussianReal hr hf, gaussianNoiseOp]
  have hev : MeasurePreserving (fun g : Fin 1 → ℝ => g 0)
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval _ 0
  have hm : AEStronglyMeasurable (fun z => f (r * x + √(1 - r ^ 2) * z))
      (Measure.map (fun g : Fin 1 → ℝ => g 0) (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)) :=
    (hf.comp (by fun_prop : Measurable fun z => r * x + √(1 - r ^ 2) * z)).aestronglyMeasurable
  conv_lhs =>
    rw [← hev.map_eq, integral_map hev.measurable.aemeasurable hm]

theorem ou1D_mem_Icc {r : ℝ} (hr : |r| < 1) {f : ℝ → ℝ} (hf : Measurable f)
    {a b : ℝ} (hfab : ∀ y, f y ∈ Icc a b) (x : ℝ) :
    ou1D r f x ∈ Icc a b := by
  rw [ou1D_eq_gaussianReal hr hf]
  have hint : Integrable (fun z => f (r * x + √(1 - r ^ 2) * z)) (gaussianReal 0 1) :=
    Integrable.of_mem_Icc a b (hf.comp (by fun_prop)).aemeasurable (ae_of_all _ fun _ => hfab _)
  refine ⟨?_, ?_⟩
  · calc a = ∫ _ : ℝ, a ∂gaussianReal 0 1 := by simp
      _ ≤ _ := integral_mono (integrable_const a) hint fun _ => (hfab _).1
  · calc _ ≤ ∫ _ : ℝ, b ∂gaussianReal 0 1 :=
        integral_mono hint (integrable_const b) fun _ => (hfab _).2
      _ = b := by simp

private theorem hasDerivAt_ouKernel_x {r : ℝ} (hr : |r| < 1) (x y : ℝ) :
    HasDerivAt (fun x => ouKernel r x y) (ouKernelDx r x y) x := by
  have hv : 1 - r ^ 2 ≠ 0 := (one_sub_sq_pos hr).ne'
  have h1 : HasDerivAt (fun x => y - r * x) (-r) x := by
    convert (hasDerivAt_const x y).sub ((hasDerivAt_id x).const_mul r) using 1
    · funext t; simp
    · ring
  have h2 : HasDerivAt (fun x => -(y - r * x) ^ 2 / (2 * (1 - r ^ 2)))
      (r * (y - r * x) / (1 - r ^ 2)) x := by
    convert ((h1.pow 2).neg.div_const (2 * (1 - r ^ 2))) using 1
    field_simp
    ring
  have h3 := (h2.exp).const_mul (√(2 * π * (1 - r ^ 2)))⁻¹
  refine h3.congr_deriv ?_
  simp only [ouKernelDx, ouKernel]
  ring

private theorem hasDerivAt_ouKernelDx_x {r : ℝ} (hr : |r| < 1) (x y : ℝ) :
    HasDerivAt (fun x => ouKernelDx r x y) (ouKernelDxx r x y) x := by
  have hv : 1 - r ^ 2 ≠ 0 := (one_sub_sq_pos hr).ne'
  have h1 : HasDerivAt (fun x => r * (y - r * x) / (1 - r ^ 2)) (-r ^ 2 / (1 - r ^ 2)) x := by
    have h0 : HasDerivAt (fun x => y - r * x) (-r) x := by
      convert (hasDerivAt_const x y).sub ((hasDerivAt_id x).const_mul r) using 1
      · funext t; simp
      · ring
    convert ((h0.const_mul r).div_const (1 - r ^ 2)) using 1
    ring
  have h2 := h1.mul (hasDerivAt_ouKernel_x hr x y)
  refine h2.congr_deriv ?_
  simp only [ouKernelDxx, ouKernelDx]
  field_simp
  ring

private theorem hasDerivAt_ouKernel_r {r : ℝ} (hr : |r| < 1) (x y : ℝ) :
    HasDerivAt (fun r => ouKernel r x y) (ouKernelDr r x y) r := by
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos hr
  have hv' : 1 - r ^ 2 ≠ 0 := hv.ne'
  have h2pi : 0 < 2 * π * (1 - r ^ 2) := by positivity
  have hv_d : HasDerivAt (fun r => 1 - r ^ 2) (-2 * r) r := by
    convert (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r) using 1
    ring
  have hsq_d : HasDerivAt (fun r => √(2 * π * (1 - r ^ 2)))
      ((2 * π * (-2 * r)) / (2 * √(2 * π * (1 - r ^ 2)))) r :=
    (hv_d.const_mul (2 * π)).sqrt h2pi.ne'
  have hinv_d : HasDerivAt (fun r => (√(2 * π * (1 - r ^ 2)))⁻¹)
      (r / (1 - r ^ 2) * (√(2 * π * (1 - r ^ 2)))⁻¹) r := by
    have h0 := hsq_d.inv (sqrt_pos.2 h2pi).ne'
    refine h0.congr_deriv ?_
    have hsq : √(2 * π * (1 - r ^ 2)) ^ 2 = 2 * π * (1 - r ^ 2) := sq_sqrt h2pi.le
    have hne : √(2 * π * (1 - r ^ 2)) ≠ 0 := (sqrt_pos.2 h2pi).ne'
    field_simp
    rw [hsq]
    ring
  have hw_d : HasDerivAt (fun r => y - r * x) (-x) r := by
    convert (hasDerivAt_const r y).sub ((hasDerivAt_id r).mul_const x) using 1
    · funext s; simp
    · ring
  have hexp_arg : HasDerivAt (fun r => -(y - r * x) ^ 2 / (2 * (1 - r ^ 2)))
      ((x * (y - r * x) * (1 - r ^ 2) - r * (y - r * x) ^ 2) / (1 - r ^ 2) ^ 2) r := by
    have h0 := ((hw_d.pow 2).neg).div (hv_d.const_mul 2) (by positivity)
    refine h0.congr_deriv ?_
    simp only [Pi.neg_apply, Pi.pow_apply]
    field_simp
    ring
  have hprod := hinv_d.mul hexp_arg.exp
  refine hprod.congr_deriv ?_
  simp only [ouKernelDr, ouKernel]
  field_simp
  ring

private theorem ouKernel_heat_eq {r : ℝ} (hr : |r| < 1) (x y : ℝ) :
    r * ouKernelDr r x y = x * ouKernelDx r x y - ouKernelDxx r x y := by
  have hv : 1 - r ^ 2 ≠ 0 := (one_sub_sq_pos hr).ne'
  simp only [ouKernelDr, ouKernelDx, ouKernelDxx]
  field_simp
  ring

theorem integrable_exp_neg_div_eight :
    Integrable (fun y : ℝ => rexp (-y ^ 2 / 8)) := by
  have h := (integrable_gaussianPDFReal 0 (4 : ℝ≥0)).const_mul (√(2 * π * 4))
  refine h.congr (ae_of_all _ fun y => ?_)
  simp only [gaussianPDFReal_def, NNReal.coe_ofNat, sub_zero]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  norm_num

theorem ouKernel_le_exp_neg_div_four {r x y v0 R : ℝ} (hv0 : 0 < v0)
    (hrv : v0 ≤ 1 - r ^ 2) (hr1 : |r| ≤ 1) (hx : |x| ≤ R) :
    ouKernel r x y ≤ (√(2 * π * v0))⁻¹ * rexp (R ^ 2 / (2 * v0)) * rexp (-y ^ 2 / 4) := by
  have hv : 0 < 1 - r ^ 2 := hv0.trans_le hrv
  have h1 : 1 - r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
  have hrx : (r * x) ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs (r * x), ← sq_abs R, abs_mul]
    have hR : 0 ≤ R := (abs_nonneg x).trans hx
    rw [abs_of_nonneg hR]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_of_le_one_left (abs_nonneg x) hr1).trans hx) 2
  have hquad : y ^ 2 / 2 - R ^ 2 ≤ (y - r * x) ^ 2 := by
    nlinarith [sq_nonneg (y / 2 - r * x)]
  have hexp : -(y - r * x) ^ 2 / (2 * (1 - r ^ 2)) ≤ R ^ 2 / (2 * v0) + -y ^ 2 / 4 := by
    have hsub : -(y - r * x) ^ 2 / (2 * (1 - r ^ 2)) ≤ (R ^ 2 - y ^ 2 / 2) / (2 * (1 - r ^ 2)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hsplit : (R ^ 2 - y ^ 2 / 2) / (2 * (1 - r ^ 2)) =
        R ^ 2 / (2 * (1 - r ^ 2)) - y ^ 2 / (4 * (1 - r ^ 2)) := by
      have hv' : 1 - r ^ 2 ≠ 0 := hv.ne'
      field_simp
      ring
    have ha : R ^ 2 / (2 * (1 - r ^ 2)) ≤ R ^ 2 / (2 * v0) :=
      div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) (by linarith)
    have hb : y ^ 2 / 4 ≤ y ^ 2 / (4 * (1 - r ^ 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
    linarith
  have hsqrt : (√(2 * π * (1 - r ^ 2)))⁻¹ ≤ (√(2 * π * v0))⁻¹ := by
    gcongr
  calc ouKernel r x y
      ≤ (√(2 * π * v0))⁻¹ * rexp (R ^ 2 / (2 * v0) + -y ^ 2 / 4) := by
        unfold ouKernel
        gcongr
    _ = (√(2 * π * v0))⁻¹ * rexp (R ^ 2 / (2 * v0)) * rexp (-y ^ 2 / 4) := by
        rw [Real.exp_add]; ring

theorem poly_mul_exp_neg_div_four_le (y : ℝ) :
    (1 + |y| + y ^ 2) * rexp (-y ^ 2 / 4) ≤ 16 * rexp (-y ^ 2 / 8) := by
  have h1 : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (|y| - 1), sq_abs y]
  have h2 : 1 + y ^ 2 / 8 ≤ rexp (y ^ 2 / 8) := by linarith [add_one_le_exp (y ^ 2 / 8)]
  have h3 : 1 + |y| + y ^ 2 ≤ 16 * rexp (y ^ 2 / 8) := by nlinarith
  calc (1 + |y| + y ^ 2) * rexp (-y ^ 2 / 4)
      ≤ 16 * rexp (y ^ 2 / 8) * rexp (-y ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right h3 (exp_nonneg _)
    _ = 16 * rexp (-y ^ 2 / 8) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring

private theorem abs_ouKernelDx_le {r x y v0 R : ℝ} (hv0 : 0 < v0) (hrv : v0 ≤ 1 - r ^ 2)
    (hr1 : |r| ≤ 1) (hx : |x| ≤ R) :
    |ouKernelDx r x y| ≤
      (1 + R) / v0 * ((√(2 * π * v0))⁻¹ * rexp (R ^ 2 / (2 * v0))) * (16 * rexp (-y ^ 2 / 8)) := by
  have hv : 0 < 1 - r ^ 2 := hv0.trans_le hrv
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hK0 : 0 ≤ ouKernel r x y := by unfold ouKernel; positivity
  have hnum : |r * (y - r * x)| ≤ (1 + R) * (1 + |y| + y ^ 2) := by
    have hrx : |r * x| ≤ R := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg x) hr1).trans hx
    have hsub : |y - r * x| ≤ |y| + R := (abs_sub y (r * x)).trans (add_le_add le_rfl hrx)
    rw [abs_mul]
    calc |r| * |y - r * x| ≤ 1 * (|y| + R) := mul_le_mul hr1 hsub (abs_nonneg _) zero_le_one
      _ ≤ (1 + R) * (1 + |y| + y ^ 2) := by nlinarith [abs_nonneg y, sq_nonneg y]
  have hdiv : |r * (y - r * x) / (1 - r ^ 2)| ≤ (1 + R) / v0 * (1 + |y| + y ^ 2) := by
    rw [abs_div, abs_of_pos hv]
    calc |r * (y - r * x)| / (1 - r ^ 2)
        ≤ (1 + R) * (1 + |y| + y ^ 2) / v0 :=
          div_le_div₀ (by positivity) hnum hv0 hrv
      _ = (1 + R) / v0 * (1 + |y| + y ^ 2) := by ring
  rw [ouKernelDx, abs_mul, abs_of_nonneg hK0]
  calc |r * (y - r * x) / (1 - r ^ 2)| * ouKernel r x y
      ≤ ((1 + R) / v0 * (1 + |y| + y ^ 2)) *
          ((√(2 * π * v0))⁻¹ * rexp (R ^ 2 / (2 * v0)) * rexp (-y ^ 2 / 4)) :=
        mul_le_mul hdiv (ouKernel_le_exp_neg_div_four hv0 hrv hr1 hx) hK0 (by positivity)
    _ = (1 + R) / v0 * ((√(2 * π * v0))⁻¹ * rexp (R ^ 2 / (2 * v0))) *
          ((1 + |y| + y ^ 2) * rexp (-y ^ 2 / 4)) := by ring
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left (poly_mul_exp_neg_div_four_le y) (by positivity)

private theorem abs_ouKernelDxx_le {r x y v0 R : ℝ} (hv0 : 0 < v0) (hrv : v0 ≤ 1 - r ^ 2)
    (hr1 : |r| ≤ 1) (hx : |x| ≤ R) :
    |ouKernelDxx r x y| ≤
      (2 * R ^ 2 + 3) / v0 ^ 2 * ((√(2 * π * v0))⁻¹ * rexp (R ^ 2 / (2 * v0))) *
        (16 * rexp (-y ^ 2 / 8)) := by
  have hv : 0 < 1 - r ^ 2 := hv0.trans_le hrv
  have h1 : 1 - r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
  have hK0 : 0 ≤ ouKernel r x y := by unfold ouKernel; positivity
  have hrx : (r * x) ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs (r * x), abs_mul]
    have hR : 0 ≤ R := (abs_nonneg x).trans hx
    exact (pow_le_pow_left₀ (by positivity)
      ((mul_le_of_le_one_left (abs_nonneg x) hr1).trans hx) 2)
  have hsq : (y - r * x) ^ 2 ≤ 2 * y ^ 2 + 2 * R ^ 2 := by
    nlinarith [sq_nonneg (y + r * x)]
  have hnum : |r ^ 2 * ((y - r * x) ^ 2 - (1 - r ^ 2))| ≤
      (2 * R ^ 2 + 3) * (1 + |y| + y ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    have hdiff : |(y - r * x) ^ 2 - (1 - r ^ 2)| ≤ 2 * y ^ 2 + 2 * R ^ 2 + 1 := by
      rw [abs_le]
      constructor <;> linarith [sq_nonneg (y - r * x), sq_nonneg y, sq_nonneg R]
    have hr2 : r ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one r).2 hr1
    calc r ^ 2 * |(y - r * x) ^ 2 - (1 - r ^ 2)|
        ≤ 1 * (2 * y ^ 2 + 2 * R ^ 2 + 1) := mul_le_mul hr2 hdiff (abs_nonneg _) zero_le_one
      _ ≤ (2 * R ^ 2 + 3) * (1 + |y| + y ^ 2) := by
        nlinarith [abs_nonneg y, sq_nonneg y, sq_nonneg R]
  have hdiv : |r ^ 2 * ((y - r * x) ^ 2 - (1 - r ^ 2)) / (1 - r ^ 2) ^ 2| ≤
      (2 * R ^ 2 + 3) / v0 ^ 2 * (1 + |y| + y ^ 2) := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hv)]
    calc |r ^ 2 * ((y - r * x) ^ 2 - (1 - r ^ 2))| / (1 - r ^ 2) ^ 2
        ≤ (2 * R ^ 2 + 3) * (1 + |y| + y ^ 2) / v0 ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hv0) (pow_le_pow_left₀ hv0.le hrv 2)
      _ = (2 * R ^ 2 + 3) / v0 ^ 2 * (1 + |y| + y ^ 2) := by ring
  rw [ouKernelDxx, abs_mul, abs_of_nonneg hK0]
  calc |r ^ 2 * ((y - r * x) ^ 2 - (1 - r ^ 2)) / (1 - r ^ 2) ^ 2| * ouKernel r x y
      ≤ ((2 * R ^ 2 + 3) / v0 ^ 2 * (1 + |y| + y ^ 2)) *
          ((√(2 * π * v0))⁻¹ * rexp (R ^ 2 / (2 * v0)) * rexp (-y ^ 2 / 4)) :=
        mul_le_mul hdiv (ouKernel_le_exp_neg_div_four hv0 hrv hr1 hx) hK0 (by positivity)
    _ = (2 * R ^ 2 + 3) / v0 ^ 2 * ((√(2 * π * v0))⁻¹ * rexp (R ^ 2 / (2 * v0))) *
          ((1 + |y| + y ^ 2) * rexp (-y ^ 2 / 4)) := by ring
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left (poly_mul_exp_neg_div_four_le y) (by positivity)

private theorem abs_ouKernelDr_le {r x y v0 R : ℝ} (hv0 : 0 < v0) (hrv : v0 ≤ 1 - r ^ 2)
    (hr1 : |r| ≤ 1) (hx : |x| ≤ R) :
    |ouKernelDr r x y| ≤
      (3 * R ^ 2 + R + 3) / v0 ^ 2 * ((√(2 * π * v0))⁻¹ * rexp (R ^ 2 / (2 * v0))) *
        (16 * rexp (-y ^ 2 / 8)) := by
  have hv : 0 < 1 - r ^ 2 := hv0.trans_le hrv
  have h1 : 1 - r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hK0 : 0 ≤ ouKernel r x y := by unfold ouKernel; positivity
  have hrx : |r * x| ≤ R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg x) hr1).trans hx
  have hrx2 : (r * x) ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs (r * x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hrx 2
  have hsub : |y - r * x| ≤ |y| + R := (abs_sub y (r * x)).trans (add_le_add le_rfl hrx)
  have hsq : (y - r * x) ^ 2 ≤ 2 * y ^ 2 + 2 * R ^ 2 := by nlinarith [sq_nonneg (y + r * x)]
  have hnum : |r * (1 - r ^ 2) + x * (y - r * x) * (1 - r ^ 2) - r * (y - r ^ 2 * 0 - r * x) ^ 2| ≤
      (3 * R ^ 2 + R + 3) * (1 + |y| + y ^ 2) := by
    simp only [mul_zero, sub_zero]
    have t1 : |r * (1 - r ^ 2)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hv]
      nlinarith [abs_nonneg r]
    have t2 : |x * (y - r * x) * (1 - r ^ 2)| ≤ R * (|y| + R) := by
      rw [abs_mul, abs_mul, abs_of_pos hv]
      calc |x| * |y - r * x| * (1 - r ^ 2)
          ≤ |x| * |y - r * x| * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ R * (|y| + R) := by rw [mul_one]; exact mul_le_mul hx hsub (abs_nonneg _) hR
    have t3 : |r * (y - r * x) ^ 2| ≤ 2 * y ^ 2 + 2 * R ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (y - r * x))]
      calc |r| * (y - r * x) ^ 2 ≤ 1 * (2 * y ^ 2 + 2 * R ^ 2) :=
        mul_le_mul hr1 hsq (sq_nonneg _) zero_le_one
        _ = _ := one_mul _
    have htri : |r * (1 - r ^ 2) + x * (y - r * x) * (1 - r ^ 2) - r * (y - r * x) ^ 2| ≤
        1 + R * (|y| + R) + (2 * y ^ 2 + 2 * R ^ 2) := by
      have hA := abs_sub (r * (1 - r ^ 2) + x * (y - r * x) * (1 - r ^ 2)) (r * (y - r * x) ^ 2)
      have hB := abs_add_le (r * (1 - r ^ 2)) (x * (y - r * x) * (1 - r ^ 2))
      linarith
    nlinarith [abs_nonneg y, sq_nonneg y]
  simp only [mul_zero, sub_zero] at hnum
  have hdiv : |(r * (1 - r ^ 2) + x * (y - r * x) * (1 - r ^ 2) - r * (y - r * x) ^ 2) /
      (1 - r ^ 2) ^ 2| ≤ (3 * R ^ 2 + R + 3) / v0 ^ 2 * (1 + |y| + y ^ 2) := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hv)]
    calc _ ≤ (3 * R ^ 2 + R + 3) * (1 + |y| + y ^ 2) / v0 ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hv0) (pow_le_pow_left₀ hv0.le hrv 2)
      _ = _ := by ring
  rw [ouKernelDr, abs_mul, abs_of_nonneg hK0]
  calc _ ≤ ((3 * R ^ 2 + R + 3) / v0 ^ 2 * (1 + |y| + y ^ 2)) *
          ((√(2 * π * v0))⁻¹ * rexp (R ^ 2 / (2 * v0)) * rexp (-y ^ 2 / 4)) :=
        mul_le_mul hdiv (ouKernel_le_exp_neg_div_four hv0 hrv hr1 hx) hK0 (by positivity)
    _ = (3 * R ^ 2 + R + 3) / v0 ^ 2 * ((√(2 * π * v0))⁻¹ * rexp (R ^ 2 / (2 * v0))) *
          ((1 + |y| + y ^ 2) * rexp (-y ^ 2 / 4)) := by ring
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left (poly_mul_exp_neg_div_four_le y) (by positivity)

private theorem hasDerivAt_ou1D_x {r : ℝ} (hr : |r| < 1) {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    HasDerivAt (ou1D r f) (∫ y, f y * ouKernelDx r x y) x := by
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos hr
  set R := |x| + 1
  set C := (1 + R) / (1 - r ^ 2) * ((√(2 * π * (1 - r ^ 2)))⁻¹ * rexp (R ^ 2 / (2 * (1 -
    r ^ 2)))) * 16
  have hmeas_F (x' : ℝ) : AEStronglyMeasurable (fun y => f y * ouKernel r x' y) volume :=
    (hf.mul (by unfold ouKernel; fun_prop)).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (fun y => f y * ouKernelDx r x y) volume :=
    (hf.mul (by unfold ouKernelDx ouKernel; fun_prop)).aestronglyMeasurable
  have hint_F : Integrable (fun y => f y * ouKernel r x y) volume := by
    refine ((integrable_gaussianPDFReal (r * x) (1 - r ^ 2).toNNReal).mono'
      (hmeas_F x) (ae_of_all _ fun y => ?_))
    rw [ouKernel_eq_gaussianPDFReal hr, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hf01 y).1, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _) (hf01 y).2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (x - 1) (x + 1))
    (Ioo_mem_nhds (by linarith) (by linarith)) (.of_forall hmeas_F) hint_F hmeas_F'
    (bound := fun y => C * rexp (-y ^ 2 / 8)) (ae_of_all _ fun y x' hx' => ?_)
    (integrable_exp_neg_div_eight.const_mul C)
    (ae_of_all _ fun y x' _ => (hasDerivAt_ouKernel_x hr x' y).const_mul (f y))).2
  have hx'R : |x'| ≤ R := by
    rw [abs_le]
    rcases le_abs_self x, neg_le_abs x with ⟨h1, h2⟩
    constructor <;> linarith [hx'.1, hx'.2]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf01 y).1]
  calc f y * |ouKernelDx r x' y| ≤ 1 * |ouKernelDx r x' y| :=
        mul_le_mul_of_nonneg_right (hf01 y).2 (abs_nonneg _)
    _ = |ouKernelDx r x' y| := one_mul _
    _ ≤ C * rexp (-y ^ 2 / 8) := by
        simpa only [C, mul_assoc] using abs_ouKernelDx_le hv le_rfl hr.le hx'R

/-- `ou1D r f` is continuous on `ℝ` for every `|r| < 1` and measurable `f : ℝ → [0, 1]`. -/
theorem continuous_ou1D {r : ℝ} (hr : |r| < 1) {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ y, f y ∈ Icc 0 1) : Continuous (ou1D r f) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_ou1D_x hr hf hf01 x).continuousAt

private theorem hasDerivAt_deriv_ou1D_x {r : ℝ} (hr : |r| < 1) {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    HasDerivAt (deriv (ou1D r f)) (∫ y, f y * ouKernelDxx r x y) x := by
  have heq : deriv (ou1D r f) = fun x' => ∫ y, f y * ouKernelDx r x' y :=
    funext fun x' => (hasDerivAt_ou1D_x hr hf hf01 x').deriv
  rw [heq]
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos hr
  set R := |x| + 1
  set C := (2 * R ^ 2 + 3) / (1 - r ^ 2) ^ 2 *
    ((√(2 * π * (1 - r ^ 2)))⁻¹ * rexp (R ^ 2 / (2 * (1 - r ^ 2)))) * 16
  have hmeas_F (x' : ℝ) : AEStronglyMeasurable (fun y => f y * ouKernelDx r x' y) volume :=
    (hf.mul (by unfold ouKernelDx ouKernel; fun_prop)).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (fun y => f y * ouKernelDxx r x y) volume :=
    (hf.mul (by unfold ouKernelDxx ouKernel; fun_prop)).aestronglyMeasurable
  have hint_F : Integrable (fun y => f y * ouKernelDx r x y) volume := by
    set C0 := (1 + R) / (1 - r ^ 2) *
      ((√(2 * π * (1 - r ^ 2)))⁻¹ * rexp (R ^ 2 / (2 * (1 - r ^ 2)))) * 16
    refine (integrable_exp_neg_div_eight.const_mul C0).mono' (hmeas_F x) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf01 y).1]
    calc f y * |ouKernelDx r x y| ≤ |ouKernelDx r x y| :=
          mul_le_of_le_one_left (abs_nonneg _) (hf01 y).2
      _ ≤ C0 * rexp (-y ^ 2 / 8) := by
          simpa only [C0, mul_assoc] using abs_ouKernelDx_le hv le_rfl hr.le (by linarith : |x| ≤ R)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (x - 1) (x + 1))
    (Ioo_mem_nhds (by linarith) (by linarith)) (.of_forall hmeas_F) hint_F hmeas_F'
    (bound := fun y => C * rexp (-y ^ 2 / 8)) (ae_of_all _ fun y x' hx' => ?_)
    (integrable_exp_neg_div_eight.const_mul C)
    (ae_of_all _ fun y x' _ => (hasDerivAt_ouKernelDx_x hr x' y).const_mul (f y))).2
  have hx'R : |x'| ≤ R := by
    rw [abs_le]
    rcases le_abs_self x, neg_le_abs x with ⟨h1, h2⟩
    constructor <;> linarith [hx'.1, hx'.2]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf01 y).1]
  calc f y * |ouKernelDxx r x' y| ≤ |ouKernelDxx r x' y| :=
        mul_le_of_le_one_left (abs_nonneg _) (hf01 y).2
    _ ≤ C * rexp (-y ^ 2 / 8) := by
        simpa only [C, mul_assoc] using abs_ouKernelDxx_le hv le_rfl hr.le hx'R

private theorem hasDerivAt_ou1D_r {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    HasDerivAt (fun r => ou1D r f x) (∫ y, f y * ouKernelDr r x y) r := by
  have hr : |r| < 1 := abs_lt.2 ⟨by linarith, hr1⟩
  set δ := min (r / 2) ((1 - r) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  set b := r + δ
  have hb1 : b < 1 := by
    have : δ ≤ (1 - r) / 2 := min_le_right _ _
    linarith
  have ha0 : 0 < r - δ := by
    have : δ ≤ r / 2 := min_le_left _ _
    linarith
  set v0 := 1 - b ^ 2
  have hv0 : 0 < v0 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one b).2 (abs_lt.2 ⟨by linarith, hb1⟩))
  set R := |x|
  set C := (3 * R ^ 2 + R + 3) / v0 ^ 2 *
    ((√(2 * π * v0))⁻¹ * rexp (R ^ 2 / (2 * v0))) * 16
  have hmeas_F (r' : ℝ) : AEStronglyMeasurable (fun y => f y * ouKernel r' x y) volume :=
    (hf.mul (by unfold ouKernel; fun_prop)).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (fun y => f y * ouKernelDr r x y) volume :=
    (hf.mul (by unfold ouKernelDr ouKernel; fun_prop)).aestronglyMeasurable
  have hint_F : Integrable (fun y => f y * ouKernel r x y) volume := by
    refine ((integrable_gaussianPDFReal (r * x) (1 - r ^ 2).toNNReal).mono'
      (hmeas_F r) (ae_of_all _ fun y => ?_))
    rw [ouKernel_eq_gaussianPDFReal hr, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hf01 y).1, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _) (hf01 y).2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (r - δ) (r + δ))
    (F := fun r' y => f y * ouKernel r' x y) (F' := fun r' y => f y * ouKernelDr r' x y)
    (Ioo_mem_nhds (by linarith) (by linarith)) (.of_forall hmeas_F) hint_F hmeas_F'
    (bound := fun y => C * rexp (-y ^ 2 / 8)) (ae_of_all _ fun y r' hr' => ?_)
    (integrable_exp_neg_div_eight.const_mul C)
    (ae_of_all _ fun y r' hr' => ?_)).2
  · have hr'pos : 0 < r' := ha0.trans hr'.1
    have hr'lt : r' < b := hr'.2
    have hrv : v0 ≤ 1 - r' ^ 2 := by nlinarith
    have hr'1 : |r'| ≤ 1 := by rw [abs_of_pos hr'pos]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf01 y).1]
    calc f y * |ouKernelDr r' x y| ≤ |ouKernelDr r' x y| :=
          mul_le_of_le_one_left (abs_nonneg _) (hf01 y).2
      _ ≤ C * rexp (-y ^ 2 / 8) := by
          simpa only [C, mul_assoc] using abs_ouKernelDr_le hv0 hrv hr'1 le_rfl
  · have hr'abs : |r'| < 1 := abs_lt.2 ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
    exact (hasDerivAt_ouKernel_r hr'abs x y).const_mul (f y)

private theorem ou1D_heat_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    r * deriv (fun r => ou1D r f x) r =
      x * deriv (ou1D r f) x - deriv (deriv (ou1D r f)) x := by
  have hr : |r| < 1 := abs_lt.2 ⟨by linarith, hr1⟩
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos hr
  rw [(hasDerivAt_ou1D_r hr0 hr1 hf hf01 x).deriv, (hasDerivAt_ou1D_x hr hf hf01 x).deriv,
    (hasDerivAt_deriv_ou1D_x hr hf hf01 x).deriv]
  set R := |x|
  have hint_dx : Integrable (fun y => f y * ouKernelDx r x y) volume := by
    set C0 := (1 + R) / (1 - r ^ 2) *
      ((√(2 * π * (1 - r ^ 2)))⁻¹ * rexp (R ^ 2 / (2 * (1 - r ^ 2)))) * 16
    refine (integrable_exp_neg_div_eight.const_mul C0).mono'
      (hf.mul (by unfold ouKernelDx ouKernel; fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf01 y).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf01 y).2).trans
      (by simpa only [C0, mul_assoc] using abs_ouKernelDx_le hv le_rfl hr.le le_rfl)
  have hint_dxx : Integrable (fun y => f y * ouKernelDxx r x y) volume := by
    set C0 := (2 * R ^ 2 + 3) / (1 - r ^ 2) ^ 2 *
      ((√(2 * π * (1 - r ^ 2)))⁻¹ * rexp (R ^ 2 / (2 * (1 - r ^ 2)))) * 16
    refine (integrable_exp_neg_div_eight.const_mul C0).mono'
      (hf.mul (by unfold ouKernelDxx ouKernel; fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf01 y).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf01 y).2).trans
      (by simpa only [C0, mul_assoc] using abs_ouKernelDxx_le hv le_rfl hr.le le_rfl)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hint_dx.const_mul x) hint_dxx]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  linear_combination f y * ouKernel_heat_eq hr x y

/-! ### Global bounds on derivatives of `ou1D` -/

private theorem deriv_ou1D_eq_gaussianReal {r : ℝ} (hr : |r| < 1) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    deriv (ou1D r f) x =
      r / √(1 - r ^ 2) * ∫ z, f (r * x + √(1 - r ^ 2) * z) * z ∂gaussianReal 0 1 := by
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos hr
  have hs : √(1 - r ^ 2) ≠ 0 := (sqrt_pos.2 hv).ne'
  rw [(hasDerivAt_ou1D_x hr hf hf01 x).deriv]
  have hrew : (fun y => f y * ouKernelDx r x y) =
      fun y => (f y * (r * (y - r * x) / (1 - r ^ 2))) * ouKernel r x y := by
    funext y; simp only [ouKernelDx]; ring
  rw [hrew, integral_mul_ouKernel_eq_gaussianReal hr x
    (h := fun y => f y * (r * (y - r * x) / (1 - r ^ 2))) (hf.mul (by fun_prop)),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  have hsq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := sq_sqrt hv.le
  field_simp
  rw [add_sub_cancel_left]
  linear_combination r * z * f (r * x + √(1 - r ^ 2) * z) * hsq

private theorem deriv_deriv_ou1D_eq_gaussianReal {r : ℝ} (hr : |r| < 1) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    deriv (deriv (ou1D r f)) x =
      r ^ 2 / (1 - r ^ 2) *
        ∫ z, f (r * x + √(1 - r ^ 2) * z) * (z ^ 2 - 1) ∂gaussianReal 0 1 := by
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos hr
  have hv' : 1 - r ^ 2 ≠ 0 := hv.ne'
  rw [(hasDerivAt_deriv_ou1D_x hr hf hf01 x).deriv]
  have hrew : (fun y => f y * ouKernelDxx r x y) =
      fun y => (f y * (r ^ 2 * ((y - r * x) ^ 2 - (1 - r ^ 2)) / (1 - r ^ 2) ^ 2)) *
        ouKernel r x y := by
    funext y; simp only [ouKernelDxx]; ring
  rw [hrew, integral_mul_ouKernel_eq_gaussianReal hr x
    (h := fun y => f y * (r ^ 2 * ((y - r * x) ^ 2 - (1 - r ^ 2)) / (1 - r ^ 2) ^ 2))
    (hf.mul (by fun_prop)), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  have hsq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := sq_sqrt hv.le
  have hsub : (r * x + √(1 - r ^ 2) * z - r * x) ^ 2 = (1 - r ^ 2) * z ^ 2 := by
    rw [add_sub_cancel_left, mul_pow, hsq]
  rw [hsub]
  field_simp

private theorem abs_deriv_ou1D_le {r : ℝ} (hr : |r| < 1) {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    |deriv (ou1D r f) x| ≤ (√(1 - r ^ 2))⁻¹ * ∫ z : ℝ, |z| ∂gaussianReal 0 1 := by
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos hr
  rw [deriv_ou1D_eq_gaussianReal hr hf hf01 x, abs_mul, abs_div, abs_of_pos (sqrt_pos.2 hv)]
  have hint : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
  have hI : |∫ z, f (r * x + √(1 - r ^ 2) * z) * z ∂gaussianReal 0 1| ≤
      ∫ z : ℝ, |z| ∂gaussianReal 0 1 := by
    calc |∫ z, f (r * x + √(1 - r ^ 2) * z) * z ∂gaussianReal 0 1|
        ≤ ∫ z, |f (r * x + √(1 - r ^ 2) * z) * z| ∂gaussianReal 0 1 :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, |z| ∂gaussianReal 0 1 := by
          refine integral_mono ?_ hint fun z => ?_
          · exact hint.mono' (continuous_abs.measurable.comp
              ((hf.comp (by fun_prop : Measurable fun z => r * x + √(1 - r ^ 2) * z)).mul
                measurable_id)).aestronglyMeasurable
              (ae_of_all _ fun z => by
                rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hf01 _).1]
                exact mul_le_of_le_one_left (abs_nonneg z) (hf01 _).2)
          · rw [abs_mul, abs_of_nonneg (hf01 _).1]
            exact mul_le_of_le_one_left (abs_nonneg z) (hf01 _).2
  calc |r| / √(1 - r ^ 2) * |∫ z, f (r * x + √(1 - r ^ 2) * z) * z ∂gaussianReal 0 1|
      ≤ 1 / √(1 - r ^ 2) * ∫ z : ℝ, |z| ∂gaussianReal 0 1 :=
        mul_le_mul (div_le_div_of_nonneg_right hr.le (sqrt_nonneg _)) hI (abs_nonneg _)
          (by positivity)
    _ = _ := by rw [one_div]

private theorem abs_deriv_deriv_ou1D_le {r : ℝ} (hr : |r| < 1) {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    |deriv (deriv (ou1D r f)) x| ≤ (1 - r ^ 2)⁻¹ * ∫ z : ℝ, |z ^ 2 - 1| ∂gaussianReal 0 1 := by
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos hr
  rw [deriv_deriv_ou1D_eq_gaussianReal hr hf hf01 x, abs_mul, abs_div,
    abs_of_nonneg (sq_nonneg r), abs_of_pos hv]
  have hint : Integrable (fun z : ℝ => |z ^ 2 - 1|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq.sub (integrable_const 1)).norm
  have hI : |∫ z, f (r * x + √(1 - r ^ 2) * z) * (z ^ 2 - 1) ∂gaussianReal 0 1| ≤
      ∫ z : ℝ, |z ^ 2 - 1| ∂gaussianReal 0 1 := by
    calc |∫ z, f (r * x + √(1 - r ^ 2) * z) * (z ^ 2 - 1) ∂gaussianReal 0 1|
        ≤ ∫ z, |f (r * x + √(1 - r ^ 2) * z) * (z ^ 2 - 1)| ∂gaussianReal 0 1 :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, |z ^ 2 - 1| ∂gaussianReal 0 1 := by
          refine integral_mono ?_ hint fun z => ?_
          · exact hint.mono' (continuous_abs.measurable.comp
              ((hf.comp (by fun_prop : Measurable fun z => r * x + √(1 - r ^ 2) * z)).mul
                (by fun_prop : Measurable fun z : ℝ => z ^ 2 - 1))).aestronglyMeasurable
              (ae_of_all _ fun z => by
                rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hf01 _).1]
                exact mul_le_of_le_one_left (abs_nonneg _) (hf01 _).2)
          · rw [abs_mul, abs_of_nonneg (hf01 _).1]
            exact mul_le_of_le_one_left (abs_nonneg _) (hf01 _).2
  have hr2 : r ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one r).2 hr.le
  calc r ^ 2 / (1 - r ^ 2) *
        |∫ z, f (r * x + √(1 - r ^ 2) * z) * (z ^ 2 - 1) ∂gaussianReal 0 1|
      ≤ 1 / (1 - r ^ 2) * ∫ z : ℝ, |z ^ 2 - 1| ∂gaussianReal 0 1 :=
        mul_le_mul (div_le_div_of_nonneg_right hr2 hv.le) hI (abs_nonneg _) (by positivity)
    _ = _ := by rw [one_div]

private theorem abs_deriv_ou1D_r_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    |deriv (fun r => ou1D r f x) r| ≤
      r⁻¹ * ((√(1 - r ^ 2))⁻¹ * (∫ z : ℝ, |z| ∂gaussianReal 0 1) * |x| +
        (1 - r ^ 2)⁻¹ * ∫ z : ℝ, |z ^ 2 - 1| ∂gaussianReal 0 1) := by
  have hr : |r| < 1 := abs_lt.2 ⟨by linarith, hr1⟩
  have heq := ou1D_heat_eq hr0 hr1 hf hf01 x
  have hd : deriv (fun r => ou1D r f x) r =
      r⁻¹ * (x * deriv (ou1D r f) x - deriv (deriv (ou1D r f)) x) := by
    rw [← heq, inv_mul_cancel_left₀ hr0.ne']
  rw [hd, abs_mul, abs_of_pos (inv_pos.2 hr0)]
  gcongr
  calc |x * deriv (ou1D r f) x - deriv (deriv (ou1D r f)) x|
      ≤ |x * deriv (ou1D r f) x| + |deriv (deriv (ou1D r f)) x| := abs_sub _ _
    _ = |deriv (ou1D r f) x| * |x| + |deriv (deriv (ou1D r f)) x| := by rw [abs_mul, mul_comm]
    _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (abs_deriv_ou1D_le hr hf hf01 x) (abs_nonneg x))
        (abs_deriv_deriv_ou1D_le hr hf hf01 x)

/-! ### Heat-flow derivative of `Ψ(r)` and Mossel–Neeman monotonicity -/

private theorem ibp_heat_term {ρ r η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hη0 : 0 < η) (hη1 : η < 1 / 2) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfη : ∀ y, f y ∈ Icc η (1 - η)) (hgη : ∀ y, g y ∈ Icc η (1 - η)) :
    ∫ p, (p.1 * deriv (ou1D r f) p.1 - deriv (deriv (ou1D r f)) p.1) *
        deriv (fun α => gaussianQuadrant ρ α (ou1D r g p.2)) (ou1D r f p.1)
        ∂correlatedGaussian ρ =
      ∫ p, deriv (ou1D r f) p.1 *
        (deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (ou1D r g p.2)) α) (ou1D r f p.1) *
          deriv (ou1D r f) p.1 +
        ρ * deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (ou1D r f p.1))
          (ou1D r g p.2) * deriv (ou1D r g) p.2) ∂correlatedGaussian ρ := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hr : |r| < 1 := abs_lt.2 ⟨by linarith, hr1⟩
  have hf01 : ∀ y, f y ∈ Icc 0 1 := fun y => ⟨hη0.le.trans (hfη y).1, (hfη y).2.trans (by linarith)⟩
  have hg01 : ∀ y, g y ∈ Icc 0 1 := fun y => ⟨hη0.le.trans (hgη y).1, (hgη y).2.trans (by linarith)⟩
  set u := ou1D r f
  set v := ou1D r g
  have huIoo (x : ℝ) : u x ∈ Ioo 0 1 := by
    have h := ou1D_mem_Icc hr hf hfη x
    exact ⟨hη0.trans_le h.1, h.2.trans_lt (by linarith)⟩
  have hvIoo (y : ℝ) : v y ∈ Ioo 0 1 := by
    have h := ou1D_mem_Icc hr hg hgη y
    exact ⟨hη0.trans_le h.1, h.2.trans_lt (by linarith)⟩
  have huIcc (x : ℝ) : u x ∈ Icc η (1 - η) := ou1D_mem_Icc hr hf hfη x
  have hvIcc (y : ℝ) : v y ∈ Icc η (1 - η) := ou1D_mem_Icc hr hg hgη y
  have hu_diff : Differentiable ℝ u := fun x => (hasDerivAt_ou1D_x hr hf hf01 x).differentiableAt
  have hu'_diff : Differentiable ℝ (deriv u) :=
    fun x => (hasDerivAt_deriv_ou1D_x hr hf hf01 x).differentiableAt
  have hv_diff : Differentiable ℝ v := fun y => (hasDerivAt_ou1D_x hr hg hg01 y).differentiableAt
  -- Uniform bounds on `u'`, `u''`, `v'` and on the second partials of `Λ_ρ` on `[η, 1-η]²`.
  set M1 := (√(1 - r ^ 2))⁻¹ * ∫ z : ℝ, |z| ∂gaussianReal 0 1
  set M2 := (1 - r ^ 2)⁻¹ * ∫ z : ℝ, |z ^ 2 - 1| ∂gaussianReal 0 1
  have hu'b (x : ℝ) : |deriv u x| ≤ M1 := abs_deriv_ou1D_le hr hf hf01 x
  have hv'b (y : ℝ) : |deriv v y| ≤ M1 := abs_deriv_ou1D_le hr hg hg01 y
  have hu''b (x : ℝ) : |deriv (deriv u) x| ≤ M2 := abs_deriv_deriv_ou1D_le hr hf hf01 x
  have hM1 : 0 ≤ M1 := (abs_nonneg _).trans (hu'b 0)
  have hM2 : 0 ≤ M2 := (abs_nonneg _).trans (hu''b 0)
  -- Continuous formula for `∂₁Λ_ρ`, `∂₁₁Λ_ρ`, `∂₂₁Λ_ρ` on `[η, 1-η]²`.
  set s := √(1 - ρ ^ 2)
  set D1 : ℝ × ℝ → ℝ := fun q => Φ ((gaussianQuantile q.2 - ρ * gaussianQuantile q.1) / s)
  set D11 : ℝ × ℝ → ℝ := fun q =>
    -(ρ / s) * (φ (gaussianQuantile q.1))⁻¹ *
      φ ((gaussianQuantile q.2 - ρ * gaussianQuantile q.1) / s)
  set D12 : ℝ × ℝ → ℝ := fun q =>
    s⁻¹ * (φ (gaussianQuantile q.2))⁻¹ *
      φ ((gaussianQuantile q.2 - ρ * gaussianQuantile q.1) / s)
  have hD1_eq (x y : ℝ) : deriv (fun α => gaussianQuadrant ρ α (v y)) (u x) = D1 (u x, v y) :=
    deriv_gaussianQuadrant_left hρ (huIoo x) (hvIoo y)
  have hD11_eq (x y : ℝ) :
      deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (v y)) α) (u x) = D11 (u x, v y) :=
    (hasDerivAt_gaussianQuadrant_left_left hρ (huIoo x) (hvIoo y)).deriv
  have hD12_eq (x y : ℝ) :
      deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (u x)) (v y) = D12 (u x, v y) :=
    (hasDerivAt_gaussianQuadrant_left_right hρ (huIoo x) (hvIoo y)).deriv
  have hD1_bound (x y : ℝ) : |D1 (u x, v y)| ≤ 1 := by
    rw [abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  have hK : IsCompact (Icc η (1 - η) ×ˢ Icc η (1 - η)) := isCompact_Icc.prod isCompact_Icc
  have hK_sub : Icc η (1 - η) ×ˢ Icc η (1 - η) ⊆ Ioo 0 1 ×ˢ Ioo 0 1 := fun q hq =>
    ⟨⟨hη0.trans_le hq.1.1, hq.1.2.trans_lt (by linarith)⟩,
     ⟨hη0.trans_le hq.2.1, hq.2.2.trans_lt (by linarith)⟩⟩
  have hQ1 : ContinuousOn (fun q : ℝ × ℝ => gaussianQuantile q.1) (Icc η (1 - η) ×ˢ Icc η (1 -
    η)) :=
    continuousOn_gaussianQuantile.comp continuousOn_fst fun q hq => (hK_sub hq).1
  have hQ2 : ContinuousOn (fun q : ℝ × ℝ => gaussianQuantile q.2) (Icc η (1 - η) ×ˢ Icc η (1 -
    η)) :=
    continuousOn_gaussianQuantile.comp continuousOn_snd fun q hq => (hK_sub hq).2
  have hD11_cont : ContinuousOn D11 (Icc η (1 - η) ×ˢ Icc η (1 - η)) := by
    refine ((continuousOn_const.mul
      (((continuous_gaussianPDFReal 0 1).comp_continuousOn hQ1).inv₀ fun q _ =>
        (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne')).mul
      ((continuous_gaussianPDFReal 0 1).comp_continuousOn
        ((hQ2.sub (continuousOn_const.mul hQ1)).div_const s)))
  have hD12_cont : ContinuousOn D12 (Icc η (1 - η) ×ˢ Icc η (1 - η)) := by
    refine ((continuousOn_const.mul
      (((continuous_gaussianPDFReal 0 1).comp_continuousOn hQ2).inv₀ fun q _ =>
        (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne')).mul
      ((continuous_gaussianPDFReal 0 1).comp_continuousOn
        ((hQ2.sub (continuousOn_const.mul hQ1)).div_const s)))
  obtain ⟨B11, hB11⟩ := hK.exists_bound_of_continuousOn hD11_cont
  obtain ⟨B12, hB12⟩ := hK.exists_bound_of_continuousOn hD12_cont
  have hD11_b (x y : ℝ) : |D11 (u x, v y)| ≤ max B11 0 :=
    (hB11 (u x, v y) ⟨huIcc x, hvIcc y⟩).trans (le_max_left _ _)
  have hD12_b (x y : ℝ) : |D12 (u x, v y)| ≤ max B12 0 :=
    (hB12 (u x, v y) ⟨huIcc x, hvIcc y⟩).trans (le_max_left _ _)
  -- Rewrite both sides as iterated integrals over `z` and `x` with `y = ρ x + s z`.
  have hD1_cont : ContinuousOn D1 (Icc η (1 - η) ×ˢ Icc η (1 - η)) :=
    (continuous_cdf_gaussianReal 0 one_ne_zero).comp_continuousOn
      ((hQ2.sub (continuousOn_const.mul hQ1)).div_const s)
  have huv_cont : Continuous fun p : ℝ × ℝ => (u p.1, v p.2) :=
    (hu_diff.continuous.comp continuous_fst).prodMk (hv_diff.continuous.comp continuous_snd)
  have hD1_uv_cont : Continuous fun p : ℝ × ℝ => D1 (u p.1, v p.2) :=
    hD1_cont.comp_continuous huv_cont fun p => ⟨huIcc p.1, hvIcc p.2⟩
  have hD11_uv_cont : Continuous fun p : ℝ × ℝ => D11 (u p.1, v p.2) :=
    hD11_cont.comp_continuous huv_cont fun p => ⟨huIcc p.1, hvIcc p.2⟩
  have hD12_uv_cont : Continuous fun p : ℝ × ℝ => D12 (u p.1, v p.2) :=
    hD12_cont.comp_continuous huv_cont fun p => ⟨huIcc p.1, hvIcc p.2⟩
  set L : ℝ × ℝ → ℝ := fun p =>
    (p.1 * deriv u p.1 - deriv (deriv u) p.1) * D1 (u p.1, v p.2)
  set R : ℝ × ℝ → ℝ := fun p =>
    deriv u p.1 * (D11 (u p.1, v p.2) * deriv u p.1 + ρ * D12 (u p.1, v p.2) * deriv v p.2)
  have hL_meas : Measurable L := by
    have hu'_m : Measurable (deriv u) := hu'_diff.continuous.measurable
    have hu''_m : Measurable (deriv (deriv u)) := measurable_deriv (deriv u)
    exact ((measurable_fst.mul (hu'_m.comp measurable_fst)).sub
      (hu''_m.comp measurable_fst)).mul hD1_uv_cont.measurable
  have hR_meas : Measurable R := by
    have hu'_m : Measurable (deriv u) := hu'_diff.continuous.measurable
    have hv'_m : Measurable (deriv v) := measurable_deriv v
    exact (hu'_m.comp measurable_fst).mul
      ((hD11_uv_cont.measurable.mul (hu'_m.comp measurable_fst)).add
        ((measurable_const.mul hD12_uv_cont.measurable).mul (hv'_m.comp measurable_snd)))
  have hmap_fst_int : Integrable (fun p : ℝ × ℝ => |p.1|) (correlatedGaussian ρ) := by
    have hmp : MeasurePreserving Prod.fst (correlatedGaussian ρ) (gaussianReal 0 1) :=
      ⟨measurable_fst, correlatedGaussian_map_fst ρ⟩
    exact hmp.integrable_comp_of_integrable (g := fun z : ℝ => |z|)
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
  have hL_int : Integrable L (correlatedGaussian ρ) := by
    refine ((hmap_fst_int.const_mul M1).add (integrable_const M2)).mono'
      hL_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |p.1 * deriv u p.1 - deriv (deriv u) p.1| * |D1 (u p.1, v p.2)|
        ≤ |p.1 * deriv u p.1 - deriv (deriv u) p.1| * 1 :=
          mul_le_mul_of_nonneg_left (hD1_bound p.1 p.2) (abs_nonneg _)
      _ = |p.1 * deriv u p.1 - deriv (deriv u) p.1| := mul_one _
      _ ≤ |p.1 * deriv u p.1| + |deriv (deriv u) p.1| := abs_sub _ _
      _ = |p.1| * |deriv u p.1| + |deriv (deriv u) p.1| := by rw [abs_mul]
      _ ≤ |p.1| * M1 + M2 := add_le_add (mul_le_mul_of_nonneg_left (hu'b p.1) (abs_nonneg _))
          (hu''b p.1)
      _ = M1 * |p.1| + M2 := by ring
  set CR := M1 * (max B11 0 * M1 + ρ * max B12 0 * M1)
  have hR_bound (p : ℝ × ℝ) : |R p| ≤ CR := by
    rw [abs_mul]
    have h1 : |D11 (u p.1, v p.2) * deriv u p.1 + ρ * D12 (u p.1, v p.2) * deriv v p.2| ≤
        max B11 0 * M1 + ρ * max B12 0 * M1 := by
      calc _ ≤ |D11 (u p.1, v p.2) * deriv u p.1| + |ρ * D12 (u p.1, v p.2) * deriv v p.2| :=
            abs_add_le _ _
        _ = |D11 (u p.1, v p.2)| * |deriv u p.1| +
              ρ * |D12 (u p.1, v p.2)| * |deriv v p.2| := by
            rw [abs_mul (D11 _), abs_mul (ρ * _), abs_mul ρ, abs_of_pos hρ0]
        _ ≤ max B11 0 * M1 + ρ * max B12 0 * M1 :=
            add_le_add (mul_le_mul (hD11_b p.1 p.2) (hu'b p.1) (abs_nonneg _) (le_max_right _ _))
              (mul_le_mul (mul_le_mul_of_nonneg_left (hD12_b p.1 p.2) hρ0.le) (hv'b p.2)
                (abs_nonneg _) (by positivity))
    exact mul_le_mul (hu'b p.1) h1 (abs_nonneg _) hM1
  have hR_int : Integrable R (correlatedGaussian ρ) :=
    Integrable.of_bound hR_meas.aestronglyMeasurable CR (ae_of_all _ fun p => by
      simpa [Real.norm_eq_abs] using hR_bound p)
  have hPhi : Measurable fun q : ℝ × ℝ => (q.1, ρ * q.1 + s * q.2) := by fun_prop
  have hLHS : ∫ p, (p.1 * deriv u p.1 - deriv (deriv u) p.1) *
        deriv (fun α => gaussianQuadrant ρ α (v p.2)) (u p.1) ∂correlatedGaussian ρ =
      ∫ z, ∫ x, L (x, ρ * x + s * z) ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
    have hcongr : ∫ p, (p.1 * deriv u p.1 - deriv (deriv u) p.1) *
          deriv (fun α => gaussianQuadrant ρ α (v p.2)) (u p.1) ∂correlatedGaussian ρ =
        ∫ p, L p ∂correlatedGaussian ρ :=
      integral_congr_ae (ae_of_all _ fun p => by simp only [L, hD1_eq])
    rw [hcongr, correlatedGaussian_def, integral_map hPhi.aemeasurable hL_meas.aestronglyMeasurable]
    exact integral_prod_symm (fun q : ℝ × ℝ => L (q.1, ρ * q.1 + s * q.2))
      (by
        rw [correlatedGaussian_def] at hL_int
        exact hL_int.comp_measurable hPhi)
  have hRHS : ∫ p, deriv u p.1 *
        (deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (v p.2)) α) (u p.1) * deriv u p.1 +
          ρ * deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (u p.1)) (v p.2) *
            deriv v p.2) ∂correlatedGaussian ρ =
      ∫ z, ∫ x, R (x, ρ * x + s * z) ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
    have hcongr : ∫ p, deriv u p.1 *
          (deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (v p.2)) α) (u p.1) * deriv u p.1 +
            ρ * deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (u p.1)) (v p.2) *
              deriv v p.2) ∂correlatedGaussian ρ =
        ∫ p, R p ∂correlatedGaussian ρ :=
      integral_congr_ae (ae_of_all _ fun p => by simp only [R, hD11_eq, hD12_eq])
    rw [hcongr, correlatedGaussian_def, integral_map hPhi.aemeasurable hR_meas.aestronglyMeasurable]
    exact integral_prod_symm (fun q : ℝ × ℝ => R (q.1, ρ * q.1 + s * q.2))
      (by
        rw [correlatedGaussian_def] at hR_int
        exact hR_int.comp_measurable hPhi)
  rw [hLHS, hRHS]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  -- Apply 1D Gaussian integration by parts in `x` for fixed `z`.
  let hz : ℝ → ℝ := fun x => D1 (u x, v (ρ * x + s * z))
  have hz_hasDeriv (x : ℝ) : HasDerivAt hz
      (D11 (u x, v (ρ * x + s * z)) * deriv u x +
        ρ * D12 (u x, v (ρ * x + s * z)) * deriv v (ρ * x + s * z)) x := by
    set y := ρ * x + s * z
    have hpair : HasDerivAt (fun x' => (u x', v (ρ * x' + s * z)))
        (deriv u x, deriv v y * ρ) x := by
      have hy : HasDerivAt (fun x' => ρ * x' + s * z) ρ x := by
        simpa using ((hasDerivAt_id x).const_mul ρ).add_const (s * z)
      exact (hu_diff x).hasDerivAt.prodMk ((hv_diff y).hasDerivAt.comp x hy)
    have hcomp := (hasFDerivAt_deriv_gaussianQuadrant_left hρ (huIoo x) (hvIoo y)).comp_hasDerivAt
      x hpair
    have hfun : (fun x' => deriv (fun α => gaussianQuadrant ρ α (v (ρ * x' + s * z))) (u x')) =
        hz := funext fun x' => hD1_eq x' (ρ * x' + s * z)
    change HasDerivAt
      (fun x' => deriv (fun α => gaussianQuadrant ρ α (v (ρ * x' + s * z))) (u x')) _ x at hcomp
    rw [hfun] at hcomp
    refine hcomp.congr_deriv ?_
    simp [D11, D12, s]
    ring
  have hz_diff : Differentiable ℝ hz := fun x => (hz_hasDeriv x).differentiableAt
  have h1 : Integrable (fun x => deriv u x * hz x) (gaussianReal 0 1) := by
    refine Integrable.of_bound
      (hu'_diff.continuous.measurable.mul hz_diff.continuous.measurable).aestronglyMeasurable M1
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hu'b x) (hD1_bound x _) (abs_nonneg _) hM1).trans_eq (mul_one M1)
  have h2 : Integrable (fun x => x * deriv u x * hz x) (gaussianReal 0 1) := by
    refine (((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm.const_mul M1).mono'
      ((measurable_id.mul hu'_diff.continuous.measurable).mul
        hz_diff.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |x| * |deriv u x| * |hz x| ≤ |x| * M1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hu'b x) (abs_nonneg x)) (hD1_bound x _)
            (abs_nonneg _) (by positivity)
      _ = M1 * |x| := by ring
  have h3 : Integrable (fun x => deriv (deriv u) x * hz x) (gaussianReal 0 1) := by
    refine Integrable.of_bound
      ((measurable_deriv (deriv u)).mul hz_diff.continuous.measurable).aestronglyMeasurable M2
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hu''b x) (hD1_bound x _) (abs_nonneg _) hM2).trans_eq (mul_one M2)
  have h4 : Integrable (fun x => deriv u x * deriv hz x) (gaussianReal 0 1) := by
    have hcongr : (fun x => deriv u x * deriv hz x) = fun x => R (x, ρ * x + s * z) := by
      funext x
      rw [(hz_hasDeriv x).deriv]
    rw [hcongr]
    exact Integrable.of_bound
      (hR_meas.comp (measurable_id.prodMk (by fun_prop))).aestronglyMeasurable CR
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hR_bound (x, ρ * x + s * z))
  have hibp := integral_mul_deriv_sub_deriv_deriv_mul_gaussianReal hu'_diff hz_diff h1 h2 h3 h4
  refine hibp.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  dsimp only
  rw [(hz_hasDeriv x).deriv]

/-- The Mossel–Neeman heat-flow functional `r ↦ ∫ Λ_ρ(P_r f(x), P_r g(y)) dγ_ρ(x, y)`. -/
noncomputable def borellPsi (ρ : ℝ) (f g : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ p, gaussianQuadrant ρ (ou1D r f p.1) (ou1D r g p.2) ∂correlatedGaussian ρ

theorem borellPsi_eq (ρ : ℝ) (f g : ℝ → ℝ) (r : ℝ) :
    borellPsi ρ f g r =
      ∫ p, gaussianQuadrant ρ (ou1D r f p.1) (ou1D r g p.2) ∂correlatedGaussian ρ := by
  rw [borellPsi]

private theorem hasDerivAt_borellPsi {ρ r η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr0 : 0 < r)
    (hr1 : r < 1) (hη0 : 0 < η) (hη1 : η < 1 / 2) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hfη : ∀ y, f y ∈ Icc η (1 - η)) (hgη : ∀ y, g y ∈ Icc η (1 - η)) :
    HasDerivAt (borellPsi ρ f g)
      (∫ p, (deriv (fun α => gaussianQuadrant ρ α (ou1D r g p.2)) (ou1D r f p.1) *
          deriv (fun r' => ou1D r' f p.1) r +
        deriv (fun β => gaussianQuadrant ρ (ou1D r f p.1) β) (ou1D r g p.2) *
          deriv (fun r' => ou1D r' g p.2) r) ∂correlatedGaussian ρ) r := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hf01 : ∀ y, f y ∈ Icc 0 1 := fun y => ⟨hη0.le.trans (hfη y).1, (hfη y).2.trans (by linarith)⟩
  have hg01 : ∀ y, g y ∈ Icc 0 1 := fun y => ⟨hη0.le.trans (hgη y).1, (hgη y).2.trans (by linarith)⟩
  set a := r / 2
  set b := (1 + r) / 2
  have ha0 : 0 < a := by positivity
  have hb1 : b < 1 := by simp only [b]; linarith
  have hab : r ∈ Ioo a b := ⟨by simp only [a]; linarith, by simp only [b]; linarith⟩
  have hvb : 0 < 1 - b ^ 2 :=
    sub_pos.2 ((sq_lt_one_iff_abs_lt_one b).2 (abs_lt.2 ⟨by simp only [b]; linarith, hb1⟩))
  set I1 := ∫ z : ℝ, |z| ∂gaussianReal 0 1
  set I2 := ∫ z : ℝ, |z ^ 2 - 1| ∂gaussianReal 0 1
  have hI1 : 0 ≤ I1 := integral_nonneg fun _ => abs_nonneg _
  have hI2 : 0 ≤ I2 := integral_nonneg fun _ => abs_nonneg _
  set C1 := a⁻¹ * ((√(1 - b ^ 2))⁻¹ * I1)
  set C2 := a⁻¹ * ((1 - b ^ 2)⁻¹ * I2)
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  have hF_meas (r' : ℝ) (hr' : r' ∈ Ioo a b) :
      AEStronglyMeasurable
        (fun p : ℝ × ℝ => gaussianQuadrant ρ (ou1D r' f p.1) (ou1D r' g p.2))
        (correlatedGaussian ρ) := by
    have hr'abs : |r'| < 1 := abs_lt.2 ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
    have hu_c : Continuous (ou1D r' f) := continuous_ou1D hr'abs hf hf01
    have hv_c : Continuous (ou1D r' g) := continuous_ou1D hr'abs hg hg01
    exact ((continuous_gaussianQuadrant hρ.le).comp
      ((hu_c.comp continuous_fst).prodMk (hv_c.comp continuous_snd))).aestronglyMeasurable
  have hF_int : Integrable
      (fun p : ℝ × ℝ => gaussianQuadrant ρ (ou1D r f p.1) (ou1D r g p.2))
      (correlatedGaussian ρ) :=
    Integrable.of_bound (hF_meas r hab) 1 (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
      exact gaussianQuadrant_le_one _ _ _)
  let F' : ℝ → ℝ × ℝ → ℝ := fun r' p =>
    deriv (fun α => gaussianQuadrant ρ α (ou1D r' g p.2)) (ou1D r' f p.1) *
      deriv (fun s => ou1D s f p.1) r' +
    deriv (fun β => gaussianQuadrant ρ (ou1D r' f p.1) β) (ou1D r' g p.2) *
      deriv (fun s => ou1D s g p.2) r'
  have hF'_meas : AEStronglyMeasurable (F' r) (correlatedGaussian ρ) := by
    have hr : |r| < 1 := abs_lt.2 ⟨by linarith, hr1⟩
    have hu_c : Continuous (ou1D r f) := continuous_ou1D hr hf hf01
    have hv_c : Continuous (ou1D r g) := continuous_ou1D hr hg hg01
    have hu_m : Measurable (fun x => deriv (fun s => ou1D s f x) r) := by
      have heq : (fun x => deriv (fun s => ou1D s f x) r) =
          fun x => r⁻¹ * (x * deriv (ou1D r f) x - deriv (deriv (ou1D r f)) x) := by
        funext x
        rw [← ou1D_heat_eq hr0 hr1 hf hf01 x, inv_mul_cancel_left₀ hr0.ne']
      rw [heq]
      exact measurable_const.mul ((measurable_id.mul (measurable_deriv _)).sub
        (measurable_deriv _))
    have hv_m : Measurable (fun x => deriv (fun s => ou1D s g x) r) := by
      have heq : (fun x => deriv (fun s => ou1D s g x) r) =
          fun x => r⁻¹ * (x * deriv (ou1D r g) x - deriv (deriv (ou1D r g)) x) := by
        funext x
        rw [← ou1D_heat_eq hr0 hr1 hg hg01 x, inv_mul_cancel_left₀ hr0.ne']
      rw [heq]
      exact measurable_const.mul ((measurable_id.mul (measurable_deriv _)).sub
        (measurable_deriv _))
    have hK_sub : Icc η (1 - η) ×ˢ Icc η (1 - η) ⊆ Ioo 0 1 ×ˢ Ioo 0 1 := fun q hq =>
      ⟨⟨hη0.trans_le hq.1.1, hq.1.2.trans_lt (by linarith)⟩,
       ⟨hη0.trans_le hq.2.1, hq.2.2.trans_lt (by linarith)⟩⟩
    have hQ1 : ContinuousOn (fun q : ℝ × ℝ => gaussianQuantile q.1)
        (Icc η (1 - η) ×ˢ Icc η (1 - η)) :=
      continuousOn_gaussianQuantile.comp continuousOn_fst fun q hq => (hK_sub hq).1
    have hQ2 : ContinuousOn (fun q : ℝ × ℝ => gaussianQuantile q.2)
        (Icc η (1 - η) ×ˢ Icc η (1 - η)) :=
      continuousOn_gaussianQuantile.comp continuousOn_snd fun q hq => (hK_sub hq).2
    have hD1_c : Continuous fun p : ℝ × ℝ =>
        deriv (fun α => gaussianQuadrant ρ α (ou1D r g p.2)) (ou1D r f p.1) := by
      have heq : (fun p : ℝ × ℝ =>
            deriv (fun α => gaussianQuadrant ρ α (ou1D r g p.2)) (ou1D r f p.1)) =
          fun p => Φ ((gaussianQuantile (ou1D r g p.2) - ρ * gaussianQuantile (ou1D r f p.1)) /
            √(1 - ρ ^ 2)) := by
        funext p
        have h1 := ou1D_mem_Icc hr hf hfη p.1
        have h2 := ou1D_mem_Icc hr hg hgη p.2
        exact deriv_gaussianQuadrant_left hρ
          ⟨hη0.trans_le h1.1, h1.2.trans_lt (by linarith)⟩
          ⟨hη0.trans_le h2.1, h2.2.trans_lt (by linarith)⟩
      rw [heq]
      exact ((continuous_cdf_gaussianReal 0 one_ne_zero).comp_continuousOn
        ((hQ2.sub (continuousOn_const.mul hQ1)).div_const _)).comp_continuous
        ((hu_c.comp continuous_fst).prodMk (hv_c.comp continuous_snd))
        fun p => ⟨ou1D_mem_Icc hr hf hfη p.1, ou1D_mem_Icc hr hg hgη p.2⟩
    have hD2_c : Continuous fun p : ℝ × ℝ =>
        deriv (fun β => gaussianQuadrant ρ (ou1D r f p.1) β) (ou1D r g p.2) := by
      have heq : (fun p : ℝ × ℝ =>
            deriv (fun β => gaussianQuadrant ρ (ou1D r f p.1) β) (ou1D r g p.2)) =
          fun p => Φ ((gaussianQuantile (ou1D r f p.1) - ρ * gaussianQuantile (ou1D r g p.2)) /
            √(1 - ρ ^ 2)) := by
        funext p
        have h1 := ou1D_mem_Icc hr hf hfη p.1
        have h2 := ou1D_mem_Icc hr hg hgη p.2
        exact deriv_gaussianQuadrant_right hρ
          ⟨hη0.trans_le h1.1, h1.2.trans_lt (by linarith)⟩
          ⟨hη0.trans_le h2.1, h2.2.trans_lt (by linarith)⟩
      rw [heq]
      exact ((continuous_cdf_gaussianReal 0 one_ne_zero).comp_continuousOn
        ((hQ1.sub (continuousOn_const.mul hQ2)).div_const _)).comp_continuous
        ((hu_c.comp continuous_fst).prodMk (hv_c.comp continuous_snd))
        fun p => ⟨ou1D_mem_Icc hr hf hfη p.1, ou1D_mem_Icc hr hg hgη p.2⟩
    exact ((hD1_c.measurable.mul (hu_m.comp measurable_fst)).add
      (hD2_c.measurable.mul (hv_m.comp measurable_snd))).aestronglyMeasurable
  have hbound_int : Integrable (fun p : ℝ × ℝ => C1 * (|p.1| + |p.2|) + 2 * C2)
      (correlatedGaussian ρ) := by
    have h1 : Integrable (fun p : ℝ × ℝ => |p.1|) (correlatedGaussian ρ) :=
      (MeasurePreserving.mk measurable_fst
        (correlatedGaussian_map_fst ρ)).integrable_comp_of_integrable (g := fun z : ℝ => |z|)
        ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
    have h2 : Integrable (fun p : ℝ × ℝ => |p.2|) (correlatedGaussian ρ) :=
      (MeasurePreserving.mk measurable_snd
        (correlatedGaussian_map_snd hρ.le)).integrable_comp_of_integrable (g := fun z : ℝ => |z|)
        ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
    exact ((h1.add h2).const_mul C1).add (integrable_const (2 * C2))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo a b)
    (Ioo_mem_nhds hab.1 hab.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds hab.1 hab.2) hF_meas)
    hF_int hF'_meas
    (bound := fun p => C1 * (|p.1| + |p.2|) + 2 * C2)
    (ae_of_all _ fun p r' hr' => ?_) hbound_int
    (ae_of_all _ fun p r' hr' => ?_)).2
  · have hr'0 : 0 < r' := ha0.trans hr'.1
    have hr'1 : r' < 1 := hr'.2.trans hb1
    have hr'abs : |r'| < 1 := abs_lt.2 ⟨by linarith, hr'1⟩
    have hv_le : 1 - b ^ 2 ≤ 1 - r' ^ 2 := by nlinarith [hr'.2]
    have hr'v : 0 < 1 - r' ^ 2 := hvb.trans_le hv_le
    have hinv_r : r'⁻¹ ≤ a⁻¹ := inv_anti₀ ha0 hr'.1.le
    have hinv_v : (1 - r' ^ 2)⁻¹ ≤ (1 - b ^ 2)⁻¹ := inv_anti₀ hvb hv_le
    have hinv_sv : (√(1 - r' ^ 2))⁻¹ ≤ (√(1 - b ^ 2))⁻¹ :=
      inv_anti₀ (sqrt_pos.2 hvb) (sqrt_le_sqrt hv_le)
    have h1 := ou1D_mem_Icc hr'abs hf hfη p.1
    have h2 := ou1D_mem_Icc hr'abs hg hgη p.2
    have h1o : ou1D r' f p.1 ∈ Ioo 0 1 := ⟨hη0.trans_le h1.1, h1.2.trans_lt (by linarith)⟩
    have h2o : ou1D r' g p.2 ∈ Ioo 0 1 := ⟨hη0.trans_le h2.1, h2.2.trans_lt (by linarith)⟩
    have hd1 : |deriv (fun α => gaussianQuadrant ρ α (ou1D r' g p.2)) (ou1D r' f p.1)| ≤ 1 := by
      rw [deriv_gaussianQuadrant_left hρ h1o h2o, abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
    have hd2 : |deriv (fun β => gaussianQuadrant ρ (ou1D r' f p.1) β) (ou1D r' g p.2)| ≤ 1 := by
      rw [deriv_gaussianQuadrant_right hρ h1o h2o, abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
    have hdu : |deriv (fun s => ou1D s f p.1) r'| ≤ C1 * |p.1| + C2 := by
      refine (abs_deriv_ou1D_r_le hr'0 hr'1 hf hf01 p.1).trans ?_
      have hterm1 : (√(1 - r' ^ 2))⁻¹ * I1 * |p.1| ≤ (√(1 - b ^ 2))⁻¹ * I1 * |p.1| := by gcongr
      have hterm2 : (1 - r' ^ 2)⁻¹ * I2 ≤ (1 - b ^ 2)⁻¹ * I2 := by gcongr
      calc r'⁻¹ * ((√(1 - r' ^ 2))⁻¹ * I1 * |p.1| + (1 - r' ^ 2)⁻¹ * I2)
          ≤ a⁻¹ * ((√(1 - b ^ 2))⁻¹ * I1 * |p.1| + (1 - b ^ 2)⁻¹ * I2) :=
            mul_le_mul hinv_r (add_le_add hterm1 hterm2) (by positivity) (by positivity)
        _ = C1 * |p.1| + C2 := by simp only [C1, C2]; ring
    have hdv : |deriv (fun s => ou1D s g p.2) r'| ≤ C1 * |p.2| + C2 := by
      refine (abs_deriv_ou1D_r_le hr'0 hr'1 hg hg01 p.2).trans ?_
      have hterm1 : (√(1 - r' ^ 2))⁻¹ * I1 * |p.2| ≤ (√(1 - b ^ 2))⁻¹ * I1 * |p.2| := by gcongr
      have hterm2 : (1 - r' ^ 2)⁻¹ * I2 ≤ (1 - b ^ 2)⁻¹ * I2 := by gcongr
      calc r'⁻¹ * ((√(1 - r' ^ 2))⁻¹ * I1 * |p.2| + (1 - r' ^ 2)⁻¹ * I2)
          ≤ a⁻¹ * ((√(1 - b ^ 2))⁻¹ * I1 * |p.2| + (1 - b ^ 2)⁻¹ * I2) :=
            mul_le_mul hinv_r (add_le_add hterm1 hterm2) (by positivity) (by positivity)
        _ = C1 * |p.2| + C2 := by simp only [C1, C2]; ring
    rw [Real.norm_eq_abs]
    calc |F' r' p| ≤ |deriv (fun α => gaussianQuadrant ρ α (ou1D r' g p.2)) (ou1D r' f p.1) *
            deriv (fun s => ou1D s f p.1) r'| +
          |deriv (fun β => gaussianQuadrant ρ (ou1D r' f p.1) β) (ou1D r' g p.2) *
            deriv (fun s => ou1D s g p.2) r'| := abs_add_le _ _
      _ = |deriv (fun α => gaussianQuadrant ρ α (ou1D r' g p.2)) (ou1D r' f p.1)| *
            |deriv (fun s => ou1D s f p.1) r'| +
          |deriv (fun β => gaussianQuadrant ρ (ou1D r' f p.1) β) (ou1D r' g p.2)| *
            |deriv (fun s => ou1D s g p.2) r'| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * (C1 * |p.1| + C2) + 1 * (C1 * |p.2| + C2) :=
          add_le_add (mul_le_mul hd1 hdu (abs_nonneg _) zero_le_one)
            (mul_le_mul hd2 hdv (abs_nonneg _) zero_le_one)
      _ = C1 * (|p.1| + |p.2|) + 2 * C2 := by ring
  · have hr'0 : 0 < r' := ha0.trans hr'.1
    have hr'1 : r' < 1 := hr'.2.trans hb1
    have hr'abs : |r'| < 1 := abs_lt.2 ⟨by linarith, hr'1⟩
    have h1 := ou1D_mem_Icc hr'abs hf hfη p.1
    have h2 := ou1D_mem_Icc hr'abs hg hgη p.2
    have h1o : ou1D r' f p.1 ∈ Ioo 0 1 := ⟨hη0.trans_le h1.1, h1.2.trans_lt (by linarith)⟩
    have h2o : ou1D r' g p.2 ∈ Ioo 0 1 := ⟨hη0.trans_le h2.1, h2.2.trans_lt (by linarith)⟩
    have hdu := hasDerivAt_ou1D_r hr'0 hr'1 hf hf01 p.1
    have hdv := hasDerivAt_ou1D_r hr'0 hr'1 hg hg01 p.2
    have hpair : HasDerivAt (fun s => (ou1D s f p.1, ou1D s g p.2))
        (∫ y, f y * ouKernelDr r' p.1 y, ∫ y, g y * ouKernelDr r' p.2 y) r' :=
      hdu.prodMk hdv
    have hcomp := (hasFDerivAt_gaussianQuadrant hρ h1o h2o).comp_hasDerivAt r' hpair
    refine hcomp.congr_deriv ?_
    simp [F', deriv_gaussianQuadrant_left hρ h1o h2o, deriv_gaussianQuadrant_right hρ h1o h2o,
      hdu.deriv, hdv.deriv]

private theorem deriv_borellPsi_nonpos {ρ r η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr0 : 0 < r)
    (hr1 : r < 1) (hη0 : 0 < η) (hη1 : η < 1 / 2) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hfη : ∀ y, f y ∈ Icc η (1 - η)) (hgη : ∀ y, g y ∈ Icc η (1 - η)) :
    deriv (borellPsi ρ f g) r ≤ 0 := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hr : |r| < 1 := abs_lt.2 ⟨by linarith, hr1⟩
  have hf01 : ∀ y, f y ∈ Icc 0 1 := fun y => ⟨hη0.le.trans (hfη y).1, (hfη y).2.trans (by linarith)⟩
  have hg01 : ∀ y, g y ∈ Icc 0 1 := fun y => ⟨hη0.le.trans (hgη y).1, (hgη y).2.trans (by linarith)⟩
  suffices hmul : r * deriv (borellPsi ρ f g) r ≤ 0 by nlinarith
  rw [(hasDerivAt_borellPsi hρ0 hρ1 hr0 hr1 hη0 hη1 hf hg hfη hgη).deriv, ← integral_const_mul]
  set u := ou1D r f
  set v := ou1D r g
  have hA_eq : ∀ p : ℝ × ℝ,
      r * (deriv (fun α => gaussianQuadrant ρ α (v p.2)) (u p.1) *
          deriv (fun s => ou1D s f p.1) r +
        deriv (fun β => gaussianQuadrant ρ (u p.1) β) (v p.2) *
          deriv (fun s => ou1D s g p.2) r) =
      (p.1 * deriv u p.1 - deriv (deriv u) p.1) *
        deriv (fun α => gaussianQuadrant ρ α (v p.2)) (u p.1) +
      (p.2 * deriv v p.2 - deriv (deriv v) p.2) *
        deriv (fun β => gaussianQuadrant ρ (u p.1) β) (v p.2) := by
    intro p
    have hu := ou1D_heat_eq hr0 hr1 hf hf01 p.1
    have hv := ou1D_heat_eq hr0 hr1 hg hg01 p.2
    linear_combination deriv (fun α => gaussianQuadrant ρ α (v p.2)) (u p.1) * hu +
      deriv (fun β => gaussianQuadrant ρ (u p.1) β) (v p.2) * hv
  simp_rw [hA_eq]
  -- Both summands are integrable under `correlatedGaussian ρ` (same bound as in `ibp_heat_term`).
  have hu_diff : Differentiable ℝ u := fun x => (hasDerivAt_ou1D_x hr hf hf01 x).differentiableAt
  have hv_diff : Differentiable ℝ v := fun y => (hasDerivAt_ou1D_x hr hg hg01 y).differentiableAt
  have hterm_int (f₁ g₁ : ℝ → ℝ) (hf₁ : Measurable f₁) (hg₁ : Measurable g₁)
      (hf₁η : ∀ y, f₁ y ∈ Icc η (1 - η)) (hg₁η : ∀ y, g₁ y ∈ Icc η (1 - η)) :
      Integrable (fun p : ℝ × ℝ =>
        (p.1 * deriv (ou1D r f₁) p.1 - deriv (deriv (ou1D r f₁)) p.1) *
          deriv (fun α => gaussianQuadrant ρ α (ou1D r g₁ p.2)) (ou1D r f₁ p.1))
        (correlatedGaussian ρ) := by
    have hf₁01 : ∀ y, f₁ y ∈ Icc 0 1 :=
      fun y => ⟨hη0.le.trans (hf₁η y).1, (hf₁η y).2.trans (by linarith)⟩
    have hg₁01 : ∀ y, g₁ y ∈ Icc 0 1 :=
      fun y => ⟨hη0.le.trans (hg₁η y).1, (hg₁η y).2.trans (by linarith)⟩
    set M1 := (√(1 - r ^ 2))⁻¹ * ∫ z : ℝ, |z| ∂gaussianReal 0 1
    set M2 := (1 - r ^ 2)⁻¹ * ∫ z : ℝ, |z ^ 2 - 1| ∂gaussianReal 0 1
    have hK_sub : Icc η (1 - η) ×ˢ Icc η (1 - η) ⊆ Ioo 0 1 ×ˢ Ioo 0 1 := fun q hq =>
      ⟨⟨hη0.trans_le hq.1.1, hq.1.2.trans_lt (by linarith)⟩,
       ⟨hη0.trans_le hq.2.1, hq.2.2.trans_lt (by linarith)⟩⟩
    have hD1_c : Continuous fun p : ℝ × ℝ =>
        deriv (fun α => gaussianQuadrant ρ α (ou1D r g₁ p.2)) (ou1D r f₁ p.1) := by
      have heq : (fun p : ℝ × ℝ =>
            deriv (fun α => gaussianQuadrant ρ α (ou1D r g₁ p.2)) (ou1D r f₁ p.1)) =
          fun p => Φ ((gaussianQuantile (ou1D r g₁ p.2) - ρ * gaussianQuantile (ou1D r f₁ p.1)) /
            √(1 - ρ ^ 2)) := by
        funext p
        have h1 := ou1D_mem_Icc hr hf₁ hf₁η p.1
        have h2 := ou1D_mem_Icc hr hg₁ hg₁η p.2
        exact deriv_gaussianQuadrant_left hρ
          ⟨hη0.trans_le h1.1, h1.2.trans_lt (by linarith)⟩
          ⟨hη0.trans_le h2.1, h2.2.trans_lt (by linarith)⟩
      rw [heq]
      have hu₁c : Continuous (ou1D r f₁) := continuous_ou1D hr hf₁ hf₁01
      have hv₁c : Continuous (ou1D r g₁) := continuous_ou1D hr hg₁ hg₁01
      have hQ1 := continuousOn_gaussianQuantile.comp continuousOn_fst fun q hq => (hK_sub hq).1
      have hQ2 := continuousOn_gaussianQuantile.comp continuousOn_snd fun q hq => (hK_sub hq).2
      exact ((continuous_cdf_gaussianReal 0 one_ne_zero).comp_continuousOn
        ((hQ2.sub (continuousOn_const.mul hQ1)).div_const _)).comp_continuous
        ((hu₁c.comp continuous_fst).prodMk (hv₁c.comp continuous_snd))
        fun p => ⟨ou1D_mem_Icc hr hf₁ hf₁η p.1, ou1D_mem_Icc hr hg₁ hg₁η p.2⟩
    have hmeas : Measurable fun p : ℝ × ℝ =>
        (p.1 * deriv (ou1D r f₁) p.1 - deriv (deriv (ou1D r f₁)) p.1) *
          deriv (fun α => gaussianQuadrant ρ α (ou1D r g₁ p.2)) (ou1D r f₁ p.1) :=
      ((measurable_fst.mul ((measurable_deriv _).comp measurable_fst)).sub
        ((measurable_deriv _).comp measurable_fst)).mul hD1_c.measurable
    have hmap_fst : Integrable (fun p : ℝ × ℝ => |p.1|) (correlatedGaussian ρ) :=
      (MeasurePreserving.mk measurable_fst
        (correlatedGaussian_map_fst ρ)).integrable_comp_of_integrable (g := fun z : ℝ => |z|)
        ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
    refine ((hmap_fst.const_mul M1).add (integrable_const M2)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have h1 := ou1D_mem_Icc hr hf₁ hf₁η p.1
    have h2 := ou1D_mem_Icc hr hg₁ hg₁η p.2
    have hd1 : |deriv (fun α => gaussianQuadrant ρ α (ou1D r g₁ p.2)) (ou1D r f₁ p.1)| ≤ 1 := by
      rw [deriv_gaussianQuadrant_left hρ ⟨hη0.trans_le h1.1, h1.2.trans_lt (by linarith)⟩
        ⟨hη0.trans_le h2.1, h2.2.trans_lt (by linarith)⟩, abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
    rw [Real.norm_eq_abs, abs_mul]
    calc |p.1 * deriv (ou1D r f₁) p.1 - deriv (deriv (ou1D r f₁)) p.1| *
          |deriv (fun α => gaussianQuadrant ρ α (ou1D r g₁ p.2)) (ou1D r f₁ p.1)|
        ≤ |p.1 * deriv (ou1D r f₁) p.1 - deriv (deriv (ou1D r f₁)) p.1| * 1 :=
          mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)
      _ = |p.1 * deriv (ou1D r f₁) p.1 - deriv (deriv (ou1D r f₁)) p.1| := mul_one _
      _ ≤ |p.1 * deriv (ou1D r f₁) p.1| + |deriv (deriv (ou1D r f₁)) p.1| := abs_sub _ _
      _ = |p.1| * |deriv (ou1D r f₁) p.1| + |deriv (deriv (ou1D r f₁)) p.1| := by rw [abs_mul]
      _ ≤ |p.1| * M1 + M2 :=
          add_le_add (mul_le_mul_of_nonneg_left (abs_deriv_ou1D_le hr hf₁ hf₁01 p.1) (abs_nonneg _))
            (abs_deriv_deriv_ou1D_le hr hf₁ hf₁01 p.1)
      _ = M1 * |p.1| + M2 := by ring
  have hsw : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))
      (correlatedGaussian ρ) (correlatedGaussian ρ) :=
    ⟨measurable_swap, correlatedGaussian_map_swap hρ.le⟩
  have hpc : ∀ a b : ℝ, MeasurableEquiv.prodComm (a, b) = (b, a) := fun _ _ => rfl
  have hB_swap : (fun p : ℝ × ℝ =>
        (p.2 * deriv v p.2 - deriv (deriv v) p.2) *
          deriv (fun β => gaussianQuadrant ρ (u p.1) β) (v p.2)) =
      (fun p : ℝ × ℝ =>
        (p.1 * deriv v p.1 - deriv (deriv v) p.1) *
          deriv (fun α => gaussianQuadrant ρ α (u p.2)) (v p.1)) ∘
        (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)) := by
    funext ⟨x, y⟩
    simp only [Function.comp_apply, hpc]
    congr 1
    simp_rw [gaussianQuadrant_comm hρ.le (u x)]
  have hintA := hterm_int f g hf hg hfη hgη
  have hintB : Integrable (fun p : ℝ × ℝ =>
      (p.2 * deriv v p.2 - deriv (deriv v) p.2) *
        deriv (fun β => gaussianQuadrant ρ (u p.1) β) (v p.2)) (correlatedGaussian ρ) := by
    rw [hB_swap]
    exact hsw.integrable_comp_of_integrable (hterm_int g f hg hf hgη hfη)
  rw [integral_add hintA hintB]
  have hA_ibp := ibp_heat_term hρ0 hρ1 hr0 hr1 hη0 hη1 hf hg hfη hgη
  have hB_ibp : ∫ p, (p.2 * deriv v p.2 - deriv (deriv v) p.2) *
        deriv (fun β => gaussianQuadrant ρ (u p.1) β) (v p.2) ∂correlatedGaussian ρ =
      ∫ p, deriv v p.2 *
        (deriv (fun β => deriv (fun β => gaussianQuadrant ρ (u p.1) β) β) (v p.2) * deriv v p.2 +
          ρ * deriv (fun α => deriv (fun β => gaussianQuadrant ρ α β) (v p.2)) (u p.1) *
            deriv u p.1) ∂correlatedGaussian ρ := by
    rw [hB_swap, show ∫ p, ((fun p : ℝ × ℝ =>
      (p.1 * deriv v p.1 - deriv (deriv v) p.1) *
        deriv (fun α => gaussianQuadrant ρ α (u p.2)) (v p.1)) ∘
          (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))) p ∂correlatedGaussian ρ =
      ∫ p : ℝ × ℝ, (p.1 * deriv v p.1 - deriv (deriv v) p.1) *
        deriv (fun α => gaussianQuadrant ρ α (u p.2)) (v p.1) ∂correlatedGaussian ρ from
      hsw.integral_comp' (g := fun p : ℝ × ℝ =>
        (p.1 * deriv v p.1 - deriv (deriv v) p.1) *
          deriv (fun α => gaussianQuadrant ρ α (u p.2)) (v p.1)),
      ibp_heat_term hρ0 hρ1 hr0 hr1 hη0 hη1 hg hf hgη hfη]
    rw [← hsw.integral_comp' (g := fun p : ℝ × ℝ =>
      deriv v p.2 *
        (deriv (fun β => deriv (fun β => gaussianQuadrant ρ (u p.1) β) β) (v p.2) * deriv v p.2 +
          ρ * deriv (fun α => deriv (fun β => gaussianQuadrant ρ α β) (v p.2)) (u p.1) *
            deriv u p.1))]
    refine integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ => ?_)
    simp only [hpc]
    refine congrArg (deriv v x * ·) (congrArg₂ (· + ·) ?_ ?_)
    · refine congrArg (· * deriv v x) ?_
      simp_rw [gaussianQuadrant_comm hρ.le (u y)]
      rfl
    · refine congrArg (fun t => ρ * t * deriv u y) ?_
      exact congrArg (fun F => deriv F (u y)) (funext fun a =>
        congrArg (fun G => deriv G (v x)) (funext fun b => gaussianQuadrant_comm hρ.le b a))
  rw [hA_ibp, hB_ibp]
  -- Integrability of the two quadratic-form pieces (bounded).
  have hquad_int (f₁ g₁ : ℝ → ℝ) (hf₁ : Measurable f₁) (hg₁ : Measurable g₁)
      (hf₁η : ∀ y, f₁ y ∈ Icc η (1 - η)) (hg₁η : ∀ y, g₁ y ∈ Icc η (1 - η)) :
      Integrable (fun p : ℝ × ℝ =>
        deriv (ou1D r f₁) p.1 *
          (deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (ou1D r g₁ p.2)) α)
              (ou1D r f₁ p.1) * deriv (ou1D r f₁) p.1 +
            ρ * deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (ou1D r f₁ p.1))
              (ou1D r g₁ p.2) * deriv (ou1D r g₁) p.2)) (correlatedGaussian ρ) := by
    have hf₁01 : ∀ y, f₁ y ∈ Icc 0 1 :=
      fun y => ⟨hη0.le.trans (hf₁η y).1, (hf₁η y).2.trans (by linarith)⟩
    have hg₁01 : ∀ y, g₁ y ∈ Icc 0 1 :=
      fun y => ⟨hη0.le.trans (hg₁η y).1, (hg₁η y).2.trans (by linarith)⟩
    set M1 := (√(1 - r ^ 2))⁻¹ * ∫ z : ℝ, |z| ∂gaussianReal 0 1
    set s := √(1 - ρ ^ 2)
    set D11 : ℝ × ℝ → ℝ := fun q =>
      -(ρ / s) * (φ (gaussianQuantile q.1))⁻¹ *
        φ ((gaussianQuantile q.2 - ρ * gaussianQuantile q.1) / s)
    set D12 : ℝ × ℝ → ℝ := fun q =>
      s⁻¹ * (φ (gaussianQuantile q.2))⁻¹ *
        φ ((gaussianQuantile q.2 - ρ * gaussianQuantile q.1) / s)
    have hK : IsCompact (Icc η (1 - η) ×ˢ Icc η (1 - η)) := isCompact_Icc.prod isCompact_Icc
    have hK_sub : Icc η (1 - η) ×ˢ Icc η (1 - η) ⊆ Ioo 0 1 ×ˢ Ioo 0 1 := fun q hq =>
      ⟨⟨hη0.trans_le hq.1.1, hq.1.2.trans_lt (by linarith)⟩,
       ⟨hη0.trans_le hq.2.1, hq.2.2.trans_lt (by linarith)⟩⟩
    have hQ1 := continuousOn_gaussianQuantile.comp continuousOn_fst fun q hq => (hK_sub hq).1
    have hQ2 := continuousOn_gaussianQuantile.comp continuousOn_snd fun q hq => (hK_sub hq).2
    have hD11_c : ContinuousOn D11 (Icc η (1 - η) ×ˢ Icc η (1 - η)) :=
      (continuousOn_const.mul
        (((continuous_gaussianPDFReal 0 1).comp_continuousOn hQ1).inv₀ fun q _ =>
          (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne')).mul
        ((continuous_gaussianPDFReal 0 1).comp_continuousOn
          ((hQ2.sub (continuousOn_const.mul hQ1)).div_const s))
    have hD12_c : ContinuousOn D12 (Icc η (1 - η) ×ˢ Icc η (1 - η)) :=
      (continuousOn_const.mul
        (((continuous_gaussianPDFReal 0 1).comp_continuousOn hQ2).inv₀ fun q _ =>
          (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne')).mul
        ((continuous_gaussianPDFReal 0 1).comp_continuousOn
          ((hQ2.sub (continuousOn_const.mul hQ1)).div_const s))
    obtain ⟨B11, hB11⟩ := hK.exists_bound_of_continuousOn hD11_c
    obtain ⟨B12, hB12⟩ := hK.exists_bound_of_continuousOn hD12_c
    have heq : (fun p : ℝ × ℝ =>
          deriv (ou1D r f₁) p.1 *
            (deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (ou1D r g₁ p.2)) α)
                (ou1D r f₁ p.1) * deriv (ou1D r f₁) p.1 +
              ρ * deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (ou1D r f₁ p.1))
                (ou1D r g₁ p.2) * deriv (ou1D r g₁) p.2)) =
        fun p => deriv (ou1D r f₁) p.1 *
          (D11 (ou1D r f₁ p.1, ou1D r g₁ p.2) * deriv (ou1D r f₁) p.1 +
            ρ * D12 (ou1D r f₁ p.1, ou1D r g₁ p.2) * deriv (ou1D r g₁) p.2) := by
      funext p
      have h1 := ou1D_mem_Icc hr hf₁ hf₁η p.1
      have h2 := ou1D_mem_Icc hr hg₁ hg₁η p.2
      have h1o : ou1D r f₁ p.1 ∈ Ioo 0 1 := ⟨hη0.trans_le h1.1, h1.2.trans_lt (by linarith)⟩
      have h2o : ou1D r g₁ p.2 ∈ Ioo 0 1 := ⟨hη0.trans_le h2.1, h2.2.trans_lt (by linarith)⟩
      rw [(hasDerivAt_gaussianQuadrant_left_left hρ h1o h2o).deriv,
        (hasDerivAt_gaussianQuadrant_left_right hρ h1o h2o).deriv]
    rw [heq]
    have hu₁c : Continuous (ou1D r f₁) := continuous_ou1D hr hf₁ hf₁01
    have hv₁c : Continuous (ou1D r g₁) := continuous_ou1D hr hg₁ hg₁01
    have hD11_m : Measurable fun p : ℝ × ℝ => D11 (ou1D r f₁ p.1, ou1D r g₁ p.2) :=
      (hD11_c.comp_continuous ((hu₁c.comp continuous_fst).prodMk (hv₁c.comp continuous_snd))
        fun p => ⟨ou1D_mem_Icc hr hf₁ hf₁η p.1, ou1D_mem_Icc hr hg₁ hg₁η p.2⟩).measurable
    have hD12_m : Measurable fun p : ℝ × ℝ => D12 (ou1D r f₁ p.1, ou1D r g₁ p.2) :=
      (hD12_c.comp_continuous ((hu₁c.comp continuous_fst).prodMk (hv₁c.comp continuous_snd))
        fun p => ⟨ou1D_mem_Icc hr hf₁ hf₁η p.1, ou1D_mem_Icc hr hg₁ hg₁η p.2⟩).measurable
    have hmeas : Measurable fun p : ℝ × ℝ => deriv (ou1D r f₁) p.1 *
        (D11 (ou1D r f₁ p.1, ou1D r g₁ p.2) * deriv (ou1D r f₁) p.1 +
          ρ * D12 (ou1D r f₁ p.1, ou1D r g₁ p.2) * deriv (ou1D r g₁) p.2) :=
      ((measurable_deriv _).comp measurable_fst).mul
        ((hD11_m.mul ((measurable_deriv _).comp measurable_fst)).add
          ((measurable_const.mul hD12_m).mul ((measurable_deriv _).comp measurable_snd)))
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (M1 * (max B11 0 * M1 + ρ * max B12 0 * M1)) (ae_of_all _ fun p => ?_)
    have hM1 : 0 ≤ M1 := (abs_nonneg _).trans (abs_deriv_ou1D_le hr hf₁ hf₁01 0)
    have h1 := ou1D_mem_Icc hr hf₁ hf₁η p.1
    have h2 := ou1D_mem_Icc hr hg₁ hg₁η p.2
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (abs_deriv_ou1D_le hr hf₁ hf₁01 p.1) ?_ (abs_nonneg _) hM1
    calc |D11 (ou1D r f₁ p.1, ou1D r g₁ p.2) * deriv (ou1D r f₁) p.1 +
          ρ * D12 (ou1D r f₁ p.1, ou1D r g₁ p.2) * deriv (ou1D r g₁) p.2|
        ≤ |D11 (ou1D r f₁ p.1, ou1D r g₁ p.2)| * |deriv (ou1D r f₁) p.1| +
          ρ * |D12 (ou1D r f₁ p.1, ou1D r g₁ p.2)| * |deriv (ou1D r g₁) p.2| := by
            have htri := abs_add_le
              (D11 (ou1D r f₁ p.1, ou1D r g₁ p.2) * deriv (ou1D r f₁) p.1)
              (ρ * D12 (ou1D r f₁ p.1, ou1D r g₁ p.2) * deriv (ou1D r g₁) p.2)
            rw [abs_mul (D11 _), abs_mul (ρ * _), abs_mul ρ, abs_of_pos hρ0] at htri
            exact htri
      _ ≤ max B11 0 * M1 + ρ * max B12 0 * M1 :=
          add_le_add
            (mul_le_mul ((hB11 _ ⟨h1, h2⟩).trans (le_max_left _ _))
              (abs_deriv_ou1D_le hr hf₁ hf₁01 p.1) (abs_nonneg _) (le_max_right _ _))
            (mul_le_mul
              (mul_le_mul_of_nonneg_left ((hB12 _ ⟨h1, h2⟩).trans (le_max_left _ _)) hρ0.le)
              (abs_deriv_ou1D_le hr hg₁ hg₁01 p.2) (abs_nonneg _) (by positivity))
  have hQ1_int := hquad_int f g hf hg hfη hgη
  have hQ2_int : Integrable (fun p : ℝ × ℝ =>
      deriv v p.2 *
        (deriv (fun β => deriv (fun β => gaussianQuadrant ρ (u p.1) β) β) (v p.2) * deriv v p.2 +
          ρ * deriv (fun α => deriv (fun β => gaussianQuadrant ρ α β) (v p.2)) (u p.1) *
            deriv u p.1)) (correlatedGaussian ρ) := by
    have hcomp := hsw.integrable_comp_of_integrable (hquad_int g f hg hf hgη hfη)
    refine hcomp.congr (ae_of_all _ fun ⟨x, y⟩ => ?_)
    simp only [Function.comp_apply, hpc]
    refine congrArg (deriv v y * ·) (congrArg₂ (· + ·) ?_ ?_)
    · refine congrArg (· * deriv v y) ?_
      simp_rw [gaussianQuadrant_comm hρ.le (u x)]
      rfl
    · refine congrArg (fun t => ρ * t * deriv u x) ?_
      exact congrArg (fun F => deriv F (u x)) (funext fun a =>
        congrArg (fun G => deriv G (v y)) (funext fun b => gaussianQuadrant_comm hρ.le b a))
  rw [← integral_add hQ1_int hQ2_int]
  refine integral_nonpos fun p => ?_
  change _ ≤ 0
  have h1 := ou1D_mem_Icc hr hf hfη p.1
  have h2 := ou1D_mem_Icc hr hg hgη p.2
  have h1o : u p.1 ∈ Ioo 0 1 := ⟨hη0.trans_le h1.1, h1.2.trans_lt (by linarith)⟩
  have h2o : v p.2 ∈ Ioo 0 1 := ⟨hη0.trans_le h2.1, h2.2.trans_lt (by linarith)⟩
  have hneg := dotProduct_mulVec_rhoHessian_gaussianQuadrant_nonpos hρ0 hρ1 h1o h2o
    ![deriv u p.1, deriv v p.2]
  have heq_quad :
      deriv u p.1 *
        (deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (v p.2)) α) (u p.1) * deriv u p.1 +
          ρ * deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (u p.1)) (v p.2) *
            deriv v p.2) +
      deriv v p.2 *
        (deriv (fun β => deriv (fun β => gaussianQuadrant ρ (u p.1) β) β) (v p.2) * deriv v p.2 +
          ρ * deriv (fun α => deriv (fun β => gaussianQuadrant ρ α β) (v p.2)) (u p.1) *
            deriv u p.1) =
      ![deriv u p.1, deriv v p.2] ⬝ᵥ
        ((rhoHessian ρ (gaussianQuadrant ρ) (u p.1) (v p.2)).mulVec
          ![deriv u p.1, deriv v p.2]) := by
    rw [rhoHessian_def]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply]
    ring
  exact heq_quad ▸ hneg

theorem antitoneOn_borellPsi {ρ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη0 : 0 < η)
    (hη1 : η < 1 / 2) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfη : ∀ y, f y ∈ Icc η (1 - η)) (hgη : ∀ y, g y ∈ Icc η (1 - η)) :
    AntitoneOn (borellPsi ρ f g) (Ioo 0 1) := by
  have hdiff : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (borellPsi ρ f g) r := fun r hr =>
    (hasDerivAt_borellPsi hρ0 hρ1 hr.1 hr.2 hη0 hη1 hf hg hfη hgη).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
    (fun r hr => (hdiff r hr).continuousAt.continuousWithinAt)
    (by rw [interior_Ioo]; exact fun r hr => (hdiff r hr).differentiableWithinAt)
    (by
      rw [interior_Ioo]
      exact fun r hr => deriv_borellPsi_nonpos hρ0 hρ1 hr.1 hr.2 hη0 hη1 hf hg hfη hgη)

end ProbabilityTheory
