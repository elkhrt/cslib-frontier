/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Borell
import CslibFrontier.Foundations.Probability.Gaussian.NoiseSemigroup
import CslibFrontier.Foundations.Probability.Gaussian.QuadrantDeriv
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Unconditional Borell isoperimetric theorem via Ornstein–Uhlenbeck heat flow

This module proves the one-dimensional two-function Borell isoperimetric inequality
unconditionally for all correlations `ρ ∈ [0, 1]` by the Ornstein–Uhlenbeck semigroup
interpolation method, and combines it with coordinate tensorization and reflection symmetry to
establish unconditional Gaussian noise stability bounds across the full correlation range
`ρ ∈ [-1, 1]`.

For `ρ ∈ (0, 1)` and measurable `f, g : ℝ → [δ, 1 - δ]` (with `0 < δ < 1 / 2`), the
one-dimensional noise smoothing `u(r, x) = E[f(r x + √(1 - r²) W)]` satisfies the pointwise
Ornstein–Uhlenbeck differential equation `r ∂_r u = x ∂_x u - ∂_{xx} u` for `r ∈ (0, 1)`, obtained
by differentiating under the integral sign against the one-dimensional Mehler kernel.
Differentiating `G(r) = E_{(z, z')}[Λ_ρ(u(r, z), v(r, z'))]` for `ρ`-correlated standard Gaussians
`(z, z')` and applying Gaussian integration by parts (Stein's lemma) along each coordinate yields
`r G'(r) = E[(u'(z), v'(z'))ᵀ H_ρ Λ_ρ(u(r, z), v(r, z')) (u'(z), v'(z'))] ≤ 0`, since the
`ρ`-Hessian `H_ρ Λ_ρ` is negative semidefinite on `(0, 1)²`. Passing to the boundary limits
`r → 0⁺` and `r → 1⁻` and then letting `δ → 0⁺` establishes `TwoFunctionBorellInequality ρ (Fin 1)`.

Tensorization extends the inequality to every finite coordinate type `ι`, yielding:
* the unconditional two-function and two-set Borell inequalities for `ρ ∈ [0, 1]`;
* the Gaussian noise stability upper bound `Stab_ρ[f] ≤ Λ_ρ(E f, E f)` for `ρ ∈ [0, 1]` and
  measurable `f : (ι → ℝ) → [0, 1]`;
* the negative-correlation lower bounds `Λ_ρ(E f, E g) ≤ E[f(z) g(z')]` and
  `Λ_ρ(E f, E f) ≤ Stab_ρ[f]` for `ρ ∈ [-1, 0]` via reflection in the second coordinate;
* the balanced `[-1, 1]`-valued upper (`ρ ∈ [0, 1]`) and lower (`ρ ∈ [-1, 0]`) bounds
  `1 - (2 / π) arccos ρ`.

## Main definitions

* `ProbabilityTheory.mehlerKernel`: the one-dimensional Mehler transition density kernel
  `K(r, x, y) = φ_{r x, 1 - r²}(y) / φ_{0, 1}(y)` relative to the standard Gaussian measure.
* `ProbabilityTheory.borellHeatFlow`: the one-dimensional Ornstein–Uhlenbeck Borell heat-flow
  functional `G(r) = E_{(z, z')}[Λ_ρ(U_r f(z), U_r g(z'))]`.

## Main results

* `ProbabilityTheory.mehlerKernel_eq_pdf_div`, `ProbabilityTheory.integral_mehlerKernel_mul`:
  density-ratio and Gaussian-noise change-of-variables identities for the Mehler kernel.
* `ProbabilityTheory.hasDerivAt_borellHeatFlow_nonpos`,
  `ProbabilityTheory.antitoneOn_borellHeatFlow`, `ProbabilityTheory.tendsto_borellHeatFlow_zero`,
  `ProbabilityTheory.tendsto_borellHeatFlow_one`: monotonicity and boundary limits of the
  Ornstein–Uhlenbeck Borell heat flow on `(0, 1)`.
* `ProbabilityTheory.twoFunctionBorellInequality_fin_one`: unconditional 1D two-function Borell
  inequality for `0 ≤ ρ ≤ 1`.
* `ProbabilityTheory.twoFunctionBorellInequality`: unconditional `n`-dimensional two-function
  Borell inequality for `0 ≤ ρ ≤ 1`.
* `ProbabilityTheory.twoSetBorellInequality`: unconditional two-set Borell inequality for
  `0 ≤ ρ ≤ 1`.
* `ProbabilityTheory.integral_mul_correlatedGaussianPi_le_gaussianQuadrant`,
  `ProbabilityTheory.gaussianNoiseStability_le_gaussianQuadrant`: unconditional Gaussian
  correlation and noise stability upper bounds for `0 ≤ ρ ≤ 1`.
* `ProbabilityTheory.gaussianQuadrant_le_integral_mul_correlatedGaussianPi`,
  `ProbabilityTheory.gaussianQuadrant_le_gaussianNoiseStability`,
  `ProbabilityTheory.twoSetBorellInequality_neg`: unconditional negative-correlation lower bounds
  for `-1 ≤ ρ ≤ 0`.
* `ProbabilityTheory.gaussianNoiseStability_le_of_mem_Icc_neg_one_one`,
  `ProbabilityTheory.le_gaussianNoiseStability_of_mem_Icc_neg_one_one`: balanced `[-1, 1]`-valued
  bounds `1 - (2 / π) arccos ρ`.
-/

public section

open MeasureTheory Real Set Filter Topology Matrix
open scoped NNReal ENNReal

namespace ProbabilityTheory

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

/-! ### 1D Mehler kernel and Ornstein–Uhlenbeck smoothing -/

/-- The one-dimensional **Mehler transition density kernel**
`K(r, x, y) = φ_{r x, 1 - r²}(y) / φ_{0, 1}(y)` relative to the standard Gaussian measure,
written in explicit exponential form. -/
noncomputable def mehlerKernel (r x y : ℝ) : ℝ :=
  (√(1 - r ^ 2))⁻¹ * rexp (-(r ^ 2 * x ^ 2 - 2 * r * x * y + r ^ 2 * y ^ 2) / (2 * (1 - r ^ 2)))

/-- First spatial derivative factor `r (y - r x) / (1 - r²)` of `log K(r, x, y)`. -/
private noncomputable def mehlerDxFactor (r x y : ℝ) : ℝ :=
  r * (y - r * x) / (1 - r ^ 2)

/-- Second spatial derivative factor `r² / (1 - r²) · ((y - r x)² / (1 - r²) - 1)`. -/
private noncomputable def mehlerDxxFactor (r x y : ℝ) : ℝ :=
  r ^ 2 / (1 - r ^ 2) * ((y - r * x) ^ 2 / (1 - r ^ 2) - 1)

/-- Correlation derivative factor `∂_r log K(r, x, y)`. -/
private noncomputable def mehlerDrFactor (r x y : ℝ) : ℝ :=
  r / (1 - r ^ 2) + (x * y * (1 + r ^ 2) - r * (x ^ 2 + y ^ 2)) / (1 - r ^ 2) ^ 2

/-- One-dimensional Ornstein–Uhlenbeck noise operator `U_r f(x) = E[f(r x + √(1 - r²) W)]`. -/
private noncomputable def ou1D (f : ℝ → ℝ) (r x : ℝ) : ℝ :=
  ∫ w, f (r * x + √(1 - r ^ 2) * w) ∂gaussianReal 0 1

/-- First spatial derivative of `ou1D f r` at `x`. -/
private noncomputable def ou1D_dx (f : ℝ → ℝ) (r x : ℝ) : ℝ :=
  (r / √(1 - r ^ 2)) * ∫ w, w * f (r * x + √(1 - r ^ 2) * w) ∂gaussianReal 0 1

/-- Second spatial derivative of `ou1D f r` at `x`. -/
private noncomputable def ou1D_dxx (f : ℝ → ℝ) (r x : ℝ) : ℝ :=
  (r ^ 2 / (1 - r ^ 2)) * ∫ w, (w ^ 2 - 1) * f (r * x + √(1 - r ^ 2) * w) ∂gaussianReal 0 1

/-- Correlation derivative of `ou1D f · x` at `r`. -/
private noncomputable def ou1D_dr (f : ℝ → ℝ) (r x : ℝ) : ℝ :=
  (x / √(1 - r ^ 2)) * ∫ w, w * f (r * x + √(1 - r ^ 2) * w) ∂gaussianReal 0 1 -
    (r / (1 - r ^ 2)) * ∫ w, (w ^ 2 - 1) * f (r * x + √(1 - r ^ 2) * w) ∂gaussianReal 0 1

private theorem one_sub_sq_pos_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo 0 1) : 0 < 1 - r ^ 2 := by
  nlinarith [hr.1, hr.2]

/-- The Mehler kernel is nonnegative everywhere. -/
theorem mehlerKernel_nonneg (r x y : ℝ) : 0 ≤ mehlerKernel r x y := by
  unfold mehlerKernel; positivity

/-- For `r ∈ (0, 1)`, the Mehler kernel equals the Gaussian density ratio
`φ_{r x, 1 - r²}(y) / φ_{0, 1}(y)`. -/
theorem mehlerKernel_eq_pdf_div {r : ℝ} (hr : r ∈ Ioo 0 1) (x y : ℝ) :
    mehlerKernel r x y =
      gaussianPDFReal (r * x) (1 - r ^ 2).toNNReal y / gaussianPDFReal 0 1 y := by
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_mem_Ioo hr
  simp only [mehlerKernel, gaussianPDFReal_def, Real.coe_toNNReal _ hv.le, NNReal.coe_one,
    mul_one, sub_zero]
  rw [Real.sqrt_mul (by positivity) (1 - r ^ 2)]
  have h1 : √(2 * π) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have h2 : √(1 - r ^ 2) ≠ 0 := (sqrt_pos.2 hv).ne'
  have h3 : rexp (-y ^ 2 / 2) ≠ 0 := (exp_pos _).ne'
  field_simp
  rw [← exp_add]
  congr 1
  field_simp
  ring

/-- Pushing forward `gaussianReal 0 1` along `w ↦ r x + √(1 - r²) w` gives `gaussianReal 0 1`
weighted by `mehlerKernel`. -/
private theorem map_noisy1D_eq_withDensity {r : ℝ} (hr : r ∈ Ioo 0 1) (x : ℝ) :
    (gaussianReal 0 1).map (fun w => r * x + √(1 - r ^ 2) * w) =
      (gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal (mehlerKernel r x y)) := by
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_mem_Ioo hr
  have hv0 : (1 - r ^ 2).toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hv
  have hmap : (gaussianReal 0 1).map (fun w => r * x + √(1 - r ^ 2) * w) =
      gaussianReal (r * x) (1 - r ^ 2).toNNReal := by
    rw [show (fun w => r * x + √(1 - r ^ 2) * w) =
        (fun s => r * x + s) ∘ fun w => √(1 - r ^ 2) * w from rfl,
      ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    exact congrArg₂ _ (by ring)
      (Subtype.ext (by simp [Real.sq_sqrt hv.le, Real.coe_toNNReal _ hv.le]))
  rw [hmap, gaussianReal_eq_withDensity_div _ hv0]
  congr 1
  funext y
  rw [mehlerKernel_eq_pdf_div hr]

/-- Change of variables between the Mehler kernel integral and the Gaussian noise representation. -/
theorem integral_mehlerKernel_mul {r : ℝ} (hr : r ∈ Ioo 0 1) (x : ℝ) {h : ℝ → ℝ}
    (hh : Measurable h) :
    ∫ y, mehlerKernel r x y * h y ∂gaussianReal 0 1 =
      ∫ w, h (r * x + √(1 - r ^ 2) * w) ∂gaussianReal 0 1 := by
  have hT : Measurable fun w => r * x + √(1 - r ^ 2) * w := by fun_prop
  rw [← integral_map hT.aemeasurable hh.aestronglyMeasurable, map_noisy1D_eq_withDensity hr x,
    integral_withDensity_eq_integral_toReal_smul (by unfold mehlerKernel; fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (mehlerKernel_nonneg r x y)]

private theorem ou1D_eq_integral_mehlerKernel {f : ℝ → ℝ} (hf : Measurable f) {r : ℝ}
    (hr : r ∈ Ioo 0 1) (x : ℝ) :
    ou1D f r x = ∫ y, mehlerKernel r x y * f y ∂gaussianReal 0 1 :=
  (integral_mehlerKernel_mul hr x hf).symm

private theorem ou1D_dx_eq_integral_mehler {f : ℝ → ℝ} (hf : Measurable f) {r : ℝ}
    (hr : r ∈ Ioo 0 1) (x : ℝ) :
    ou1D_dx f r x =
      ∫ y, mehlerDxFactor r x y * mehlerKernel r x y * f y ∂gaussianReal 0 1 := by
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_mem_Ioo hr
  have hs : √(1 - r ^ 2) ≠ 0 := (sqrt_pos.2 hv).ne'
  have hh : Measurable fun y => mehlerDxFactor r x y * f y := by
    unfold mehlerDxFactor; fun_prop
  have h1 := integral_mehlerKernel_mul hr x hh
  rw [show (fun y => mehlerDxFactor r x y * mehlerKernel r x y * f y) =
      fun y => mehlerKernel r x y * (mehlerDxFactor r x y * f y) by funext y; ring, h1, ou1D_dx,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [mehlerDxFactor]
  have hsub : r * x + √(1 - r ^ 2) * w - r * x = √(1 - r ^ 2) * w := by ring
  have hsq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hv.le
  rw [hsub]
  field_simp
  rw [hsq]

private theorem ou1D_dxx_eq_integral_mehler {f : ℝ → ℝ} (hf : Measurable f) {r : ℝ}
    (hr : r ∈ Ioo 0 1) (x : ℝ) :
    ou1D_dxx f r x =
      ∫ y, mehlerDxxFactor r x y * mehlerKernel r x y * f y ∂gaussianReal 0 1 := by
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_mem_Ioo hr
  have hh : Measurable fun y => mehlerDxxFactor r x y * f y := by
    unfold mehlerDxxFactor; fun_prop
  have h1 := integral_mehlerKernel_mul hr x hh
  rw [show (fun y => mehlerDxxFactor r x y * mehlerKernel r x y * f y) =
      fun y => mehlerKernel r x y * (mehlerDxxFactor r x y * f y) by funext y; ring, h1,
    ou1D_dxx, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [mehlerDxxFactor]
  have hsq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hv.le
  have hsub : r * x + √(1 - r ^ 2) * w - r * x = √(1 - r ^ 2) * w := by ring
  rw [hsub, mul_pow, hsq, mul_div_cancel_left₀ _ hv.ne']
  ring

/-! ### Pointwise derivatives of the Mehler kernel -/

private theorem hasDerivAt_mehlerKernel_x {r : ℝ} (hr : r ∈ Ioo 0 1) (x y : ℝ) :
    HasDerivAt (fun x => mehlerKernel r x y)
      (mehlerDxFactor r x y * mehlerKernel r x y) x := by
  have hv : 1 - r ^ 2 ≠ 0 := (one_sub_sq_pos_of_mem_Ioo hr).ne'
  unfold mehlerKernel mehlerDxFactor
  have hpoly : HasDerivAt (fun x => -(r ^ 2 * x ^ 2 - 2 * r * x * y + r ^ 2 * y ^ 2) /
      (2 * (1 - r ^ 2))) (r * (y - r * x) / (1 - r ^ 2)) x := by
    have h1 : HasDerivAt (fun x => r ^ 2 * x ^ 2) (r ^ 2 * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (r ^ 2)
    have h2 : HasDerivAt (fun x => 2 * r * x * y) (2 * r * y) x := by
      have := (hasDerivAt_id' x).const_mul (2 * r * y)
      convert this using 1
      · funext s; ring
      · ring
    have h3 : HasDerivAt (fun x => r ^ 2 * x ^ 2 - 2 * r * x * y + r ^ 2 * y ^ 2)
        (r ^ 2 * (2 * x) - 2 * r * y) x := by
      simpa using (h1.sub h2).add_const (r ^ 2 * y ^ 2)
    refine (h3.neg.div_const (2 * (1 - r ^ 2))).congr_deriv ?_
    field_simp
    ring
  refine (hpoly.exp.const_mul (√(1 - r ^ 2))⁻¹).congr_deriv ?_
  ring

private theorem hasDerivAt_mehlerKernel_xx {r : ℝ} (hr : r ∈ Ioo 0 1) (x y : ℝ) :
    HasDerivAt (fun x => mehlerDxFactor r x y * mehlerKernel r x y)
      (mehlerDxxFactor r x y * mehlerKernel r x y) x := by
  have hv : 1 - r ^ 2 ≠ 0 := (one_sub_sq_pos_of_mem_Ioo hr).ne'
  have hdx : HasDerivAt (fun x => mehlerDxFactor r x y) (-(r ^ 2) / (1 - r ^ 2)) x := by
    unfold mehlerDxFactor
    have h1 : HasDerivAt (fun x => y - r * x) (-r) x := by
      simpa using ((hasDerivAt_id' x).const_mul r).const_sub y
    refine ((h1.const_mul r).div_const (1 - r ^ 2)).congr_deriv ?_
    ring
  refine (hdx.mul (hasDerivAt_mehlerKernel_x hr x y)).congr_deriv ?_
  unfold mehlerDxFactor mehlerDxxFactor
  field_simp
  ring

private theorem hasDerivAt_mehlerKernel_r {r : ℝ} (hr : r ∈ Ioo 0 1) (x y : ℝ) :
    HasDerivAt (fun r => mehlerKernel r x y)
      (mehlerDrFactor r x y * mehlerKernel r x y) r := by
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_mem_Ioo hr
  have hv' : 1 - r ^ 2 ≠ 0 := hv.ne'
  have hs : √(1 - r ^ 2) ≠ 0 := (sqrt_pos.2 hv).ne'
  have h1mr2 : HasDerivAt (fun r => 1 - r ^ 2) (-2 * r) r := by
    have := (hasDerivAt_pow 2 r).const_sub (1 : ℝ)
    convert this using 1; ring
  have hpre : HasDerivAt (fun r => (√(1 - r ^ 2))⁻¹)
      (r / (1 - r ^ 2) * (√(1 - r ^ 2))⁻¹) r := by
    have hpow := (Real.hasDerivAt_rpow_const (x := 1 - r ^ 2) (p := -(1 / 2 : ℝ))
      (Or.inl hv')).comp r h1mr2
    have hev : (fun s => (√(1 - s ^ 2))⁻¹) =ᶠ[𝓝 r] fun s => (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      have hvs : 0 ≤ 1 - s ^ 2 := (one_sub_sq_pos_of_mem_Ioo hs).le
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hvs]
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Real.rpow_sub hv, Real.rpow_one, Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow]
    field_simp
  have hnum : HasDerivAt (fun r => -(r ^ 2 * x ^ 2 - 2 * r * x * y + r ^ 2 * y ^ 2))
      (-(2 * r * x ^ 2 - 2 * x * y + 2 * r * y ^ 2)) r := by
    have ha : HasDerivAt (fun r => r ^ 2 * x ^ 2) (2 * r * x ^ 2) r := by
      have := (hasDerivAt_pow 2 r).mul_const (x ^ 2)
      convert this using 1; ring
    have hb : HasDerivAt (fun r => 2 * r * x * y) (2 * x * y) r := by
      have := (hasDerivAt_id' r).const_mul (2 * x * y)
      convert this using 1
      · funext s; ring
      · ring
    have hc : HasDerivAt (fun r => r ^ 2 * y ^ 2) (2 * r * y ^ 2) r := by
      have := (hasDerivAt_pow 2 r).mul_const (y ^ 2)
      convert this using 1; ring
    exact ((ha.sub hb).add hc).neg
  have hden : HasDerivAt (fun r => 2 * (1 - r ^ 2)) (-4 * r) r := by
    convert h1mr2.const_mul 2 using 1; ring
  have hexpArg : HasDerivAt
      (fun r => -(r ^ 2 * x ^ 2 - 2 * r * x * y + r ^ 2 * y ^ 2) / (2 * (1 - r ^ 2)))
      ((x * y * (1 + r ^ 2) - r * (x ^ 2 + y ^ 2)) / (1 - r ^ 2) ^ 2) r := by
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    field_simp
    ring
  unfold mehlerKernel mehlerDrFactor
  refine (hpre.mul hexpArg.exp).congr_deriv ?_
  ring

/-! ### Exponential domination bounds and differentiation of `ou1D` -/

private theorem integrable_exp_abs_mul_gaussianReal (c : ℝ) :
    Integrable (fun y : ℝ => rexp (c * |y|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
    (by fun_prop : Continuous fun y : ℝ => rexp (c * |y|)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (exp_nonneg _), Pi.add_apply]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    linarith [exp_pos (-c * y)]
  · rw [abs_of_nonpos hy, mul_neg, ← neg_mul]
    linarith [exp_pos (c * y)]

private theorem integrable_abs_sq_sub_one_gaussianReal :
    Integrable (fun w : ℝ => |w ^ 2 - 1|) (gaussianReal 0 1) := by
  refine ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq.add
    (integrable_const (1 : ℝ))).mono'
    (by fun_prop : Continuous fun w : ℝ => |w ^ 2 - 1|).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_abs, Pi.add_apply, id_eq, abs_le]
  constructor <;> nlinarith [sq_nonneg w]

private theorem mehlerKernel_le {r b R x y : ℝ} (hr0 : 0 ≤ r) (hrb : r ≤ b) (hb : b < 1)
    (hx : |x| ≤ R) :
    mehlerKernel r x y ≤ (√(1 - b ^ 2))⁻¹ * rexp (b * R / (1 - b ^ 2) * |y|) := by
  have hb0 : 0 ≤ b := hr0.trans hrb
  have hvb : 0 < 1 - b ^ 2 := by nlinarith
  have hvr : 1 - b ^ 2 ≤ 1 - r ^ 2 := by nlinarith
  have hvr0 : 0 < 1 - r ^ 2 := hvb.trans_le hvr
  have hR0 : 0 ≤ R := (abs_nonneg x).trans hx
  unfold mehlerKernel
  refine mul_le_mul (inv_anti₀ (sqrt_pos.2 hvb) (Real.sqrt_le_sqrt hvr)) (exp_le_exp.2 ?_)
    (exp_nonneg _) (by positivity)
  have hxy : 2 * r * x * y ≤ 2 * r * |x| * |y| := by
    calc 2 * r * x * y = 2 * r * (x * y) := by ring
      _ ≤ 2 * r * |x * y| := by gcongr; exact le_abs_self _
      _ = 2 * r * |x| * |y| := by rw [abs_mul]; ring
  have hnum : -(r ^ 2 * x ^ 2 - 2 * r * x * y + r ^ 2 * y ^ 2) ≤ 2 * r * R * |y| := by
    have h1 : 0 ≤ r ^ 2 * x ^ 2 := by positivity
    have h2 : 0 ≤ r ^ 2 * y ^ 2 := by positivity
    have h3 : 2 * r * |x| * |y| ≤ 2 * r * R * |y| := by gcongr
    linarith
  calc -(r ^ 2 * x ^ 2 - 2 * r * x * y + r ^ 2 * y ^ 2) / (2 * (1 - r ^ 2))
      ≤ (2 * r * R * |y|) / (2 * (1 - r ^ 2)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (r * R / (1 - r ^ 2)) * |y| := by field_simp
    _ ≤ (b * R / (1 - b ^ 2)) * |y| :=
        mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) (by gcongr) hvb hvr)
          (abs_nonneg y)

private theorem one_add_sq_le_two_mul_exp_abs (y : ℝ) : 1 + y ^ 2 ≤ 2 * rexp |y| := by
  have h1 : 1 + |y| + |y| ^ 2 / 2 ≤ rexp |y| := by
    have := Real.sum_le_exp_of_nonneg (abs_nonneg y) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at this
    linarith
  rw [sq_abs] at h1
  nlinarith [abs_nonneg y]

private theorem integrable_ou1D_bound {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ y, f y ∈ Icc 0 1) {r : ℝ} (hr : r ∈ Ioo 0 1) (x : ℝ) :
    Integrable (fun y => mehlerKernel r x y * f y) (gaussianReal 0 1) := by
  refine ((integrable_exp_abs_mul_gaussianReal (r * |x| / (1 - r ^ 2))).const_mul
    (√(1 - r ^ 2))⁻¹).mono' (by unfold mehlerKernel; fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mehlerKernel_nonneg _ _ _),
    abs_of_nonneg (hf01 y).1]
  exact (mul_le_of_le_one_right (mehlerKernel_nonneg _ _ _) (hf01 y).2).trans
    (mehlerKernel_le hr.1.le le_rfl hr.2 le_rfl)

private theorem ou1D_mem_Icc {f : ℝ → ℝ} (hf : Measurable f) {a b : ℝ} (hab : ∀ y, f y ∈ Icc a b)
    (r x : ℝ) : ou1D f r x ∈ Icc a b := by
  have hint : Integrable (fun w => f (r * x + √(1 - r ^ 2) * w)) (gaussianReal 0 1) :=
    Integrable.of_mem_Icc a b (hf.comp (by fun_prop)).aemeasurable (ae_of_all _ fun _ => hab _)
  exact ⟨(by simp : a = ∫ _, a ∂gaussianReal 0 1) ▸
      integral_mono (integrable_const a) hint fun w => (hab _).1,
    (integral_mono hint (integrable_const b) fun w => (hab _).2).trans_eq (by simp)⟩

private theorem ou1D_dr_eq_integral_mehler_of_Icc {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ y, f y ∈ Icc 0 1) {r : ℝ} (hr : r ∈ Ioo 0 1) (x : ℝ) :
    ou1D_dr f r x =
      ∫ y, mehlerDrFactor r x y * mehlerKernel r x y * f y ∂gaussianReal 0 1 := by
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_mem_Ioo hr
  have hs : √(1 - r ^ 2) ≠ 0 := (sqrt_pos.2 hv).ne'
  have hh : Measurable fun y => mehlerDrFactor r x y * f y := by
    unfold mehlerDrFactor; fun_prop
  have h1 := integral_mehlerKernel_mul hr x hh
  rw [show (fun y => mehlerDrFactor r x y * mehlerKernel r x y * f y) =
      fun y => mehlerKernel r x y * (mehlerDrFactor r x y * f y) by funext y; ring, h1]
  have halg (w : ℝ) :
      mehlerDrFactor r x (r * x + √(1 - r ^ 2) * w) =
        x / √(1 - r ^ 2) * w - r / (1 - r ^ 2) * (w ^ 2 - 1) := by
    simp only [mehlerDrFactor]
    have hsq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hv.le
    have hnum : x * (r * x + √(1 - r ^ 2) * w) * (1 + r ^ 2) -
        r * (x ^ 2 + (r * x + √(1 - r ^ 2) * w) ^ 2) =
        (1 - r ^ 2) * (√(1 - r ^ 2) * x * w - r * w ^ 2) := by
      linear_combination (-r * w ^ 2) * hsq
    rw [hnum]
    field_simp
    linear_combination x * w * hsq
  have hmul (w : ℝ) :
      mehlerDrFactor r x (r * x + √(1 - r ^ 2) * w) * f (r * x + √(1 - r ^ 2) * w) =
        x / √(1 - r ^ 2) * (w * f (r * x + √(1 - r ^ 2) * w)) -
          r / (1 - r ^ 2) * ((w ^ 2 - 1) * f (r * x + √(1 - r ^ 2) * w)) := by
    rw [halg w]; ring
  simp_rw [hmul]
  have hw1 : Integrable (fun w : ℝ => w * f (r * x + √(1 - r ^ 2) * w)) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm.mono'
      (measurable_id.mul (hf.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf01 _).1]
        exact mul_le_of_le_one_right (abs_nonneg w) (hf01 _).2)
  have hw2 : Integrable (fun w : ℝ => (w ^ 2 - 1) * f (r * x + √(1 - r ^ 2) * w))
      (gaussianReal 0 1) :=
    integrable_abs_sq_sub_one_gaussianReal.mono'
      ((measurable_id.pow_const 2 |>.sub measurable_const).mul
        (hf.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf01 _).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hf01 _).2)
  rw [integral_sub (hw1.const_mul _) (hw2.const_mul _), integral_const_mul, integral_const_mul]
  rfl

private theorem mul_ou1D_dr_eq (f : ℝ → ℝ) (r x : ℝ) :
    r * ou1D_dr f r x = x * ou1D_dx f r x - ou1D_dxx f r x := by
  unfold ou1D_dr ou1D_dx ou1D_dxx; ring

private theorem abs_ou1D_dx_le {f : ℝ → ℝ} (hf01 : ∀ y, f y ∈ Icc 0 1) {r : ℝ} (hr : r ∈ Ioo 0 1)
    (x : ℝ) :
    |ou1D_dx f r x| ≤ r / √(1 - r ^ 2) * ∫ w, |w| ∂gaussianReal 0 1 := by
  have hr0 : 0 < r := hr.1
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_mem_Ioo hr
  unfold ou1D_dx
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r / √(1 - r ^ 2))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _)
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
    (ae_of_all _ fun w => ?_))
  dsimp only
  rw [abs_mul, abs_of_nonneg (hf01 _).1]
  exact mul_le_of_le_one_right (abs_nonneg w) (hf01 _).2

private theorem abs_ou1D_dxx_le {f : ℝ → ℝ} (hf01 : ∀ y, f y ∈ Icc 0 1) {r : ℝ} (hr : r ∈ Ioo 0 1)
    (x : ℝ) :
    |ou1D_dxx f r x| ≤ r ^ 2 / (1 - r ^ 2) * ∫ w, |w ^ 2 - 1| ∂gaussianReal 0 1 := by
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_mem_Ioo hr
  unfold ou1D_dxx
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 2 / (1 - r ^ 2))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) integrable_abs_sq_sub_one_gaussianReal
    (ae_of_all _ fun w => ?_))
  dsimp only
  rw [abs_mul, abs_of_nonneg (hf01 _).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf01 _).2

private theorem abs_ou1D_dr_le {f : ℝ → ℝ} (hf01 : ∀ y, f y ∈ Icc 0 1) {r b : ℝ}
    (hr : r ∈ Ioo 0 1) (hrb : r ≤ b) (hb : b < 1) (x : ℝ) :
    |ou1D_dr f r x| ≤
      |x| / √(1 - b ^ 2) * (∫ w, |w| ∂gaussianReal 0 1) +
        b / (1 - b ^ 2) * (∫ w, |w ^ 2 - 1| ∂gaussianReal 0 1) := by
  have hr0 : 0 < r := hr.1
  have hb0 : 0 < b := hr0.trans_le hrb
  have hvb : 0 < 1 - b ^ 2 := by nlinarith
  have hvr : 1 - b ^ 2 ≤ 1 - r ^ 2 := by nlinarith
  have hvr0 : 0 < 1 - r ^ 2 := hvb.trans_le hvr
  have h1 : |x / √(1 - r ^ 2) * ∫ w, w * f (r * x + √(1 - r ^ 2) * w) ∂gaussianReal 0 1| ≤
      |x| / √(1 - b ^ 2) * ∫ w, |w| ∂gaussianReal 0 1 := by
    rw [abs_mul, abs_div, abs_of_pos (sqrt_pos.2 hvr0)]
    have hi : |∫ w, w * f (r * x + √(1 - r ^ 2) * w) ∂gaussianReal 0 1| ≤
        ∫ w, |w| ∂gaussianReal 0 1 :=
      abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ => abs_nonneg _)
        ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
        (ae_of_all _ fun w => by
          dsimp only
          rw [abs_mul, abs_of_nonneg (hf01 _).1]
          exact mul_le_of_le_one_right (abs_nonneg w) (hf01 _).2))
    refine mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg x) (sqrt_pos.2 hvb)
      (Real.sqrt_le_sqrt hvr)) hi (abs_nonneg _) (by positivity)
  have h2 : |r / (1 - r ^ 2) *
        ∫ w, (w ^ 2 - 1) * f (r * x + √(1 - r ^ 2) * w) ∂gaussianReal 0 1| ≤
      b / (1 - b ^ 2) * ∫ w, |w ^ 2 - 1| ∂gaussianReal 0 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r / (1 - r ^ 2))]
    have hi : |∫ w, (w ^ 2 - 1) * f (r * x + √(1 - r ^ 2) * w) ∂gaussianReal 0 1| ≤
        ∫ w, |w ^ 2 - 1| ∂gaussianReal 0 1 :=
      abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ => abs_nonneg _) integrable_abs_sq_sub_one_gaussianReal
        (ae_of_all _ fun w => by
          dsimp only
          rw [abs_mul, abs_of_nonneg (hf01 _).1]
          exact mul_le_of_le_one_right (abs_nonneg _) (hf01 _).2))
    refine mul_le_mul (div_le_div₀ hb0.le hrb hvb hvr) hi (abs_nonneg _) (by positivity)
  unfold ou1D_dr
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Differentiation of `x ↦ ou1D f r x` under the integral sign. -/
private theorem hasDerivAt_ou1D_x {f : ℝ → ℝ} (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1)
    {r : ℝ} (hr : r ∈ Ioo 0 1) (x₀ : ℝ) :
    HasDerivAt (fun x => ou1D f r x) (ou1D_dx f r x₀) x₀ := by
  have hr0 : 0 < r := hr.1
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_mem_Ioo hr
  let R := |x₀| + 1
  have hR : 0 < R := by positivity
  let C := r * (1 + R) / (1 - r ^ 2) * (√(1 - r ^ 2))⁻¹ * 2
  let α := r * R / (1 - r ^ 2) + 1
  have h_eq : (fun x => ou1D f r x) =
      fun x => ∫ y, mehlerKernel r x y * f y ∂gaussianReal 0 1 :=
    funext fun x => ou1D_eq_integral_mehlerKernel hf hr x
  rw [h_eq, ou1D_dx_eq_integral_mehler hf hr x₀]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (x₀ - 1) (x₀ + 1)) (Ioo_mem_nhds (by linarith) (by linarith))
    (F := fun x y => mehlerKernel r x y * f y)
    (F' := fun x y => mehlerDxFactor r x y * mehlerKernel r x y * f y)
    (bound := fun y => C * rexp (α * |y|))
    (.of_forall fun x => (by unfold mehlerKernel; fun_prop : Measurable fun y =>
      mehlerKernel r x y * f y).aestronglyMeasurable)
    (integrable_ou1D_bound hf hf01 hr x₀)
    (by unfold mehlerDxFactor mehlerKernel; fun_prop : Measurable fun y =>
      mehlerDxFactor r x₀ y * mehlerKernel r x₀ y * f y).aestronglyMeasurable
    (ae_of_all _ fun y x hx => ?_)
    ((integrable_exp_abs_mul_gaussianReal α).const_mul C)
    (ae_of_all _ fun y x _ => (hasDerivAt_mehlerKernel_x hr x y).mul_const (f y))).2
  have hxR : |x| ≤ R := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, le_abs_self x₀, neg_le_abs x₀]
  have hK := mehlerKernel_le hr0.le le_rfl hr.2 hxR (y := y)
  have hfac : |mehlerDxFactor r x y| ≤ r * (1 + R) / (1 - r ^ 2) * (1 + y ^ 2) := by
    unfold mehlerDxFactor
    rw [abs_div, abs_mul, abs_of_pos hr0, abs_of_pos hv]
    have hyx : |y - r * x| ≤ (1 + R) * (1 + y ^ 2) := by
      have h1 : |y - r * x| ≤ |y| + R := by
        calc |y - r * x| ≤ |y| + |r * x| := abs_sub _ _
          _ = |y| + r * |x| := by rw [abs_mul, abs_of_pos hr0]
          _ ≤ |y| + 1 * R := by gcongr; exact hr.2.le
          _ = |y| + R := by ring
      have h2 : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
      nlinarith [sq_nonneg y, abs_nonneg y]
    calc r * |y - r * x| / (1 - r ^ 2)
        ≤ r * ((1 + R) * (1 + y ^ 2)) / (1 - r ^ 2) := by gcongr
      _ = r * (1 + R) / (1 - r ^ 2) * (1 + y ^ 2) := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mehlerKernel_nonneg _ _ _),
    abs_of_nonneg (hf01 y).1]
  calc |mehlerDxFactor r x y| * mehlerKernel r x y * f y
      ≤ |mehlerDxFactor r x y| * mehlerKernel r x y :=
        mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (mehlerKernel_nonneg _ _ _)) (hf01 y).2
    _ ≤ (r * (1 + R) / (1 - r ^ 2) * (1 + y ^ 2)) *
          ((√(1 - r ^ 2))⁻¹ * rexp (r * R / (1 - r ^ 2) * |y|)) :=
        mul_le_mul hfac hK (mehlerKernel_nonneg _ _ _) (by positivity)
    _ ≤ (r * (1 + R) / (1 - r ^ 2) * (2 * rexp |y|)) *
          ((√(1 - r ^ 2))⁻¹ * rexp (r * R / (1 - r ^ 2) * |y|)) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (one_add_sq_le_two_mul_exp_abs y) (by positivity))
          (by positivity)
    _ = C * rexp (α * |y|) := by
        dsimp only [C, α]
        rw [show (r * R / (1 - r ^ 2) + 1) * |y| = |y| + r * R / (1 - r ^ 2) * |y| by ring,
          exp_add]
        ring

/-- Second spatial differentiation of `ou1D f r` under the integral sign. -/
private theorem hasDerivAt_ou1D_xx {f : ℝ → ℝ} (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1)
    {r : ℝ} (hr : r ∈ Ioo 0 1) (x₀ : ℝ) :
    HasDerivAt (fun x => ou1D_dx f r x) (ou1D_dxx f r x₀) x₀ := by
  have hr0 : 0 < r := hr.1
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_mem_Ioo hr
  let R := |x₀| + 1
  have hR : 0 < R := by positivity
  let C := r ^ 2 / (1 - r ^ 2) * (2 * (1 + R ^ 2) / (1 - r ^ 2) + 1) * (√(1 - r ^ 2))⁻¹ * 2
  let α := r * R / (1 - r ^ 2) + 1
  have h_eq : (fun x => ou1D_dx f r x) =
      fun x => ∫ y, mehlerDxFactor r x y * mehlerKernel r x y * f y ∂gaussianReal 0 1 :=
    funext fun x => ou1D_dx_eq_integral_mehler hf hr x
  rw [h_eq, ou1D_dxx_eq_integral_mehler hf hr x₀]
  have hint0 : Integrable (fun y => mehlerDxFactor r x₀ y * mehlerKernel r x₀ y * f y)
      (gaussianReal 0 1) := by
    refine ((integrable_exp_abs_mul_gaussianReal (r * |x₀| / (1 - r ^ 2) + 1)).const_mul
      (r * (1 + |x₀|) / (1 - r ^ 2) * (√(1 - r ^ 2))⁻¹ * 2)).mono'
      (by unfold mehlerDxFactor mehlerKernel; fun_prop : Measurable fun y =>
        mehlerDxFactor r x₀ y * mehlerKernel r x₀ y * f y).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    have hK := mehlerKernel_le hr0.le le_rfl hr.2 le_rfl (x := x₀) (y := y)
    have hfac : |mehlerDxFactor r x₀ y| ≤ r * (1 + |x₀|) / (1 - r ^ 2) * (1 + y ^ 2) := by
      unfold mehlerDxFactor
      rw [abs_div, abs_mul, abs_of_pos hr0, abs_of_pos hv]
      have hyx : |y - r * x₀| ≤ (1 + |x₀|) * (1 + y ^ 2) := by
        have h1 : |y - r * x₀| ≤ |y| + |x₀| := by
          calc |y - r * x₀| ≤ |y| + |r * x₀| := abs_sub _ _
            _ = |y| + r * |x₀| := by rw [abs_mul, abs_of_pos hr0]
            _ ≤ |y| + 1 * |x₀| := by gcongr; exact hr.2.le
            _ = |y| + |x₀| := by ring
        have h2 : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
        nlinarith [sq_nonneg y, abs_nonneg y, abs_nonneg x₀]
      calc r * |y - r * x₀| / (1 - r ^ 2)
          ≤ r * ((1 + |x₀|) * (1 + y ^ 2)) / (1 - r ^ 2) := by gcongr
        _ = r * (1 + |x₀|) / (1 - r ^ 2) * (1 + y ^ 2) := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mehlerKernel_nonneg _ _ _),
      abs_of_nonneg (hf01 y).1]
    calc |mehlerDxFactor r x₀ y| * mehlerKernel r x₀ y * f y
        ≤ |mehlerDxFactor r x₀ y| * mehlerKernel r x₀ y :=
          mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (mehlerKernel_nonneg _ _ _))
            (hf01 y).2
      _ ≤ (r * (1 + |x₀|) / (1 - r ^ 2) * (1 + y ^ 2)) *
            ((√(1 - r ^ 2))⁻¹ * rexp (r * |x₀| / (1 - r ^ 2) * |y|)) :=
          mul_le_mul hfac hK (mehlerKernel_nonneg _ _ _) (by positivity)
      _ ≤ (r * (1 + |x₀|) / (1 - r ^ 2) * (2 * rexp |y|)) *
            ((√(1 - r ^ 2))⁻¹ * rexp (r * |x₀| / (1 - r ^ 2) * |y|)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (one_add_sq_le_two_mul_exp_abs y) (by positivity))
            (by positivity)
      _ = _ := by
          rw [show (r * |x₀| / (1 - r ^ 2) + 1) * |y| = |y| + r * |x₀| / (1 - r ^ 2) * |y| by ring,
            exp_add]
          ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (x₀ - 1) (x₀ + 1)) (Ioo_mem_nhds (by linarith) (by linarith))
    (F := fun x y => mehlerDxFactor r x y * mehlerKernel r x y * f y)
    (F' := fun x y => mehlerDxxFactor r x y * mehlerKernel r x y * f y)
    (bound := fun y => C * rexp (α * |y|))
    (.of_forall fun x => (by unfold mehlerDxFactor mehlerKernel; fun_prop : Measurable fun y =>
      mehlerDxFactor r x y * mehlerKernel r x y * f y).aestronglyMeasurable)
    hint0
    (by unfold mehlerDxxFactor mehlerKernel; fun_prop : Measurable fun y =>
      mehlerDxxFactor r x₀ y * mehlerKernel r x₀ y * f y).aestronglyMeasurable
    (ae_of_all _ fun y x hx => ?_)
    ((integrable_exp_abs_mul_gaussianReal α).const_mul C)
    (ae_of_all _ fun y x _ => (hasDerivAt_mehlerKernel_xx hr x y).mul_const (f y))).2
  have hxR : |x| ≤ R := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, le_abs_self x₀, neg_le_abs x₀]
  have hK := mehlerKernel_le hr0.le le_rfl hr.2 hxR (y := y)
  have hfac : |mehlerDxxFactor r x y| ≤
      r ^ 2 / (1 - r ^ 2) * (2 * (1 + R ^ 2) / (1 - r ^ 2) + 1) * (1 + y ^ 2) := by
    unfold mehlerDxxFactor
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 2 / (1 - r ^ 2))]
    have hsq : (y - r * x) ^ 2 ≤ 2 * (1 + R ^ 2) * (1 + y ^ 2) := by
      have hx2 : x ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs x]; nlinarith [abs_nonneg x, hxR]
      have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      have h1 : (y - r * x) ^ 2 ≤ 2 * y ^ 2 + 2 * r ^ 2 * x ^ 2 := by
        nlinarith [sq_nonneg (y + r * x)]
      have h2 : r ^ 2 * x ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg x]
      nlinarith [sq_nonneg y, sq_nonneg R]
    have hsub : |(y - r * x) ^ 2 / (1 - r ^ 2) - 1| ≤
        (2 * (1 + R ^ 2) / (1 - r ^ 2) + 1) * (1 + y ^ 2) := by
      have h1 : |(y - r * x) ^ 2 / (1 - r ^ 2) - 1| ≤ (y - r * x) ^ 2 / (1 - r ^ 2) + 1 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_one]
      have h2 : (y - r * x) ^ 2 / (1 - r ^ 2) ≤ 2 * (1 + R ^ 2) / (1 - r ^ 2) * (1 + y ^ 2) := by
        calc (y - r * x) ^ 2 / (1 - r ^ 2)
            ≤ (2 * (1 + R ^ 2) * (1 + y ^ 2)) / (1 - r ^ 2) :=
              div_le_div_of_nonneg_right hsq hv.le
          _ = 2 * (1 + R ^ 2) / (1 - r ^ 2) * (1 + y ^ 2) := by ring
      nlinarith [sq_nonneg y]
    calc r ^ 2 / (1 - r ^ 2) * |(y - r * x) ^ 2 / (1 - r ^ 2) - 1|
        ≤ r ^ 2 / (1 - r ^ 2) * ((2 * (1 + R ^ 2) / (1 - r ^ 2) + 1) * (1 + y ^ 2)) := by gcongr
      _ = _ := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mehlerKernel_nonneg _ _ _),
    abs_of_nonneg (hf01 y).1]
  calc |mehlerDxxFactor r x y| * mehlerKernel r x y * f y
      ≤ |mehlerDxxFactor r x y| * mehlerKernel r x y :=
        mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (mehlerKernel_nonneg _ _ _)) (hf01 y).2
    _ ≤ (r ^ 2 / (1 - r ^ 2) * (2 * (1 + R ^ 2) / (1 - r ^ 2) + 1) * (1 + y ^ 2)) *
          ((√(1 - r ^ 2))⁻¹ * rexp (r * R / (1 - r ^ 2) * |y|)) :=
        mul_le_mul hfac hK (mehlerKernel_nonneg _ _ _) (by positivity)
    _ ≤ (r ^ 2 / (1 - r ^ 2) * (2 * (1 + R ^ 2) / (1 - r ^ 2) + 1) * (2 * rexp |y|)) *
          ((√(1 - r ^ 2))⁻¹ * rexp (r * R / (1 - r ^ 2) * |y|)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (one_add_sq_le_two_mul_exp_abs y) (by positivity))
          (by positivity)
    _ = C * rexp (α * |y|) := by
        dsimp only [C, α]
        rw [show (r * R / (1 - r ^ 2) + 1) * |y| = |y| + r * R / (1 - r ^ 2) * |y| by ring,
          exp_add]
        ring

/-- Differentiation of `r ↦ ou1D f r x` under the integral sign on `(0, 1)`. -/
private theorem hasDerivAt_ou1D_r {f : ℝ → ℝ} (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 1) (x : ℝ) :
    HasDerivAt (fun r => ou1D f r x) (ou1D_dr f r₀ x) r₀ := by
  let a := r₀ / 2
  let b := (r₀ + 1) / 2
  have ha0 : 0 < a := by dsimp only [a]; linarith [hr₀.1]
  have har₀ : a < r₀ := by dsimp only [a]; linarith [hr₀.1]
  have hr₀b : r₀ < b := by dsimp only [b]; linarith [hr₀.2]
  have hb1 : b < 1 := by dsimp only [b]; linarith [hr₀.2]
  have hb0 : 0 < b := ha0.trans (har₀.trans hr₀b)
  have hvb : 0 < 1 - b ^ 2 := by nlinarith
  let M := b / (1 - b ^ 2) + (2 * (1 + |x|) + b * (1 + x ^ 2)) / (1 - b ^ 2) ^ 2
  have hM0 : 0 ≤ M := by dsimp only [M]; positivity
  let C := M * (√(1 - b ^ 2))⁻¹ * 2
  let α := b * |x| / (1 - b ^ 2) + 1
  have hs_mem : Ioo a b ∈ 𝓝 r₀ := Ioo_mem_nhds har₀ hr₀b
  have h_ev : (fun r => ou1D f r x) =ᶠ[𝓝 r₀]
      fun r => ∫ y, mehlerKernel r x y * f y ∂gaussianReal 0 1 := by
    filter_upwards [hs_mem] with r hr
    exact ou1D_eq_integral_mehlerKernel hf ⟨ha0.trans hr.1, hr.2.trans hb1⟩ x
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_ev
  rw [ou1D_dr_eq_integral_mehler_of_Icc hf hf01 hr₀ x]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo a b) hs_mem
    (F := fun r y => mehlerKernel r x y * f y)
    (F' := fun r y => mehlerDrFactor r x y * mehlerKernel r x y * f y)
    (bound := fun y => C * rexp (α * |y|))
    (.of_forall fun r => (by unfold mehlerKernel; fun_prop : Measurable fun y =>
      mehlerKernel r x y * f y).aestronglyMeasurable)
    (integrable_ou1D_bound hf hf01 hr₀ x)
    (by unfold mehlerDrFactor mehlerKernel; fun_prop : Measurable fun y =>
      mehlerDrFactor r₀ x y * mehlerKernel r₀ x y * f y).aestronglyMeasurable
    (ae_of_all _ fun y r hr => ?_)
    ((integrable_exp_abs_mul_gaussianReal α).const_mul C)
    (ae_of_all _ fun y r hr =>
      (hasDerivAt_mehlerKernel_r ⟨ha0.trans hr.1, hr.2.trans hb1⟩ x y).mul_const (f y))).2
  have hrIoo : r ∈ Ioo 0 1 := ⟨ha0.trans hr.1, hr.2.trans hb1⟩
  have hr0 : 0 < r := hrIoo.1
  have hvr : 1 - b ^ 2 ≤ 1 - r ^ 2 := by nlinarith [hrIoo.1, hr.2]
  have hvr0 : 0 < 1 - r ^ 2 := hvb.trans_le hvr
  have hK := mehlerKernel_le hr0.le hr.2.le hb1 le_rfl (x := x) (y := y)
  have hfac : |mehlerDrFactor r x y| ≤ M * (1 + y ^ 2) := by
    unfold mehlerDrFactor
    have h1 : |r / (1 - r ^ 2)| ≤ b / (1 - b ^ 2) := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div₀ hb0.le hr.2.le hvb hvr
    have h2 : |x * y * (1 + r ^ 2) - r * (x ^ 2 + y ^ 2)| ≤
        (2 * (1 + |x|) + b * (1 + x ^ 2)) * (1 + y ^ 2) := by
      have hxy : |x * y * (1 + r ^ 2)| ≤ 2 * (1 + |x|) * (1 + y ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 + r ^ 2)]
        have hy1 : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
        have hr2 : 1 + r ^ 2 ≤ 2 := by nlinarith [hrIoo.1, hrIoo.2]
        have hstep1 : |x| * |y| * (1 + r ^ 2) ≤ |x| * (1 + y ^ 2) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hy1 (abs_nonneg x)) hr2
            (by positivity) (by positivity)
        nlinarith [sq_nonneg y]
      have hsq : |r * (x ^ 2 + y ^ 2)| ≤ b * (1 + x ^ 2) * (1 + y ^ 2) := by
        rw [abs_mul, abs_of_pos hr0, abs_of_nonneg (by positivity)]
        have hsum : x ^ 2 + y ^ 2 ≤ (1 + x ^ 2) * (1 + y ^ 2) := by
          nlinarith [sq_nonneg x, sq_nonneg y]
        calc r * (x ^ 2 + y ^ 2) ≤ b * ((1 + x ^ 2) * (1 + y ^ 2)) :=
              mul_le_mul hr.2.le hsum (by positivity) hb0.le
          _ = b * (1 + x ^ 2) * (1 + y ^ 2) := by ring
      exact (abs_sub _ _).trans (by linarith)
    have h3 : |(x * y * (1 + r ^ 2) - r * (x ^ 2 + y ^ 2)) / (1 - r ^ 2) ^ 2| ≤
        (2 * (1 + |x|) + b * (1 + x ^ 2)) / (1 - b ^ 2) ^ 2 * (1 + y ^ 2) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (1 - r ^ 2) ^ 2)]
      calc |x * y * (1 + r ^ 2) - r * (x ^ 2 + y ^ 2)| / (1 - r ^ 2) ^ 2
          ≤ ((2 * (1 + |x|) + b * (1 + x ^ 2)) * (1 + y ^ 2)) / (1 - b ^ 2) ^ 2 :=
            div_le_div₀ (by positivity) h2 (by positivity) (by nlinarith)
        _ = _ := by ring
    calc |r / (1 - r ^ 2) + (x * y * (1 + r ^ 2) - r * (x ^ 2 + y ^ 2)) / (1 - r ^ 2) ^ 2|
        ≤ |r / (1 - r ^ 2)| + |(x * y * (1 + r ^ 2) - r * (x ^ 2 + y ^ 2)) / (1 - r ^ 2) ^ 2| :=
          abs_add_le _ _
      _ ≤ b / (1 - b ^ 2) * (1 + y ^ 2) +
            (2 * (1 + |x|) + b * (1 + x ^ 2)) / (1 - b ^ 2) ^ 2 * (1 + y ^ 2) := by
          have : b / (1 - b ^ 2) ≤ b / (1 - b ^ 2) * (1 + y ^ 2) := by
            nlinarith [sq_nonneg y, div_nonneg hb0.le hvb.le]
          linarith
      _ = M * (1 + y ^ 2) := by dsimp only [M]; ring
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mehlerKernel_nonneg _ _ _),
    abs_of_nonneg (hf01 y).1]
  calc |mehlerDrFactor r x y| * mehlerKernel r x y * f y
      ≤ |mehlerDrFactor r x y| * mehlerKernel r x y :=
        mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (mehlerKernel_nonneg _ _ _)) (hf01 y).2
    _ ≤ (M * (1 + y ^ 2)) * ((√(1 - b ^ 2))⁻¹ * rexp (b * |x| / (1 - b ^ 2) * |y|)) :=
        mul_le_mul hfac hK (mehlerKernel_nonneg _ _ _) (by positivity)
    _ ≤ (M * (2 * rexp |y|)) * ((√(1 - b ^ 2))⁻¹ * rexp (b * |x| / (1 - b ^ 2) * |y|)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (one_add_sq_le_two_mul_exp_abs y) hM0)
          (by positivity)
    _ = C * rexp (α * |y|) := by
        dsimp only [C, α]
        rw [show (b * |x| / (1 - b ^ 2) + 1) * |y| = |y| + b * |x| / (1 - b ^ 2) * |y| by ring,
          exp_add]
        ring

/-! ### Measurability, bounds, and bivariate Gaussian integration by parts -/

private theorem integrable_abs_fst_correlatedGaussian (ρ : ℝ) :
    Integrable (fun p : ℝ × ℝ => |p.1|) (correlatedGaussian ρ) := by
  have h1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
  have hmp : MeasurePreserving Prod.fst (correlatedGaussian ρ) (gaussianReal 0 1) :=
    ⟨measurable_fst, correlatedGaussian_map_fst ρ⟩
  exact hmp.integrable_comp_of_integrable h1

private theorem integrable_abs_snd_correlatedGaussian {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Integrable (fun p : ℝ × ℝ => |p.2|) (correlatedGaussian ρ) := by
  have h1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
  have hmp : MeasurePreserving Prod.snd (correlatedGaussian ρ) (gaussianReal 0 1) :=
    ⟨measurable_snd, correlatedGaussian_map_snd hρ⟩
  exact hmp.integrable_comp_of_integrable h1

private theorem measurable_ou1D {f : ℝ → ℝ} (hf : Measurable f) (r : ℝ) :
    Measurable (ou1D f r) :=
  (hf.comp (by fun_prop : Measurable fun p : ℝ × ℝ => r * p.1 + √(1 - r ^ 2) * p.2)
    |>.stronglyMeasurable.integral_prod_right').measurable

private theorem measurable_ou1D_dx {f : ℝ → ℝ} (hf : Measurable f) (r : ℝ) :
    Measurable (ou1D_dx f r) := by
  unfold ou1D_dx
  refine measurable_const.mul ?_
  exact ((measurable_snd.mul (hf.comp
    (by fun_prop : Measurable fun p : ℝ × ℝ => r * p.1 + √(1 - r ^ 2) * p.2))).stronglyMeasurable
    |>.integral_prod_right').measurable

private theorem measurable_ou1D_dxx {f : ℝ → ℝ} (hf : Measurable f) (r : ℝ) :
    Measurable (ou1D_dxx f r) := by
  unfold ou1D_dxx
  refine measurable_const.mul ?_
  exact (((measurable_snd.pow_const 2 |>.sub measurable_const).mul (hf.comp
    (by fun_prop : Measurable fun p : ℝ × ℝ => r * p.1 + √(1 - r ^ 2) * p.2))).stronglyMeasurable
    |>.integral_prod_right').measurable

private theorem measurable_ou1D_dr {f : ℝ → ℝ} (hf : Measurable f) (r : ℝ) :
    Measurable (ou1D_dr f r) := by
  unfold ou1D_dr
  refine (measurable_id.div_const _ |>.mul ?_).sub (measurable_const.mul ?_)
  · exact ((measurable_snd.mul (hf.comp
      (by fun_prop : Measurable fun p : ℝ × ℝ => r * p.1 + √(1 - r ^ 2) * p.2))).stronglyMeasurable
      |>.integral_prod_right').measurable
  · exact (((measurable_snd.pow_const 2 |>.sub measurable_const).mul (hf.comp
      (by fun_prop : Measurable fun p : ℝ × ℝ => r * p.1 + √(1 - r ^ 2) * p.2))).stronglyMeasurable
      |>.integral_prod_right').measurable

/-- Continuity of `p ↦ gaussianQuantile (u p.1)` when `u` is continuous with values in `(0, 1)`. -/
private theorem continuous_gaussianQuantile_comp {X : Type*} [TopologicalSpace X] {u : X → ℝ}
    (hu : Continuous u) (hu01 : ∀ x, u x ∈ Ioo 0 1) :
    Continuous fun x => gaussianQuantile (u x) :=
  continuous_iff_continuousAt.2 fun x =>
    (continuousAt_gaussianQuantile (hu01 x)).comp hu.continuousAt

/-- Measurability of the first and second partial derivatives of `Λ_ρ` composed with continuous
`(0, 1)`-valued functions. -/
private theorem measurable_quadrant_derivs {ρ : ℝ} (hρ : |ρ| < 1) {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (hu01 : ∀ x, u x ∈ Ioo 0 1) (hv01 : ∀ x, v x ∈ Ioo 0 1) :
    Measurable (fun p : ℝ × ℝ => deriv (fun α => gaussianQuadrant ρ α (v p.2)) (u p.1)) ∧
    Measurable (fun p : ℝ × ℝ => deriv (fun β => gaussianQuadrant ρ (u p.1) β) (v p.2)) ∧
    Measurable (fun p : ℝ × ℝ =>
      deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (v p.2)) α) (u p.1)) ∧
    Measurable (fun p : ℝ × ℝ =>
      deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (u p.1)) (v p.2)) ∧
    Measurable (fun p : ℝ × ℝ =>
      deriv (fun β => deriv (fun β => gaussianQuadrant ρ (u p.1) β) β) (v p.2)) ∧
    Measurable (fun p : ℝ × ℝ =>
      deriv (fun α => deriv (fun β => gaussianQuadrant ρ α β) (v p.2)) (u p.1)) := by
  have hQ1 : Continuous fun p : ℝ × ℝ => gaussianQuantile (u p.1) :=
    continuous_gaussianQuantile_comp (hu.comp continuous_fst) fun p => hu01 p.1
  have hQ2 : Continuous fun p : ℝ × ℝ => gaussianQuantile (v p.2) :=
    continuous_gaussianQuantile_comp (hv.comp continuous_snd) fun p => hv01 p.2
  have hΦ := continuous_cdf_gaussianReal 0 one_ne_zero
  have hφ := continuous_gaussianPDFReal 0 1
  have hφ_ne (q : ℝ) : φ q ≠ 0 := (gaussianPDFReal_pos 0 1 q one_ne_zero).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (fun p : ℝ × ℝ => deriv (fun α => gaussianQuadrant ρ α (v p.2)) (u p.1)) =
        fun p => Φ ((gaussianQuantile (v p.2) - ρ * gaussianQuantile (u p.1)) / √(1 - ρ ^ 2))
        from funext fun p => deriv_gaussianQuadrant_left hρ (hu01 p.1) (hv01 p.2)]
    exact (hΦ.comp ((hQ2.sub (continuous_const.mul hQ1)).div_const _)).measurable
  · rw [show (fun p : ℝ × ℝ => deriv (fun β => gaussianQuadrant ρ (u p.1) β) (v p.2)) =
        fun p => Φ ((gaussianQuantile (u p.1) - ρ * gaussianQuantile (v p.2)) / √(1 - ρ ^ 2))
        from funext fun p => deriv_gaussianQuadrant_right hρ (hu01 p.1) (hv01 p.2)]
    exact (hΦ.comp ((hQ1.sub (continuous_const.mul hQ2)).div_const _)).measurable
  · rw [show (fun p : ℝ × ℝ =>
          deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (v p.2)) α) (u p.1)) =
        fun p => -(ρ / √(1 - ρ ^ 2)) * (φ (gaussianQuantile (u p.1)))⁻¹ *
          φ ((gaussianQuantile (v p.2) - ρ * gaussianQuantile (u p.1)) / √(1 - ρ ^ 2))
        from funext fun p =>
          (hasDerivAt_gaussianQuadrant_left_left hρ (hu01 p.1) (hv01 p.2)).deriv]
    exact ((continuous_const.mul ((hφ.comp hQ1).inv₀ fun p => hφ_ne _)).mul
      (hφ.comp ((hQ2.sub (continuous_const.mul hQ1)).div_const _))).measurable
  · rw [show (fun p : ℝ × ℝ =>
          deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (u p.1)) (v p.2)) =
        fun p => (√(1 - ρ ^ 2))⁻¹ * (φ (gaussianQuantile (v p.2)))⁻¹ *
          φ ((gaussianQuantile (v p.2) - ρ * gaussianQuantile (u p.1)) / √(1 - ρ ^ 2))
        from funext fun p =>
          (hasDerivAt_gaussianQuadrant_left_right hρ (hu01 p.1) (hv01 p.2)).deriv]
    exact ((continuous_const.mul ((hφ.comp hQ2).inv₀ fun p => hφ_ne _)).mul
      (hφ.comp ((hQ2.sub (continuous_const.mul hQ1)).div_const _))).measurable
  · rw [show (fun p : ℝ × ℝ =>
          deriv (fun β => deriv (fun β => gaussianQuadrant ρ (u p.1) β) β) (v p.2)) =
        fun p => -(ρ / √(1 - ρ ^ 2)) * (φ (gaussianQuantile (v p.2)))⁻¹ *
          φ ((gaussianQuantile (u p.1) - ρ * gaussianQuantile (v p.2)) / √(1 - ρ ^ 2))
        from funext fun p =>
          (hasDerivAt_gaussianQuadrant_right_right hρ (hu01 p.1) (hv01 p.2)).deriv]
    exact ((continuous_const.mul ((hφ.comp hQ2).inv₀ fun p => hφ_ne _)).mul
      (hφ.comp ((hQ1.sub (continuous_const.mul hQ2)).div_const _))).measurable
  · rw [show (fun p : ℝ × ℝ =>
          deriv (fun α => deriv (fun β => gaussianQuadrant ρ α β) (v p.2)) (u p.1)) =
        fun p => (√(1 - ρ ^ 2))⁻¹ * (φ (gaussianQuantile (u p.1)))⁻¹ *
          φ ((gaussianQuantile (u p.1) - ρ * gaussianQuantile (v p.2)) / √(1 - ρ ^ 2))
        from funext fun p =>
          (hasDerivAt_gaussianQuadrant_right_left hρ (hu01 p.1) (hv01 p.2)).deriv]
    exact ((continuous_const.mul ((hφ.comp hQ1).inv₀ fun p => hφ_ne _)).mul
      (hφ.comp ((hQ1.sub (continuous_const.mul hQ2)).div_const _))).measurable

/-- Uniform bound on the second partial derivatives of `Λ_ρ` over `[δ, 1 - δ]²`. -/
private theorem exists_bound_second_derivs_gaussianQuadrant {ρ : ℝ} (hρ : |ρ| < 1) {δ : ℝ}
    (hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ α ∈ Icc δ (1 - δ), ∀ β ∈ Icc δ (1 - δ),
      |deriv (fun α => deriv (fun α => gaussianQuadrant ρ α β) α) α| ≤ M ∧
      |deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) α) β| ≤ M := by
  let K : Set (ℝ × ℝ) := Icc δ (1 - δ) ×ˢ Icc δ (1 - δ)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ Ioo 0 1 ×ˢ Ioo 0 1 := fun p hp =>
    ⟨⟨hδ0.trans_le hp.1.1, hp.1.2.trans_lt (by linarith)⟩,
      ⟨hδ0.trans_le hp.2.1, hp.2.2.trans_lt (by linarith)⟩⟩
  let d11 : ℝ × ℝ → ℝ := fun p =>
    -(ρ / √(1 - ρ ^ 2)) * (φ (gaussianQuantile p.1))⁻¹ *
      φ ((gaussianQuantile p.2 - ρ * gaussianQuantile p.1) / √(1 - ρ ^ 2))
  let d12 : ℝ × ℝ → ℝ := fun p =>
    (√(1 - ρ ^ 2))⁻¹ * (φ (gaussianQuantile p.2))⁻¹ *
      φ ((gaussianQuantile p.2 - ρ * gaussianQuantile p.1) / √(1 - ρ ^ 2))
  have hcQ1 : ContinuousOn (fun p : ℝ × ℝ => gaussianQuantile p.1) K :=
    fun p hp => (continuousAt_gaussianQuantile (hsub hp).1).comp_continuousWithinAt
      continuous_fst.continuousWithinAt
  have hcQ2 : ContinuousOn (fun p : ℝ × ℝ => gaussianQuantile p.2) K :=
    fun p hp => (continuousAt_gaussianQuantile (hsub hp).2).comp_continuousWithinAt
      continuous_snd.continuousWithinAt
  have hc11 : ContinuousOn d11 K :=
    (continuousOn_const.mul ((continuous_gaussianPDFReal 0 1).comp_continuousOn hcQ1 |>.inv₀
      fun p _ => (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne')).mul
      ((continuous_gaussianPDFReal 0 1).comp_continuousOn
        ((hcQ2.sub (continuousOn_const.mul hcQ1)).div_const _))
  have hc12 : ContinuousOn d12 K :=
    (continuousOn_const.mul ((continuous_gaussianPDFReal 0 1).comp_continuousOn hcQ2 |>.inv₀
      fun p _ => (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne')).mul
      ((continuous_gaussianPDFReal 0 1).comp_continuousOn
        ((hcQ2.sub (continuousOn_const.mul hcQ1)).div_const _))
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hc11
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn hc12
  refine ⟨max 0 (max M1 M2), le_max_left _ _, fun α hα β hβ => ?_⟩
  have hα' : α ∈ Ioo 0 1 := ⟨hδ0.trans_le hα.1, hα.2.trans_lt (by linarith)⟩
  have hβ' : β ∈ Ioo 0 1 := ⟨hδ0.trans_le hβ.1, hβ.2.trans_lt (by linarith)⟩
  constructor
  · rw [(hasDerivAt_gaussianQuadrant_left_left hρ hα' hβ').deriv]
    exact (hM1 (α, β) ⟨hα, hβ⟩).trans ((le_max_left M1 M2).trans (le_max_right 0 _))
  · rw [(hasDerivAt_gaussianQuadrant_left_right hρ hα' hβ').deriv]
    exact (hM2 (α, β) ⟨hα, hβ⟩).trans ((le_max_right M1 M2).trans (le_max_right 0 _))

/-- Bivariate Gaussian integration by parts in the first coordinate. -/
private theorem integral_ibp_first {ρ : ℝ} (hρ : |ρ| < 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfδ : ∀ y, f y ∈ Icc δ (1 - δ)) (hgδ : ∀ y, g y ∈ Icc δ (1 - δ))
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ∫ p, deriv (fun α => gaussianQuadrant ρ α (ou1D g r p.2)) (ou1D f r p.1) *
        (p.1 * ou1D_dx f r p.1 - ou1D_dxx f r p.1) ∂correlatedGaussian ρ =
      ∫ p, (deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (ou1D g r p.2)) α)
          (ou1D f r p.1) * ou1D_dx f r p.1 ^ 2 +
        ρ * deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (ou1D f r p.1))
          (ou1D g r p.2) * ou1D_dx f r p.1 * ou1D_dx g r p.2) ∂correlatedGaussian ρ := by
  have hr0 : 0 < r := hr.1
  have hv : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_mem_Ioo hr
  have hf01 : ∀ y, f y ∈ Icc 0 1 := fun y => ⟨hδ0.le.trans (hfδ y).1, (hfδ y).2.trans (by linarith)⟩
  have hg01 : ∀ y, g y ∈ Icc 0 1 := fun y => ⟨hδ0.le.trans (hgδ y).1, (hgδ y).2.trans (by linarith)⟩
  let u := ou1D f r
  let u' := ou1D_dx f r
  let u'' := ou1D_dxx f r
  let v := ou1D g r
  let v' := ou1D_dx g r
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_ou1D_x hf hf01 hr x).continuousAt
  have hcv : Continuous v := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_ou1D_x hg hg01 hr x).continuousAt
  have huδ (x : ℝ) : u x ∈ Icc δ (1 - δ) := ou1D_mem_Icc hf hfδ r x
  have hvδ (x : ℝ) : v x ∈ Icc δ (1 - δ) := ou1D_mem_Icc hg hgδ r x
  have huIoo (x : ℝ) : u x ∈ Ioo 0 1 :=
    ⟨hδ0.trans_le (huδ x).1, (huδ x).2.trans_lt (by linarith)⟩
  have hvIoo (x : ℝ) : v x ∈ Ioo 0 1 :=
    ⟨hδ0.trans_le (hvδ x).1, (hvδ x).2.trans_lt (by linarith)⟩
  obtain ⟨hmL1, _, hmL11, hmL12, _, _⟩ := measurable_quadrant_derivs hρ hcu hcv huIoo hvIoo
  obtain ⟨M, hM0, hM⟩ := exists_bound_second_derivs_gaussianQuadrant hρ hδ0 hδ1
  let B1 := r / √(1 - r ^ 2) * ∫ w, |w| ∂gaussianReal 0 1
  let B2 := r ^ 2 / (1 - r ^ 2) * ∫ w, |w ^ 2 - 1| ∂gaussianReal 0 1
  have hB1 : 0 ≤ B1 := mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
  have hB2 : 0 ≤ B2 := mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
  have hu'b (x : ℝ) : |u' x| ≤ B1 := abs_ou1D_dx_le hf01 hr x
  have hv'b (x : ℝ) : |v' x| ≤ B1 := abs_ou1D_dx_le hg01 hr x
  have hu''b (x : ℝ) : |u'' x| ≤ B2 := abs_ou1D_dxx_le hf01 hr x
  have hL1 (α β : ℝ) (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) :
      |deriv (fun α => gaussianQuadrant ρ α β) α| ≤ 1 := by
    rw [deriv_gaussianQuadrant_left hρ hα hβ, abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  have hmu' : Measurable u' := measurable_ou1D_dx hf r
  have hmv' : Measurable v' := measurable_ou1D_dx hg r
  have hmu'' : Measurable u'' := measurable_ou1D_dxx hf r
  let φ_map : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, ρ * q.1 + √(1 - ρ ^ 2) * q.2)
  have hφ : Measurable φ_map := by unfold φ_map; fun_prop
  have hLHS_int : Integrable (fun p : ℝ × ℝ =>
      deriv (fun α => gaussianQuadrant ρ α (v p.2)) (u p.1) * (p.1 * u' p.1 - u'' p.1))
      (correlatedGaussian ρ) := by
    refine (((integrable_abs_fst_correlatedGaussian ρ).const_mul B1).add
      (integrable_const B2)).mono'
      (hmL1.mul ((measurable_fst.mul (hmu'.comp measurable_fst)).sub
        (hmu''.comp measurable_fst))).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    have h2 : |p.1 * u' p.1 - u'' p.1| ≤ B1 * |p.1| + B2 := by
      refine (abs_sub _ _).trans (add_le_add ?_ (hu''b p.1))
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hu'b p.1) (abs_nonneg _)
    exact (mul_le_of_le_one_left (abs_nonneg _) (hL1 _ _ (huIoo p.1) (hvIoo p.2))).trans h2
  have hRHS_int : Integrable (fun p : ℝ × ℝ =>
      deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (v p.2)) α) (u p.1) * u' p.1 ^ 2 +
        ρ * deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (u p.1)) (v p.2) *
          u' p.1 * v' p.2)
      (correlatedGaussian ρ) := by
    refine (integrable_const (M * B1 ^ 2 + |ρ| * M * B1 * B1)).mono'
      ((hmL11.mul ((hmu'.comp measurable_fst).pow_const 2)).add
        (((measurable_const.mul hmL12).mul (hmu'.comp measurable_fst)).mul
          (hmv'.comp measurable_snd))).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    have h1 := (hM (u p.1) (huδ p.1) (v p.2) (hvδ p.2)).1
    have h2 := (hM (u p.1) (huδ p.1) (v p.2) (hvδ p.2)).2
    have h3 : |u' p.1 ^ 2| ≤ B1 ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hu'b p.1) 2
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul h1 h3 (abs_nonneg _) hM0
    · rw [abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2 (abs_nonneg ρ)) (hu'b p.1)
        (abs_nonneg _) (by positivity)) (hv'b p.2) (abs_nonneg _) (by positivity)
  have hLcomp : Integrable (fun q : ℝ × ℝ =>
      deriv (fun α => gaussianQuadrant ρ α (ou1D g r (φ_map q).2)) (ou1D f r (φ_map q).1) *
        ((φ_map q).1 * ou1D_dx f r (φ_map q).1 - ou1D_dxx f r (φ_map q).1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have hmp : MeasurePreserving φ_map ((gaussianReal 0 1).prod (gaussianReal 0 1))
        (correlatedGaussian ρ) := ⟨hφ, (correlatedGaussian_def ρ).symm⟩
    exact hmp.integrable_comp_of_integrable hLHS_int
  have hRcomp : Integrable (fun q : ℝ × ℝ =>
      deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (ou1D g r (φ_map q).2)) α)
          (ou1D f r (φ_map q).1) * ou1D_dx f r (φ_map q).1 ^ 2 +
        ρ * deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (ou1D f r (φ_map q).1))
          (ou1D g r (φ_map q).2) * ou1D_dx f r (φ_map q).1 * ou1D_dx g r (φ_map q).2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have hmp : MeasurePreserving φ_map ((gaussianReal 0 1).prod (gaussianReal 0 1))
        (correlatedGaussian ρ) := ⟨hφ, (correlatedGaussian_def ρ).symm⟩
    exact hmp.integrable_comp_of_integrable hRHS_int
  rw [correlatedGaussian_def,
    integral_map hφ.aemeasurable
      (by rw [← correlatedGaussian_def]; exact hLHS_int.aestronglyMeasurable),
    integral_map hφ.aemeasurable
      (by rw [← correlatedGaussian_def]; exact hRHS_int.aestronglyMeasurable),
    integral_prod_symm _ hLcomp, integral_prod_symm _ hRcomp]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  let s := √(1 - ρ ^ 2)
  let A : ℝ → ℝ := fun z =>
    deriv (fun α => gaussianQuadrant ρ α (v (ρ * z + s * w))) (u z) * u' z
  let A' : ℝ → ℝ := fun z =>
    (deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (v (ρ * z + s * w))) α) (u z) *
        u' z ^ 2 +
      ρ * deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (u z)) (v (ρ * z + s * w)) *
        u' z * v' (ρ * z + s * w)) +
    deriv (fun α => gaussianQuadrant ρ α (v (ρ * z + s * w))) (u z) * u'' z
  have hA_deriv (z : ℝ) : HasDerivAt A (A' z) z := by
    have hu_d : HasDerivAt u (u' z) z := hasDerivAt_ou1D_x hf hf01 hr z
    have hu'_d : HasDerivAt u' (u'' z) z := hasDerivAt_ou1D_xx hf hf01 hr z
    have hv_d : HasDerivAt (fun z => v (ρ * z + s * w)) (v' (ρ * z + s * w) * ρ) z := by
      have hlin : HasDerivAt (fun z => ρ * z + s * w) ρ z := by
        simpa using ((hasDerivAt_id' z).const_mul ρ).add_const (s * w)
      exact (hasDerivAt_ou1D_x hg hg01 hr _).comp z hlin
    have hL1_d : HasDerivAt
        (fun z => deriv (fun α => gaussianQuadrant ρ α (v (ρ * z + s * w))) (u z))
        (deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (v (ρ * z + s * w))) α) (u z) *
            u' z +
          deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (u z)) (v (ρ * z + s * w)) *
            (v' (ρ * z + s * w) * ρ)) z := by
      have hf1 := hasFDerivAt_deriv_gaussianQuadrant_left hρ (huIoo z) (hvIoo (ρ * z + s * w))
      have hcomp := (hf1.comp z (hu_d.hasFDerivAt.prodMk hv_d.hasFDerivAt)).hasDerivAt
      rw [← (hasDerivAt_gaussianQuadrant_left_left hρ (huIoo z) (hvIoo (ρ * z + s * w))).deriv,
        ← (hasDerivAt_gaussianQuadrant_left_right hρ (huIoo z)
          (hvIoo (ρ * z + s * w))).deriv] at hcomp
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        add_apply, smul_apply, smul_eq_mul, one_mul] using hcomp
    refine (hL1_d.mul hu'_d).congr_deriv ?_
    simp only [A']; ring
  have hA_int : Integrable A (gaussianReal 0 1) := by
    refine (integrable_const B1).mono'
      ((hmL1.comp (measurable_id.prodMk (by fun_prop))).mul hmu').aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hL1 _ _ (huIoo z) (hvIoo _))).trans (hu'b z)
  have hzA_int : Integrable (fun z => (z - 0) * A z) (gaussianReal 0 1) := by
    refine (((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm.const_mul
      B1).mono'
      ((measurable_id.sub measurable_const).mul
        ((hmL1.comp (measurable_id.prodMk (by fun_prop))).mul hmu')).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [sub_zero, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, id_eq, mul_comm B1]
    have hAb : |A z| ≤ B1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hL1 _ _ (huIoo z) (hvIoo _))).trans (hu'b z)
    exact mul_le_mul_of_nonneg_left hAb (abs_nonneg z)
  have hTerm1_int : Integrable (fun z =>
      deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (v (ρ * z + s * w))) α) (u z) *
        u' z ^ 2 +
      ρ * deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (u z)) (v (ρ * z + s * w)) *
        u' z * v' (ρ * z + s * w)) (gaussianReal 0 1) := by
    refine (integrable_const (M * B1 ^ 2 + |ρ| * M * B1 * B1)).mono'
      (((hmL11.comp (measurable_id.prodMk (by fun_prop))).mul (hmu'.pow_const 2)).add
        (((measurable_const.mul (hmL12.comp (measurable_id.prodMk (by fun_prop)))).mul hmu').mul
          (hmv'.comp (by fun_prop)))).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    have h1 := (hM (u z) (huδ z) (v (ρ * z + s * w)) (hvδ _)).1
    have h2 := (hM (u z) (huδ z) (v (ρ * z + s * w)) (hvδ _)).2
    have h3 : |u' z ^ 2| ≤ B1 ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hu'b z) 2
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul h1 h3 (abs_nonneg _) hM0
    · rw [abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2 (abs_nonneg ρ)) (hu'b z)
        (abs_nonneg _) (by positivity)) (hv'b _) (abs_nonneg _) (by positivity)
  have hTerm2_int : Integrable (fun z =>
      deriv (fun α => gaussianQuadrant ρ α (v (ρ * z + s * w))) (u z) * u'' z)
      (gaussianReal 0 1) := by
    refine (integrable_const B2).mono'
      ((hmL1.comp (measurable_id.prodMk (by fun_prop))).mul hmu'').aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hL1 _ _ (huIoo z) (hvIoo _))).trans (hu''b z)
  have hA'_int : Integrable A' (gaussianReal 0 1) := hTerm1_int.add hTerm2_int
  have hStein := integral_sub_mul_gaussianReal (μ := 0) (v := 1) hA_deriv hA_int hzA_int hA'_int
  simp only [sub_zero, NNReal.coe_one, one_mul] at hStein
  have hsplit : ∫ z, A' z ∂gaussianReal 0 1 =
      (∫ z, (deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (v (ρ * z + s * w))) α) (u z) *
          u' z ^ 2 +
        ρ * deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (u z)) (v (ρ * z + s * w)) *
          u' z * v' (ρ * z + s * w)) ∂gaussianReal 0 1) +
      ∫ z, deriv (fun α => gaussianQuadrant ρ α (v (ρ * z + s * w))) (u z) * u'' z
        ∂gaussianReal 0 1 :=
    integral_add hTerm1_int hTerm2_int
  have hsub_eq : ∫ z, deriv (fun α => gaussianQuadrant ρ α (v (ρ * z + s * w))) (u z) *
        (z * u' z - u'' z) ∂gaussianReal 0 1 =
      (∫ z, z * A z ∂gaussianReal 0 1) -
        ∫ z, deriv (fun α => gaussianQuadrant ρ α (v (ρ * z + s * w))) (u z) * u'' z
          ∂gaussianReal 0 1 := by
    have hzA' : Integrable (fun z => z * A z) (gaussianReal 0 1) := by simpa using hzA_int
    rw [← integral_sub hzA' hTerm2_int]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [A]; ring
  dsimp only [φ_map]
  linarith

/-- Symmetric bivariate Gaussian integration by parts in the second coordinate. -/
private theorem integral_ibp_second {ρ : ℝ} (hρ : |ρ| < 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfδ : ∀ y, f y ∈ Icc δ (1 - δ)) (hgδ : ∀ y, g y ∈ Icc δ (1 - δ))
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ∫ p, deriv (fun β => gaussianQuadrant ρ (ou1D f r p.1) β) (ou1D g r p.2) *
        (p.2 * ou1D_dx g r p.2 - ou1D_dxx g r p.2) ∂correlatedGaussian ρ =
      ∫ p, (deriv (fun β => deriv (fun β => gaussianQuadrant ρ (ou1D f r p.1) β) β)
          (ou1D g r p.2) * ou1D_dx g r p.2 ^ 2 +
        ρ * deriv (fun α => deriv (fun β => gaussianQuadrant ρ α β) (ou1D g r p.2))
          (ou1D f r p.1) * ou1D_dx f r p.1 * ou1D_dx g r p.2) ∂correlatedGaussian ρ := by
  have hswap := integral_ibp_first hρ hδ0 hδ1 hg hf hgδ hfδ hr
  have hmp : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))
      (correlatedGaussian ρ) (correlatedGaussian ρ) :=
    ⟨MeasurableEquiv.prodComm.measurable, correlatedGaussian_map_swap hρ.le⟩
  have hcomm_d1 (a b : ℝ) :
      deriv (fun β => gaussianQuadrant ρ a β) b = deriv (fun β => gaussianQuadrant ρ β a) b := by
    congr 1; funext β; exact gaussianQuadrant_comm hρ.le a β
  have hcomm_d2 (a b : ℝ) :
      deriv (fun β => deriv (fun β => gaussianQuadrant ρ a β) β) b =
        deriv (fun β => deriv (fun β => gaussianQuadrant ρ β a) β) b := by
    congr 1; funext β; exact hcomm_d1 a β
  have hcomm_d12 (a b : ℝ) :
      deriv (fun α => deriv (fun β => gaussianQuadrant ρ α β) b) a =
        deriv (fun α => deriv (fun β => gaussianQuadrant ρ β α) b) a := by
    congr 1; funext α; exact hcomm_d1 α b
  have hcomm_eq : ∀ p : ℝ × ℝ, MeasurableEquiv.prodComm p = (p.2, p.1) := fun _ => rfl
  calc ∫ p, deriv (fun β => gaussianQuadrant ρ (ou1D f r p.1) β) (ou1D g r p.2) *
          (p.2 * ou1D_dx g r p.2 - ou1D_dxx g r p.2) ∂correlatedGaussian ρ
      = ∫ p, deriv (fun β => gaussianQuadrant ρ (ou1D f r p.2) β) (ou1D g r p.1) *
          (p.1 * ou1D_dx g r p.1 - ou1D_dxx g r p.1) ∂correlatedGaussian ρ := by
        simpa only [hcomm_eq] using
          (hmp.integral_comp' (g := fun p : ℝ × ℝ =>
            deriv (fun β => gaussianQuadrant ρ (ou1D f r p.1) β) (ou1D g r p.2) *
              (p.2 * ou1D_dx g r p.2 - ou1D_dxx g r p.2))).symm
    _ = ∫ p, deriv (fun α => gaussianQuadrant ρ α (ou1D f r p.2)) (ou1D g r p.1) *
          (p.1 * ou1D_dx g r p.1 - ou1D_dxx g r p.1) ∂correlatedGaussian ρ :=
        integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [hcomm_d1])
    _ = ∫ p, (deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (ou1D f r p.2)) α)
          (ou1D g r p.1) * ou1D_dx g r p.1 ^ 2 +
        ρ * deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (ou1D g r p.1))
          (ou1D f r p.2) * ou1D_dx g r p.1 * ou1D_dx f r p.2) ∂correlatedGaussian ρ := hswap
    _ = ∫ p, (deriv (fun β => deriv (fun β => gaussianQuadrant ρ (ou1D f r p.1) β) β)
          (ou1D g r p.2) * ou1D_dx g r p.2 ^ 2 +
        ρ * deriv (fun α => deriv (fun β => gaussianQuadrant ρ α β) (ou1D g r p.2))
          (ou1D f r p.1) * ou1D_dx f r p.1 * ou1D_dx g r p.2) ∂correlatedGaussian ρ := by
        rw [← hmp.integral_comp' (g := fun p : ℝ × ℝ =>
          deriv (fun β => deriv (fun β => gaussianQuadrant ρ (ou1D f r p.1) β) β)
            (ou1D g r p.2) * ou1D_dx g r p.2 ^ 2 +
          ρ * deriv (fun α => deriv (fun β => gaussianQuadrant ρ α β) (ou1D g r p.2))
            (ou1D f r p.1) * ou1D_dx f r p.1 * ou1D_dx g r p.2)]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [hcomm_eq, hcomm_d2, hcomm_d12]
        ring

/-- The one-dimensional **Ornstein–Uhlenbeck Borell heat-flow functional**
`G(r) = E_{(z, z')}[Λ_ρ(U_r f(z), U_r g(z'))]` along `ρ`-correlated standard Gaussians `(z, z')`,
where `U_r h(x) = E[h(r x + √(1 - r²) W)]` is one-dimensional Gaussian noise smoothing. -/
noncomputable def borellHeatFlow (ρ : ℝ) (f g : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ p, gaussianQuadrant ρ
      (∫ w, f (r * p.1 + √(1 - r ^ 2) * w) ∂gaussianReal 0 1)
      (∫ w, g (r * p.2 + √(1 - r ^ 2) * w) ∂gaussianReal 0 1)
    ∂correlatedGaussian ρ

/-- For `ρ ∈ (0, 1)` and measurable `f, g : ℝ → [δ, 1 - δ]`, the Borell heat-flow functional
`borellHeatFlow ρ f g` has nonpositive derivative at every `r₀ ∈ (0, 1)`. -/
theorem hasDerivAt_borellHeatFlow_nonpos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfδ : ∀ y, f y ∈ Icc δ (1 - δ)) (hgδ : ∀ y, g y ∈ Icc δ (1 - δ)) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo 0 1) :
    ∃ D : ℝ, D ≤ 0 ∧ HasDerivAt (borellHeatFlow ρ f g) D r₀ := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hr₀0 : 0 < r₀ := hr₀.1
  have hvr₀ : 0 < 1 - r₀ ^ 2 := one_sub_sq_pos_of_mem_Ioo hr₀
  have hf01 : ∀ y, f y ∈ Icc 0 1 := fun y => ⟨hδ0.le.trans (hfδ y).1, (hfδ y).2.trans (by linarith)⟩
  have hg01 : ∀ y, g y ∈ Icc 0 1 := fun y => ⟨hδ0.le.trans (hgδ y).1, (hgδ y).2.trans (by linarith)⟩
  let a := r₀ / 2
  let b := (r₀ + 1) / 2
  have ha0 : 0 < a := by dsimp only [a]; linarith [hr₀.1]
  have har₀ : a < r₀ := by dsimp only [a]; linarith [hr₀.1]
  have hr₀b : r₀ < b := by dsimp only [b]; linarith [hr₀.2]
  have hb1 : b < 1 := by dsimp only [b]; linarith [hr₀.2]
  have hvb : 0 < 1 - b ^ 2 := by nlinarith [ha0.trans (har₀.trans hr₀b), hb1]
  let I1 := ∫ w, |w| ∂gaussianReal 0 1
  let I2 := ∫ w, |w ^ 2 - 1| ∂gaussianReal 0 1
  have hI1 : 0 ≤ I1 := integral_nonneg fun _ => abs_nonneg _
  have hI2 : 0 ≤ I2 := integral_nonneg fun _ => abs_nonneg _
  let F : ℝ → ℝ × ℝ → ℝ := fun r p => gaussianQuadrant ρ (ou1D f r p.1) (ou1D g r p.2)
  let F' : ℝ → ℝ × ℝ → ℝ := fun r p =>
    deriv (fun α => gaussianQuadrant ρ α (ou1D g r p.2)) (ou1D f r p.1) * ou1D_dr f r p.1 +
      deriv (fun β => gaussianQuadrant ρ (ou1D f r p.1) β) (ou1D g r p.2) * ou1D_dr g r p.2
  have huIoo (r x : ℝ) : ou1D f r x ∈ Ioo 0 1 := by
    have h := ou1D_mem_Icc hf hfδ r x
    exact ⟨hδ0.trans_le h.1, h.2.trans_lt (by linarith)⟩
  have hvIoo (r x : ℝ) : ou1D g r x ∈ Ioo 0 1 := by
    have h := ou1D_mem_Icc hg hgδ r x
    exact ⟨hδ0.trans_le h.1, h.2.trans_lt (by linarith)⟩
  have hF_diff (p : ℝ × ℝ) (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt (F · p) (F' r p) r := by
    have hr' : r ∈ Ioo 0 1 := ⟨ha0.trans hr.1, hr.2.trans hb1⟩
    have hf_d := hasDerivAt_ou1D_r hf hf01 hr' p.1
    have hg_d := hasDerivAt_ou1D_r hg hg01 hr' p.2
    have hΛ := hasFDerivAt_gaussianQuadrant hρ (huIoo r p.1) (hvIoo r p.2)
    have hcomp := (hΛ.comp r (hf_d.hasFDerivAt.prodMk hg_d.hasFDerivAt)).hasDerivAt
    rw [← deriv_gaussianQuadrant_left hρ (huIoo r p.1) (hvIoo r p.2),
      ← deriv_gaussianQuadrant_right hρ (huIoo r p.1) (hvIoo r p.2)] at hcomp
    simpa only [F, F', Function.uncurry, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      add_apply, smul_apply, smul_eq_mul, one_mul] using hcomp
  have hcu : Continuous (ou1D f r₀) := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_ou1D_x hf hf01 hr₀ x).continuousAt
  have hcv : Continuous (ou1D g r₀) := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_ou1D_x hg hg01 hr₀ x).continuousAt
  obtain ⟨hmL1, hmL2, hm11, hm12, hm22, hm21⟩ :=
    measurable_quadrant_derivs hρ hcu hcv (huIoo r₀) (hvIoo r₀)
  have hbound_int : Integrable (fun p : ℝ × ℝ =>
      (|p.1| / √(1 - b ^ 2) * I1 + b / (1 - b ^ 2) * I2) +
        (|p.2| / √(1 - b ^ 2) * I1 + b / (1 - b ^ 2) * I2)) (correlatedGaussian ρ) :=
    (((integrable_abs_fst_correlatedGaussian ρ).div_const _ |>.mul_const _).add
      (integrable_const _)).add
      (((integrable_abs_snd_correlatedGaussian hρ.le).div_const _ |>.mul_const _).add
        (integrable_const _))
  have hF_meas : ∀ᶠ r in 𝓝 r₀, AEStronglyMeasurable (F r) (correlatedGaussian ρ) :=
    .of_forall fun r =>
      (Measurable.gaussianQuadrant hρ.le ((measurable_ou1D hf r).comp measurable_fst)
        ((measurable_ou1D hg r).comp measurable_snd)).aestronglyMeasurable
  have hF_int : Integrable (F r₀) (correlatedGaussian ρ) :=
    Integrable.of_mem_Icc 0 1
      (Measurable.gaussianQuadrant hρ.le ((measurable_ou1D hf r₀).comp measurable_fst)
        ((measurable_ou1D hg r₀).comp measurable_snd)).aemeasurable
      (ae_of_all _ fun _ => ⟨gaussianQuadrant_nonneg _ _ _, gaussianQuadrant_le_one _ _ _⟩)
  have hF'_meas : AEStronglyMeasurable (F' r₀) (correlatedGaussian ρ) :=
    ((hmL1.mul ((measurable_ou1D_dr hf r₀).comp measurable_fst)).add
      (hmL2.mul ((measurable_ou1D_dr hg r₀).comp measurable_snd))).aestronglyMeasurable
  have hbound : ∀ᵐ p ∂correlatedGaussian ρ, ∀ r ∈ Ioo a b,
      ‖F' r p‖ ≤ (|p.1| / √(1 - b ^ 2) * I1 + b / (1 - b ^ 2) * I2) +
        (|p.2| / √(1 - b ^ 2) * I1 + b / (1 - b ^ 2) * I2) := by
    refine ae_of_all _ fun p r hr => ?_
    have hr' : r ∈ Ioo 0 1 := ⟨ha0.trans hr.1, hr.2.trans hb1⟩
    have hL1 : |deriv (fun α => gaussianQuadrant ρ α (ou1D g r p.2)) (ou1D f r p.1)| ≤ 1 := by
      rw [deriv_gaussianQuadrant_left hρ (huIoo r p.1) (hvIoo r p.2),
        abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
    have hL2 : |deriv (fun β => gaussianQuadrant ρ (ou1D f r p.1) β) (ou1D g r p.2)| ≤ 1 := by
      rw [deriv_gaussianQuadrant_right hρ (huIoo r p.1) (hvIoo r p.2),
        abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hL1).trans
        (abs_ou1D_dr_le hf01 hr' hr.2.le hb1 p.1)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hL2).trans
        (abs_ou1D_dr_le hg01 hr' hr.2.le hb1 p.2)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds har₀ hr₀b)
    hF_meas hF_int hF'_meas hbound hbound_int (ae_of_all _ hF_diff)).2
  refine ⟨∫ p, F' r₀ p ∂correlatedGaussian ρ, ?_, hderiv⟩
  suffices hrD : r₀ * ∫ p, F' r₀ p ∂correlatedGaussian ρ ≤ 0 by nlinarith [hr₀.1]
  have h1_int : Integrable (fun p : ℝ × ℝ =>
      deriv (fun α => gaussianQuadrant ρ α (ou1D g r₀ p.2)) (ou1D f r₀ p.1) *
        ou1D_dr f r₀ p.1) (correlatedGaussian ρ) := by
    refine (((integrable_abs_fst_correlatedGaussian ρ).div_const (√(1 - b ^ 2)) |>.mul_const I1).add
      (integrable_const (b / (1 - b ^ 2) * I2))).mono'
      (hmL1.mul ((measurable_ou1D_dr hf r₀).comp measurable_fst)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    have hL1 : |deriv (fun α => gaussianQuadrant ρ α (ou1D g r₀ p.2)) (ou1D f r₀ p.1)| ≤ 1 := by
      rw [deriv_gaussianQuadrant_left hρ (huIoo r₀ p.1) (hvIoo r₀ p.2),
        abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hL1).trans
      (abs_ou1D_dr_le hf01 hr₀ hr₀b.le hb1 p.1)
  have h2_int : Integrable (fun p : ℝ × ℝ =>
      deriv (fun β => gaussianQuadrant ρ (ou1D f r₀ p.1) β) (ou1D g r₀ p.2) *
        ou1D_dr g r₀ p.2) (correlatedGaussian ρ) := by
    refine (((integrable_abs_snd_correlatedGaussian hρ.le).div_const (√(1 - b ^ 2))
      |>.mul_const I1).add (integrable_const (b / (1 - b ^ 2) * I2))).mono'
      (hmL2.mul ((measurable_ou1D_dr hg r₀).comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    have hL2 : |deriv (fun β => gaussianQuadrant ρ (ou1D f r₀ p.1) β) (ou1D g r₀ p.2)| ≤ 1 := by
      rw [deriv_gaussianQuadrant_right hρ (huIoo r₀ p.1) (hvIoo r₀ p.2),
        abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hL2).trans
      (abs_ou1D_dr_le hg01 hr₀ hr₀b.le hb1 p.2)
  have hr_eq : r₀ * ∫ p, F' r₀ p ∂correlatedGaussian ρ =
      (∫ p, deriv (fun α => gaussianQuadrant ρ α (ou1D g r₀ p.2)) (ou1D f r₀ p.1) *
          (p.1 * ou1D_dx f r₀ p.1 - ou1D_dxx f r₀ p.1) ∂correlatedGaussian ρ) +
      (∫ p, deriv (fun β => gaussianQuadrant ρ (ou1D f r₀ p.1) β) (ou1D g r₀ p.2) *
          (p.2 * ou1D_dx g r₀ p.2 - ou1D_dxx g r₀ p.2) ∂correlatedGaussian ρ) := by
    rw [show ∫ p, F' r₀ p ∂correlatedGaussian ρ =
        (∫ p, deriv (fun α => gaussianQuadrant ρ α (ou1D g r₀ p.2)) (ou1D f r₀ p.1) *
            ou1D_dr f r₀ p.1 ∂correlatedGaussian ρ) +
        (∫ p, deriv (fun β => gaussianQuadrant ρ (ou1D f r₀ p.1) β) (ou1D g r₀ p.2) *
            ou1D_dr g r₀ p.2 ∂correlatedGaussian ρ) from integral_add h1_int h2_int,
      mul_add, ← integral_const_mul, ← integral_const_mul]
    congr 1 <;> refine integral_congr_ae (ae_of_all _ fun p => ?_)
    · dsimp only; rw [← mul_ou1D_dr_eq]; ring
    · dsimp only; rw [← mul_ou1D_dr_eq]; ring
  rw [hr_eq, integral_ibp_first hρ hδ0 hδ1 hf hg hfδ hgδ hr₀,
    integral_ibp_second hρ hδ0 hδ1 hf hg hfδ hgδ hr₀]
  let B1 := r₀ / √(1 - r₀ ^ 2) * I1
  obtain ⟨M, hM0, hM⟩ := exists_bound_second_derivs_gaussianQuadrant hρ hδ0 hδ1
  have hB1 : 0 ≤ B1 := mul_nonneg (by positivity) hI1
  have hquad_eq (p : ℝ × ℝ) :
      (deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (ou1D g r₀ p.2)) α) (ou1D f r₀ p.1) *
          ou1D_dx f r₀ p.1 ^ 2 +
        ρ * deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (ou1D f r₀ p.1))
          (ou1D g r₀ p.2) * ou1D_dx f r₀ p.1 * ou1D_dx g r₀ p.2) +
      (deriv (fun β => deriv (fun β => gaussianQuadrant ρ (ou1D f r₀ p.1) β) β) (ou1D g r₀ p.2) *
          ou1D_dx g r₀ p.2 ^ 2 +
        ρ * deriv (fun α => deriv (fun β => gaussianQuadrant ρ α β) (ou1D g r₀ p.2))
          (ou1D f r₀ p.1) * ou1D_dx f r₀ p.1 * ou1D_dx g r₀ p.2) =
      ![ou1D_dx f r₀ p.1, ou1D_dx g r₀ p.2] ⬝ᵥ
        (rhoHessian ρ (gaussianQuadrant ρ) (ou1D f r₀ p.1) (ou1D g r₀ p.2) *ᵥ
          ![ou1D_dx f r₀ p.1, ou1D_dx g r₀ p.2]) := by
    simp only [rhoHessian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    ring
  have hterm1_int : Integrable (fun p : ℝ × ℝ =>
      deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (ou1D g r₀ p.2)) α) (ou1D f r₀ p.1) *
        ou1D_dx f r₀ p.1 ^ 2 +
      ρ * deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (ou1D f r₀ p.1))
        (ou1D g r₀ p.2) * ou1D_dx f r₀ p.1 * ou1D_dx g r₀ p.2) (correlatedGaussian ρ) := by
    refine (integrable_const (M * B1 ^ 2 + |ρ| * M * B1 * B1)).mono'
      ((hm11.mul (((measurable_ou1D_dx hf r₀).comp measurable_fst).pow_const 2)).add
        (((measurable_const.mul hm12).mul ((measurable_ou1D_dx hf r₀).comp measurable_fst)).mul
          ((measurable_ou1D_dx hg r₀).comp measurable_snd))).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    have h1 := (hM (ou1D f r₀ p.1) (ou1D_mem_Icc hf hfδ r₀ p.1)
      (ou1D g r₀ p.2) (ou1D_mem_Icc hg hgδ r₀ p.2)).1
    have h2 := (hM (ou1D f r₀ p.1) (ou1D_mem_Icc hf hfδ r₀ p.1)
      (ou1D g r₀ p.2) (ou1D_mem_Icc hg hgδ r₀ p.2)).2
    have hu' := abs_ou1D_dx_le hf01 hr₀ p.1
    have hv' := abs_ou1D_dx_le hg01 hr₀ p.2
    have h3 : |ou1D_dx f r₀ p.1 ^ 2| ≤ B1 ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu' 2
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul h1 h3 (abs_nonneg _) hM0
    · rw [abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2 (abs_nonneg ρ)) hu'
        (abs_nonneg _) (by positivity)) hv' (abs_nonneg _) (by positivity)
  have hterm2_int : Integrable (fun p : ℝ × ℝ =>
      deriv (fun β => deriv (fun β => gaussianQuadrant ρ (ou1D f r₀ p.1) β) β) (ou1D g r₀ p.2) *
        ou1D_dx g r₀ p.2 ^ 2 +
      ρ * deriv (fun α => deriv (fun β => gaussianQuadrant ρ α β) (ou1D g r₀ p.2))
        (ou1D f r₀ p.1) * ou1D_dx f r₀ p.1 * ou1D_dx g r₀ p.2) (correlatedGaussian ρ) := by
    refine (integrable_const (M * B1 ^ 2 + |ρ| * M * B1 * B1)).mono'
      ((hm22.mul (((measurable_ou1D_dx hg r₀).comp measurable_snd).pow_const 2)).add
        (((measurable_const.mul hm21).mul ((measurable_ou1D_dx hf r₀).comp measurable_fst)).mul
          ((measurable_ou1D_dx hg r₀).comp measurable_snd))).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    have hcomm1 : deriv (fun β => deriv (fun β => gaussianQuadrant ρ (ou1D f r₀ p.1) β) β)
        (ou1D g r₀ p.2) =
        deriv (fun α => deriv (fun α => gaussianQuadrant ρ α (ou1D f r₀ p.1)) α)
          (ou1D g r₀ p.2) := by
      congr 1; funext β; congr 1; funext β'; exact gaussianQuadrant_comm hρ.le _ _
    have hcomm2 : deriv (fun α => deriv (fun β => gaussianQuadrant ρ α β) (ou1D g r₀ p.2))
        (ou1D f r₀ p.1) =
        deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) (ou1D g r₀ p.2))
          (ou1D f r₀ p.1) := by
      congr 1; funext α; congr 1; funext β; exact gaussianQuadrant_comm hρ.le _ _
    have h1 := (hM (ou1D g r₀ p.2) (ou1D_mem_Icc hg hgδ r₀ p.2)
      (ou1D f r₀ p.1) (ou1D_mem_Icc hf hfδ r₀ p.1)).1
    have h2 := (hM (ou1D g r₀ p.2) (ou1D_mem_Icc hg hgδ r₀ p.2)
      (ou1D f r₀ p.1) (ou1D_mem_Icc hf hfδ r₀ p.1)).2
    rw [← hcomm1] at h1
    rw [← hcomm2] at h2
    have hu' := abs_ou1D_dx_le hf01 hr₀ p.1
    have hv' := abs_ou1D_dx_le hg01 hr₀ p.2
    have h3 : |ou1D_dx g r₀ p.2 ^ 2| ≤ B1 ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hv' 2
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul h1 h3 (abs_nonneg _) hM0
    · rw [abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2 (abs_nonneg ρ)) hu'
        (abs_nonneg _) (by positivity)) hv' (abs_nonneg _) (by positivity)
  rw [← integral_add hterm1_int hterm2_int]
  refine integral_nonpos fun p => ?_
  rw [hquad_eq p]
  exact dotProduct_mulVec_rhoHessian_gaussianQuadrant_nonpos hρ0 hρ1
    (huIoo r₀ p.1) (hvIoo r₀ p.2) _

/-! ### Boundary limits as `r → 0⁺` and `r → 1⁻` -/

/-- Pointwise convergence `U_r f(x) → E[f]` as `r → 0⁺` via the Mehler kernel. -/
private theorem tendsto_ou1D_zero {f : ℝ → ℝ} (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1)
    (x : ℝ) :
    Tendsto (fun r => ou1D f r x) (𝓝[>] 0) (𝓝 (∫ y, f y ∂gaussianReal 0 1)) := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ou1D f r x = ∫ y, mehlerKernel r x y * f y ∂gaussianReal 0 1 :=
    Filter.Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun r hr =>
      ou1D_eq_integral_mehlerKernel hf ⟨hr.1, hr.2.trans (by norm_num)⟩ x
  refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  have h1 : Tendsto (fun r => ∫ y, mehlerKernel r x y * f y ∂gaussianReal 0 1) (𝓝[>] 0)
      (𝓝 (∫ y, (1 : ℝ) * f y ∂gaussianReal 0 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun y => (√(1 - (1 / 2 : ℝ) ^ 2))⁻¹ *
        rexp ((1 / 2 : ℝ) * |x| / (1 - (1 / 2 : ℝ) ^ 2) * |y|))
      (Filter.Eventually.of_forall fun r => (by unfold mehlerKernel; fun_prop :
        Measurable fun y => mehlerKernel r x y * f y).aestronglyMeasurable)
      (Filter.Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun r hr =>
        ae_of_all _ fun y => ?_)
      ((integrable_exp_abs_mul_gaussianReal _).const_mul _)
      (ae_of_all _ fun y => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mehlerKernel_nonneg _ _ _),
        abs_of_nonneg (hf01 y).1]
      exact (mul_le_of_le_one_right (mehlerKernel_nonneg _ _ _) (hf01 y).2).trans
        (mehlerKernel_le hr.1.le hr.2.le (by norm_num) le_rfl)
    · have hK : ContinuousAt (fun r => mehlerKernel r x y) 0 := by
        unfold mehlerKernel
        have h1 : ContinuousAt (fun r : ℝ => (√(1 - r ^ 2))⁻¹) 0 :=
          ContinuousAt.inv₀ (by fun_prop) (by norm_num)
        have h2 : ContinuousAt (fun r : ℝ =>
            -(r ^ 2 * x ^ 2 - 2 * r * x * y + r ^ 2 * y ^ 2) / (2 * (1 - r ^ 2))) 0 :=
          ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
        exact h1.mul (Real.continuous_exp.continuousAt.comp h2)
      have hK0 : mehlerKernel 0 x y = 1 := by simp [mehlerKernel]
      simpa [hK0] using (hK.tendsto.mono_left nhdsWithin_le_nhds).mul_const (f y)
  simpa only [one_mul] using h1

/-- Heat-flow limit at `r → 0⁺`: `borellHeatFlow ρ f g r → Λ_ρ(E[f], E[g])`. -/
theorem tendsto_borellHeatFlow_zero {ρ : ℝ} (hρ : |ρ| ≤ 1) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf01 : ∀ y, f y ∈ Icc 0 1) (hg01 : ∀ y, g y ∈ Icc 0 1) :
    Tendsto (borellHeatFlow ρ f g) (𝓝[>] 0)
      (𝓝 (gaussianQuadrant ρ (∫ y, f y ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1))) := by
  have hconst : gaussianQuadrant ρ (∫ y, f y ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1) =
      ∫ _p, gaussianQuadrant ρ (∫ y, f y ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1)
        ∂correlatedGaussian ρ := by
    simp
  rw [hconst]
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall fun r =>
      (Measurable.gaussianQuadrant hρ ((measurable_ou1D hf r).comp measurable_fst)
        ((measurable_ou1D hg r).comp measurable_snd)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun r => ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
      exact gaussianQuadrant_le_one _ _ _)
    (integrable_const 1)
    (ae_of_all _ fun p => ?_)
  exact ((continuous_gaussianQuadrant hρ).tendsto _).comp
    ((tendsto_ou1D_zero hf hf01 p.1).prodMk_nhds (tendsto_ou1D_zero hg hg01 p.2))

/-- `L¹` continuity of `ou1D f r` as `r → 1⁻`, inherited from
`tendsto_eLpNorm_gaussianNoiseOp_sub`. -/
private theorem tendsto_integral_abs_ou1D_sub_one {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ y, f y ∈ Icc 0 1) :
    Tendsto (fun r => ∫ x, |ou1D f r x - f x| ∂gaussianReal 0 1) (𝓝[<] 1) (𝓝 0) := by
  let f₁ : (Fin 1 → ℝ) → ℝ := fun z => f (z 0)
  have hf₁_int : Integrable f₁ (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) :=
    Integrable.of_mem_Icc 0 1 (hf.comp (measurable_pi_apply 0)).aemeasurable
      (ae_of_all _ fun _ => hf01 _)
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
  have hNoise (r : ℝ) (z : Fin 1 → ℝ) : gaussianNoiseOp r f₁ z = ou1D f r (z 0) := by
    unfold gaussianNoiseOp ou1D f₁
    exact hmp.integral_comp' (g := fun w => f (r * z 0 + √(1 - r ^ 2) * w))
  have hEq (r : ℝ) : ∫ x, |ou1D f r x - f x| ∂gaussianReal 0 1 =
      (eLpNorm (gaussianNoiseOp r f₁ - f₁) 1
        (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)).toReal := by
    have hm : AEStronglyMeasurable (fun x => |ou1D f r x - f x|) (gaussianReal 0 1) :=
      (continuous_abs.measurable.comp ((measurable_ou1D hf r).sub hf)).aestronglyMeasurable
    have hsub_m : AEStronglyMeasurable (gaussianNoiseOp r f₁ - f₁)
        (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) := by
      have : gaussianNoiseOp r f₁ - f₁ = fun z => ou1D f r (z 0) - f (z 0) :=
        funext fun z => by simp [f₁, hNoise]
      rw [this]
      exact (((measurable_ou1D hf r).sub hf).comp (measurable_pi_apply 0)).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hsub_m, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => abs_nonneg _) hm]
    congr 1
    rw [← hmp.lintegral_comp_emb (f := fun x => ENNReal.ofReal |ou1D f r x - f x|)
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding]
    refine lintegral_congr fun z => ?_
    simp [f₁, Pi.sub_apply, hNoise, Real.eNorm_eq_ofReal_abs]
  simp_rw [hEq]
  have hT := tendsto_eLpNorm_gaussianNoiseOp_sub hf₁_int
  have htoReal : Tendsto ENNReal.toReal (𝓝 (0 : ℝ≥0∞)) (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.trans (by simp)
  exact htoReal.comp hT

/-- Heat-flow limit at `r → 1⁻`: `borellHeatFlow ρ f g r → E_{(z, z')}[Λ_ρ(f(z), g(z'))]`. -/
theorem tendsto_borellHeatFlow_one {ρ : ℝ} (hρ : |ρ| ≤ 1) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf01 : ∀ y, f y ∈ Icc 0 1) (hg01 : ∀ y, g y ∈ Icc 0 1) :
    Tendsto (borellHeatFlow ρ f g) (𝓝[<] 1)
      (𝓝 (∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ)) := by
  have h1 := tendsto_integral_abs_ou1D_sub_one hf hf01
  have h2 := tendsto_integral_abs_ou1D_sub_one hg hg01
  have hsum : Tendsto (fun r => (∫ x, |ou1D f r x - f x| ∂gaussianReal 0 1) +
        ∫ y, |ou1D g r y - g y| ∂gaussianReal 0 1)
      (𝓝[<] 1) (𝓝 0) := by
    simpa using h1.add h2
  refine tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) hsum
  have hint1 : Integrable (fun p : ℝ × ℝ => gaussianQuadrant ρ (ou1D f r p.1) (ou1D g r p.2))
      (correlatedGaussian ρ) :=
    Integrable.of_mem_Icc 0 1
      (Measurable.gaussianQuadrant hρ ((measurable_ou1D hf r).comp measurable_fst)
        ((measurable_ou1D hg r).comp measurable_snd)).aemeasurable
      (ae_of_all _ fun _ => ⟨gaussianQuadrant_nonneg _ _ _, gaussianQuadrant_le_one _ _ _⟩)
  have hint2 : Integrable (fun p : ℝ × ℝ => gaussianQuadrant ρ (f p.1) (g p.2))
      (correlatedGaussian ρ) :=
    Integrable.of_mem_Icc 0 1
      (Measurable.gaussianQuadrant hρ (hf.comp measurable_fst)
        (hg.comp measurable_snd)).aemeasurable
      (ae_of_all _ fun _ => ⟨gaussianQuadrant_nonneg _ _ _, gaussianQuadrant_le_one _ _ _⟩)
  have hmp1 : MeasurePreserving Prod.fst (correlatedGaussian ρ) (gaussianReal 0 1) :=
    ⟨measurable_fst, correlatedGaussian_map_fst ρ⟩
  have hmp2 : MeasurePreserving Prod.snd (correlatedGaussian ρ) (gaussianReal 0 1) :=
    ⟨measurable_snd, correlatedGaussian_map_snd hρ⟩
  have habs1 : Integrable (fun x => |ou1D f r x - f x|) (gaussianReal 0 1) :=
    Integrable.of_mem_Icc 0 1
      (continuous_abs.measurable.comp ((measurable_ou1D hf r).sub hf)).aemeasurable
      (ae_of_all _ fun x => ⟨abs_nonneg _, abs_le.2
        ⟨by linarith [(ou1D_mem_Icc hf hf01 r x).1, (hf01 x).2],
          by linarith [(ou1D_mem_Icc hf hf01 r x).2, (hf01 x).1]⟩⟩)
  have habs2 : Integrable (fun y => |ou1D g r y - g y|) (gaussianReal 0 1) :=
    Integrable.of_mem_Icc 0 1
      (continuous_abs.measurable.comp ((measurable_ou1D hg r).sub hg)).aemeasurable
      (ae_of_all _ fun y => ⟨abs_nonneg _, abs_le.2
        ⟨by linarith [(ou1D_mem_Icc hg hg01 r y).1, (hg01 y).2],
          by linarith [(ou1D_mem_Icc hg hg01 r y).2, (hg01 y).1]⟩⟩)
  rw [Real.norm_eq_abs]
  change |(∫ p, gaussianQuadrant ρ (ou1D f r p.1) (ou1D g r p.2) ∂correlatedGaussian ρ) -
      ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ| ≤ _
  rw [← integral_sub hint1 hint2]
  have hcomp1 : Integrable (fun p : ℝ × ℝ => |ou1D f r p.1 - f p.1|) (correlatedGaussian ρ) :=
    hmp1.integrable_comp_of_integrable habs1
  have hcomp2 : Integrable (fun p : ℝ × ℝ => |ou1D g r p.2 - g p.2|) (correlatedGaussian ρ) :=
    hmp2.integrable_comp_of_integrable habs2
  calc |∫ p, (gaussianQuadrant ρ (ou1D f r p.1) (ou1D g r p.2) -
          gaussianQuadrant ρ (f p.1) (g p.2)) ∂correlatedGaussian ρ|
      ≤ ∫ p, |gaussianQuadrant ρ (ou1D f r p.1) (ou1D g r p.2) -
          gaussianQuadrant ρ (f p.1) (g p.2)| ∂correlatedGaussian ρ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ p, (|ou1D f r p.1 - f p.1| + |ou1D g r p.2 - g p.2|) ∂correlatedGaussian ρ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hcomp1.add hcomp2)
          (ae_of_all _ fun p => abs_gaussianQuadrant_sub_le hρ _ _ _ _)
    _ = (∫ x, |ou1D f r x - f x| ∂gaussianReal 0 1) +
          ∫ y, |ou1D g r y - g y| ∂gaussianReal 0 1 := by
        rw [integral_add hcomp1 hcomp2]
        congr 1
        · conv_rhs => rw [← hmp1.map_eq]
          rw [integral_map hmp1.aemeasurable
            (by rw [hmp1.map_eq]; exact habs1.aestronglyMeasurable)]
        · conv_rhs => rw [← hmp2.map_eq]
          rw [integral_map hmp2.aemeasurable
            (by rw [hmp2.map_eq]; exact habs2.aestronglyMeasurable)]

/-- **Monotonicity of the Ornstein–Uhlenbeck Borell heat flow**: for `ρ ∈ (0, 1)` and measurable
`f, g : ℝ → [δ, 1 - δ]` (with `0 < δ < 1 / 2`), `r ↦ borellHeatFlow ρ f g r` is antitone on
`(0, 1)`. -/
theorem antitoneOn_borellHeatFlow {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfδ : ∀ y, f y ∈ Icc δ (1 - δ)) (hgδ : ∀ y, g y ∈ Icc δ (1 - δ)) :
    AntitoneOn (borellHeatFlow ρ f g) (Ioo 0 1) := by
  have hdiff : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ D ≤ 0, HasDerivAt (borellHeatFlow ρ f g) D r := fun r hr =>
    hasDerivAt_borellHeatFlow_nonpos hρ0 hρ1 hδ0 hδ1 hf hg hfδ hgδ hr
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
    (fun r hr => (hdiff r hr).choose_spec.2.continuousAt.continuousWithinAt)
    (fun r hr =>
      (hdiff r (interior_subset hr)).choose_spec.2.differentiableAt.differentiableWithinAt)
    (fun r hr => ?_)
  obtain ⟨D, hD0, hDr⟩ := hdiff r (interior_subset hr)
  rwa [hDr.deriv]

/-- The 1D two-function Borell inequality for `ρ ∈ (0, 1)` and functions valued in `[δ, 1 - δ]`. -/
private theorem borell1D_of_Icc_delta {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfδ : ∀ y, f y ∈ Icc δ (1 - δ)) (hgδ : ∀ y, g y ∈ Icc δ (1 - δ)) :
    ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ ≤
      gaussianQuadrant ρ (∫ y, f y ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1) := by
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1.le⟩
  have hf01 : ∀ y, f y ∈ Icc 0 1 := fun y => ⟨hδ0.le.trans (hfδ y).1, (hfδ y).2.trans (by linarith)⟩
  have hg01 : ∀ y, g y ∈ Icc 0 1 := fun y => ⟨hδ0.le.trans (hgδ y).1, (hgδ y).2.trans (by linarith)⟩
  have hanti : AntitoneOn (borellHeatFlow ρ f g) (Ioo 0 1) :=
    antitoneOn_borellHeatFlow hρ0 hρ1 hδ0 hδ1 hf hg hfδ hgδ
  have hle (r₀ : ℝ) (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) :
      ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ ≤
        borellHeatFlow ρ f g r₀ := by
    refine le_of_tendsto (tendsto_borellHeatFlow_one hρ hf hg hf01 hg01) ?_
    filter_upwards [Ioo_mem_nhdsLT hr₀.2] with r₁ hr₁
    exact hanti hr₀ ⟨hr₀.1.trans hr₁.1, hr₁.2⟩ hr₁.1.le
  refine ge_of_tendsto (tendsto_borellHeatFlow_zero hρ hf hg hf01 hg01) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r₀ hr₀
  exact hle r₀ hr₀

/-- The 1D two-function Borell inequality for `ρ ∈ (0, 1)` and arbitrary measurable `[0, 1]`-valued
functions, obtained by shrinking values into `[δ, 1 - δ]` and letting `δ → 0⁺`. -/
private theorem borell1D_of_Ioo {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf01 : ∀ y, f y ∈ Icc 0 1)
    (hg01 : ∀ y, g y ∈ Icc 0 1) :
    ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ ≤
      gaussianQuadrant ρ (∫ y, f y ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1) := by
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1.le⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := min (1 / 4) (ε / 4)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have h4δ : 4 * δ ≤ ε := by linarith [min_le_right (1 / 4 : ℝ) (ε / 4)]
  let fδ : ℝ → ℝ := fun x => (1 - 2 * δ) * f x + δ
  let gδ : ℝ → ℝ := fun x => (1 - 2 * δ) * g x + δ
  have hfδ_m : Measurable fδ := (measurable_const.mul hf).add measurable_const
  have hgδ_m : Measurable gδ := (measurable_const.mul hg).add measurable_const
  have hfδ_Icc (x : ℝ) : fδ x ∈ Icc δ (1 - δ) :=
    ⟨by nlinarith [(hf01 x).1], by nlinarith [(hf01 x).2]⟩
  have hgδ_Icc (x : ℝ) : gδ x ∈ Icc δ (1 - δ) :=
    ⟨by nlinarith [(hg01 x).1], by nlinarith [(hg01 x).2]⟩
  have hf_diff (x : ℝ) : |fδ x - f x| ≤ δ := by
    have hEq : fδ x - f x = δ * (1 - 2 * f x) := by simp only [fδ]; ring
    rw [hEq, abs_mul, abs_of_pos hδ0]
    exact mul_le_of_le_one_right hδ0.le
      (abs_le.2 ⟨by linarith [(hf01 x).2], by linarith [(hf01 x).1]⟩)
  have hg_diff (x : ℝ) : |gδ x - g x| ≤ δ := by
    have hEq : gδ x - g x = δ * (1 - 2 * g x) := by simp only [gδ]; ring
    rw [hEq, abs_mul, abs_of_pos hδ0]
    exact mul_le_of_le_one_right hδ0.le
      (abs_le.2 ⟨by linarith [(hg01 x).2], by linarith [(hg01 x).1]⟩)
  have hmain := borell1D_of_Icc_delta hρ0 hρ1 hδ0 hδ1 hfδ_m hgδ_m hfδ_Icc hgδ_Icc
  have hint_fg : Integrable (fun p : ℝ × ℝ => gaussianQuadrant ρ (f p.1) (g p.2))
      (correlatedGaussian ρ) :=
    Integrable.of_mem_Icc 0 1
      (Measurable.gaussianQuadrant hρ (hf.comp measurable_fst)
        (hg.comp measurable_snd)).aemeasurable
      (ae_of_all _ fun _ => ⟨gaussianQuadrant_nonneg _ _ _, gaussianQuadrant_le_one _ _ _⟩)
  have hint_fgδ : Integrable (fun p : ℝ × ℝ => gaussianQuadrant ρ (fδ p.1) (gδ p.2))
      (correlatedGaussian ρ) :=
    Integrable.of_mem_Icc 0 1
      (Measurable.gaussianQuadrant hρ (hfδ_m.comp measurable_fst)
        (hgδ_m.comp measurable_snd)).aemeasurable
      (ae_of_all _ fun _ => ⟨gaussianQuadrant_nonneg _ _ _, gaussianQuadrant_le_one _ _ _⟩)
  have hLHS : ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ ≤
      (∫ p, gaussianQuadrant ρ (fδ p.1) (gδ p.2) ∂correlatedGaussian ρ) + 2 * δ := by
    have hsub : ∫ p, (gaussianQuadrant ρ (f p.1) (g p.2) -
        gaussianQuadrant ρ (fδ p.1) (gδ p.2)) ∂correlatedGaussian ρ ≤ 2 * δ := by
      refine (integral_mono (hint_fg.sub hint_fgδ) (integrable_const (2 * δ)) fun p => ?_).trans_eq
        (by simp)
      calc gaussianQuadrant ρ (f p.1) (g p.2) - gaussianQuadrant ρ (fδ p.1) (gδ p.2)
          ≤ |gaussianQuadrant ρ (f p.1) (g p.2) - gaussianQuadrant ρ (fδ p.1) (gδ p.2)| :=
            le_abs_self _
        _ ≤ |f p.1 - fδ p.1| + |g p.2 - gδ p.2| := abs_gaussianQuadrant_sub_le hρ _ _ _ _
        _ = |fδ p.1 - f p.1| + |gδ p.2 - g p.2| := by rw [abs_sub_comm, abs_sub_comm (g p.2)]
        _ ≤ δ + δ := add_le_add (hf_diff p.1) (hg_diff p.2)
        _ = 2 * δ := by ring
    rw [integral_sub hint_fg hint_fgδ] at hsub
    linarith
  have hEf : |(∫ y, fδ y ∂gaussianReal 0 1) - ∫ y, f y ∂gaussianReal 0 1| ≤ δ := by
    have hi1 : Integrable fδ (gaussianReal 0 1) :=
      Integrable.of_mem_Icc 0 1 hfδ_m.aemeasurable
        (ae_of_all _ fun x => ⟨hδ0.le.trans (hfδ_Icc x).1, (hfδ_Icc x).2.trans (by linarith)⟩)
    have hi2 : Integrable f (gaussianReal 0 1) :=
      Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all _ hf01)
    rw [← integral_sub hi1 hi2]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono (hi1.sub hi2).abs (integrable_const δ) hf_diff).trans_eq (by simp))
  have hEg : |(∫ y, gδ y ∂gaussianReal 0 1) - ∫ y, g y ∂gaussianReal 0 1| ≤ δ := by
    have hi1 : Integrable gδ (gaussianReal 0 1) :=
      Integrable.of_mem_Icc 0 1 hgδ_m.aemeasurable
        (ae_of_all _ fun x => ⟨hδ0.le.trans (hgδ_Icc x).1, (hgδ_Icc x).2.trans (by linarith)⟩)
    have hi2 : Integrable g (gaussianReal 0 1) :=
      Integrable.of_mem_Icc 0 1 hg.aemeasurable (ae_of_all _ hg01)
    rw [← integral_sub hi1 hi2]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono (hi1.sub hi2).abs (integrable_const δ) hg_diff).trans_eq (by simp))
  have hRHS : gaussianQuadrant ρ (∫ y, fδ y ∂gaussianReal 0 1) (∫ y, gδ y ∂gaussianReal 0 1) ≤
      gaussianQuadrant ρ (∫ y, f y ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1) + 2 * δ := by
    have h1 := abs_gaussianQuadrant_sub_le hρ
      (∫ y, fδ y ∂gaussianReal 0 1) (∫ y, gδ y ∂gaussianReal 0 1)
      (∫ y, f y ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1)
    linarith [le_abs_self (gaussianQuadrant ρ (∫ y, fδ y ∂gaussianReal 0 1)
        (∫ y, gδ y ∂gaussianReal 0 1) -
      gaussianQuadrant ρ (∫ y, f y ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1))]
  linarith

/-! ### Unconditional Borell inequalities in every finite dimension -/

/-- **Unconditional one-dimensional Two-Function Borell Isoperimetric Inequality**: for every
correlation `ρ ∈ [0, 1]`, `TwoFunctionBorellInequality ρ (Fin 1)` holds. -/
theorem twoFunctionBorellInequality_fin_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    TwoFunctionBorellInequality ρ (Fin 1) := by
  rcases hρ0.eq_or_lt with rfl | hρ0'
  · exact twoFunctionBorellInequality_zero (Fin 1)
  rcases hρ1.eq_or_lt with rfl | hρ1'
  · exact twoFunctionBorellInequality_one (Fin 1)
  rw [twoFunctionBorellInequality_iff]
  intro f g hf hg hf01 hg01
  let f₀ : ℝ → ℝ := fun x => f (fun _ => x)
  let g₀ : ℝ → ℝ := fun x => g (fun _ => x)
  have hf₀ : Measurable f₀ := hf.comp (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable
  have hg₀ : Measurable g₀ := hg.comp (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable
  have hmp1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
  have hmpC : MeasurePreserving
      ((MeasurableEquiv.funUnique (Fin 1) ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ))
      (correlatedGaussianPi (Fin 1) ρ) (correlatedGaussian ρ) :=
    ⟨by fun_prop, correlatedGaussianPi_map_eval (Fin 1) ρ 0⟩
  have hfu : ∀ z : Fin 1 → ℝ, MeasurableEquiv.funUnique (Fin 1) ℝ z = z 0 := fun _ => rfl
  have hfup : ∀ p : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      ((MeasurableEquiv.funUnique (Fin 1) ℝ).prodCongr
        (MeasurableEquiv.funUnique (Fin 1) ℝ)) p = (p.1 0, p.2 0) := fun _ => rfl
  have hfun (h : (Fin 1 → ℝ) → ℝ) (z : Fin 1 → ℝ) : h z = h (fun _ => z 0) :=
    congrArg h (funext fun i => congrArg z (Subsingleton.elim i 0))
  have hLHS : ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussianPi (Fin 1) ρ =
      ∫ p, gaussianQuadrant ρ (f₀ p.1) (g₀ p.2) ∂correlatedGaussian ρ := by
    rw [← hmpC.integral_comp' (g := fun p : ℝ × ℝ => gaussianQuadrant ρ (f₀ p.1) (g₀ p.2))]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hfup, f₀, g₀, ← hfun]
  have hEf : (∫ z, f z ∂Measure.pi fun _ : Fin 1 => gaussianReal 0 1) =
      ∫ x, f₀ x ∂gaussianReal 0 1 := by
    rw [← hmp1.integral_comp' (g := f₀)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hfu, f₀, ← hfun]
  have hEg : (∫ z, g z ∂Measure.pi fun _ : Fin 1 => gaussianReal 0 1) =
      ∫ x, g₀ x ∂gaussianReal 0 1 := by
    rw [← hmp1.integral_comp' (g := g₀)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hfu, g₀, ← hfun]
  rw [hLHS, hEf, hEg]
  exact borell1D_of_Ioo hρ0' hρ1' hf₀ hg₀ (fun _ => hf01 _) (fun _ => hg01 _)

/-- **Unconditional Two-Function Borell Isoperimetric Theorem**: for every `ρ ∈ [0, 1]` and every
finite coordinate type `ι`, `E[Λ_ρ(f(z), g(z'))] ≤ Λ_ρ(E[f], E[g])` for measurable
`f, g : (ι → ℝ) → [0, 1]`. -/
theorem twoFunctionBorellInequality {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (ι : Type*) [Fintype ι] : TwoFunctionBorellInequality ρ ι :=
  (twoFunctionBorellInequality_fin_one hρ0 hρ1).of_fin_one
    (abs_le.2 ⟨by linarith, hρ1⟩) ι

/-- **Unconditional Two-Set Borell Isoperimetric Theorem**: for every `ρ ∈ [0, 1]` and measurable
`A, B ⊆ ℝ^ι`, `P[z ∈ A, z' ∈ B] ≤ Λ_ρ(γⁿ(A), γⁿ(B))`. -/
theorem twoSetBorellInequality {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (ι : Type*) [Fintype ι] : TwoSetBorellInequality ρ ι :=
  (twoFunctionBorellInequality hρ0 hρ1 ι).twoSetBorellInequality
    (abs_le.2 ⟨by linarith, hρ1⟩)

variable {ι : Type*} [Fintype ι]

private theorem integral_mem_Icc_pi {h : (ι → ℝ) → ℝ} (h01 : ∀ z, h z ∈ Icc 0 1) :
    ∫ z, h z ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∈ Icc 0 1 :=
  ⟨integral_nonneg fun z => (h01 z).1,
    (integral_mono_of_nonneg (ae_of_all _ fun z => (h01 z).1) (integrable_const 1)
      (ae_of_all _ fun z => (h01 z).2)).trans_eq (by simp)⟩

/-- **Unconditional two-function Gaussian correlation upper bound** for `ρ ∈ [0, 1]`:
for measurable `f, g : (ι → ℝ) → [0, 1]`, `E[f(z) g(z')] ≤ Λ_ρ(E[f], E[g])`. -/
theorem integral_mul_correlatedGaussianPi_le_gaussianQuadrant {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f g : (ι → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf01 : ∀ z, f z ∈ Icc 0 1) (hg01 : ∀ z, g z ∈ Icc 0 1) :
    ∫ p, f p.1 * g p.2 ∂correlatedGaussianPi ι ρ ≤
      gaussianQuadrant ρ (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
        (∫ z, g z ∂Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1⟩
  refine le_trans (integral_mono
    (Integrable.of_mem_Icc 0 1 (by fun_prop) (ae_of_all _ fun p =>
      ⟨mul_nonneg (hf01 _).1 (hg01 _).1,
        (mul_le_of_le_one_left (hg01 _).1 (hf01 _).2).trans (hg01 _).2⟩))
    (Integrable.of_mem_Icc 0 1 (Measurable.gaussianQuadrant hρ
      (hf.comp measurable_fst) (hg.comp measurable_snd)).aemeasurable
      (ae_of_all _ fun _ => ⟨gaussianQuadrant_nonneg _ _ _, gaussianQuadrant_le_one _ _ _⟩))
    fun p => mul_le_gaussianQuadrant hρ0 hρ1 (hf01 _).1 (hf01 _).2 (hg01 _).1 (hg01 _).2)
    (twoFunctionBorellInequality_iff.1 (twoFunctionBorellInequality hρ0 hρ1 ι) f g hf hg hf01 hg01)

/-- **Unconditional Borell Isoperimetric Theorem for Gaussian noise stability** (`ρ ∈ [0, 1]`):
for measurable `f : (ι → ℝ) → [0, 1]`, `Stab_ρ[f] ≤ Λ_ρ(E[f], E[f])`. -/
theorem gaussianNoiseStability_le_gaussianQuadrant {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hf01 : ∀ z, f z ∈ Icc 0 1) :
    gaussianNoiseStability ρ f ≤
      gaussianQuadrant ρ (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
        (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1) :=
  (twoFunctionBorellInequality hρ0 hρ1 ι).gaussianNoiseStability_le hρ0 hρ1 hf hf01

/-- **Unconditional Borell Isoperimetric Theorem, almost-everywhere form** (`ρ ∈ [0, 1]`):
for a.e. strongly measurable `f : (ι → ℝ) → ℝ` with `f z ∈ [0, 1]` a.e.,
`Stab_ρ[f] ≤ Λ_ρ(E[f], E[f])`. -/
theorem gaussianNoiseStability_le_gaussianQuadrant_of_ae {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (ι → ℝ) → ℝ} (hf : AEStronglyMeasurable f (Measure.pi fun _ : ι => gaussianReal 0 1))
    (hf01 : ∀ᵐ z ∂(Measure.pi fun _ : ι => gaussianReal 0 1), f z ∈ Icc 0 1) :
    gaussianNoiseStability ρ f ≤
      gaussianQuadrant ρ (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
        (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1) :=
  (twoFunctionBorellInequality hρ0 hρ1 ι).gaussianNoiseStability_le_of_ae hρ0 hρ1 hf hf01

/-! ### Negative-correlation Borell lower bounds (`ρ ∈ [-1, 0]`) -/

/-- Negating the second coordinate vector turns `correlatedGaussianPi ι ρ` into
`correlatedGaussianPi ι (-ρ)`. -/
theorem correlatedGaussianPi_map_neg_snd (ι : Type*) [Fintype ι] (ρ : ℝ) :
    (correlatedGaussianPi ι ρ).map (fun p => (p.1, -p.2)) = correlatedGaussianPi ι (-ρ) := by
  have hpi : (Measure.pi fun _ : ι => correlatedGaussian ρ).map
      (fun (w : ι → ℝ × ℝ) i => ((w i).1, -(w i).2)) =
      Measure.pi fun _ : ι => correlatedGaussian (-ρ) := by
    rw [Measure.pi_map_pi (f := fun _ (p : ℝ × ℝ) => (p.1, -p.2)) (fun _ => by fun_prop)]
    congr 1; funext _; exact correlatedGaussian_map_neg_snd ρ
  rw [correlatedGaussianPi_eq_map_pi, correlatedGaussianPi_eq_map_pi, ← hpi,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Negation preserves the standard `ι`-dimensional Gaussian measure. -/
theorem pi_gaussianReal_map_neg (ι : Type*) [Fintype ι] :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun z : ι → ℝ => -z) =
      Measure.pi fun _ : ι => gaussianReal 0 1 := by
  have : (fun z : ι → ℝ => -z) = fun z i => -z i := rfl
  rw [this, Measure.pi_map_pi (f := fun _ (x : ℝ) => -x) fun _ => measurable_neg.aemeasurable]
  congr 1; funext _; exact gaussianReal_zero_map_neg 1

/-- **Unconditional two-function negative-correlation lower bound** for `ρ ∈ [-1, 0]`:
for measurable `f, g : (ι → ℝ) → [0, 1]`, `Λ_ρ(E[f], E[g]) ≤ E[f(z) g(z')]`. -/
theorem gaussianQuadrant_le_integral_mul_correlatedGaussianPi {ρ : ℝ} (hρ0 : -1 ≤ ρ)
    (hρ1 : ρ ≤ 0) {f g : (ι → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf01 : ∀ z, f z ∈ Icc 0 1) (hg01 : ∀ z, g z ∈ Icc 0 1) :
    gaussianQuadrant ρ (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
        (∫ z, g z ∂Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      ∫ p, f p.1 * g p.2 ∂correlatedGaussianPi ι ρ := by
  set r := -ρ
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r ≤ 1 := by linarith
  have hr : |r| ≤ 1 := abs_le.2 ⟨by linarith, hr1⟩
  let g' : (ι → ℝ) → ℝ := fun z => 1 - g (-z)
  have hg' : Measurable g' := measurable_const.sub (hg.comp measurable_neg)
  have hg'01 (z : ι → ℝ) : g' z ∈ Icc 0 1 :=
    ⟨by linarith [(hg01 (-z)).2], by linarith [(hg01 (-z)).1]⟩
  have hup := integral_mul_correlatedGaussianPi_le_gaussianQuadrant hr0 hr1 hf hg' hf01 hg'01
  have hEg' : (∫ z, g' z ∂Measure.pi fun _ : ι => gaussianReal 0 1) =
      1 - ∫ z, g z ∂Measure.pi fun _ : ι => gaussianReal 0 1 := by
    have hg_int : Integrable (fun z => g (-z)) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
      Integrable.of_mem_Icc 0 1 (hg.comp measurable_neg).aemeasurable (ae_of_all _ fun _ => hg01 _)
    rw [show (fun z => g' z) = fun z => 1 - g (-z) from rfl,
      integral_sub (integrable_const 1) hg_int, integral_const, probReal_univ, one_smul]
    congr 1
    conv_rhs => rw [← pi_gaussianReal_map_neg ι]
    rw [integral_map measurable_neg.aemeasurable hg.aestronglyMeasurable]
  have hLHS : (∫ p, f p.1 * g' p.2 ∂correlatedGaussianPi ι r) =
      (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1) -
        ∫ p, f p.1 * g p.2 ∂correlatedGaussianPi ι ρ := by
    have hmap := correlatedGaussianPi_map_neg_snd ι ρ
    have hm_fg' : AEStronglyMeasurable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 * g' p.2)
        (correlatedGaussianPi ι r) :=
      ((hf.comp measurable_fst).mul (hg'.comp measurable_snd)).aestronglyMeasurable
    rw [show correlatedGaussianPi ι r = (correlatedGaussianPi ι ρ).map (fun p => (p.1, -p.2))
        from hmap.symm,
      integral_map (by fun_prop) (by rw [hmap]; exact hm_fg')]
    simp only [g', neg_neg, mul_sub, mul_one]
    have hf_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1) (correlatedGaussianPi ι ρ) :=
      Integrable.of_mem_Icc 0 1 (hf.comp measurable_fst).aemeasurable (ae_of_all _ fun _ => hf01 _)
    have hfg_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 * g p.2)
        (correlatedGaussianPi ι ρ) :=
      Integrable.of_mem_Icc 0 1 (by fun_prop) (ae_of_all _ fun p =>
        ⟨mul_nonneg (hf01 _).1 (hg01 _).1,
          (mul_le_of_le_one_left (hg01 _).1 (hf01 _).2).trans (hg01 _).2⟩)
    rw [integral_sub hf_int hfg_int,
      ← integral_map measurable_fst.aemeasurable
        (by rw [correlatedGaussianPi_map_fst]; exact hf.aestronglyMeasurable),
      correlatedGaussianPi_map_fst]
  have hEf := integral_mem_Icc_pi hf01
  have hQneg : gaussianQuadrant ρ (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
      (∫ z, g z ∂Measure.pi fun _ : ι => gaussianReal 0 1) =
      (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1) -
        gaussianQuadrant r (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
          (1 - ∫ z, g z ∂Measure.pi fun _ : ι => gaussianReal 0 1) := by
    have := gaussianQuadrant_neg hr hEf.1 hEf.2
      (∫ z, g z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
    simpa only [r, neg_neg] using this
  rw [hLHS, hEg'] at hup
  linarith

/-- **Unconditional Borell lower bound for negative correlations** (`ρ ∈ [-1, 0]`):
for measurable `f : (ι → ℝ) → [0, 1]`, `Λ_ρ(E[f], E[f]) ≤ Stab_ρ[f]`. -/
theorem gaussianQuadrant_le_gaussianNoiseStability {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 0)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hf01 : ∀ z, f z ∈ Icc 0 1) :
    gaussianQuadrant ρ (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
        (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      gaussianNoiseStability ρ f :=
  gaussianQuadrant_le_integral_mul_correlatedGaussianPi hρ0 hρ1 hf hf hf01 hf01

/-- **Unconditional two-set negative-correlation lower bound** (`ρ ∈ [-1, 0]`):
for measurable `A, B ⊆ ℝ^ι`, `Λ_ρ(γⁿ(A), γⁿ(B)) ≤ P[z ∈ A, z' ∈ B]`. -/
theorem twoSetBorellInequality_neg {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 0)
    {A B : Set (ι → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    gaussianQuadrant ρ ((Measure.pi fun _ : ι => gaussianReal 0 1).real A)
        ((Measure.pi fun _ : ι => gaussianReal 0 1).real B) ≤
      (correlatedGaussianPi ι ρ).real (A ×ˢ B) := by
  have h := gaussianQuadrant_le_integral_mul_correlatedGaussianPi hρ0 hρ1
    (measurable_one.indicator hA) (measurable_one.indicator hB)
    (fun z => by by_cases hz : z ∈ A <;> simp [hz])
    (fun z => by by_cases hz : z ∈ B <;> simp [hz])
  have hind : (fun p : (ι → ℝ) × (ι → ℝ) => A.indicator (1 : (ι → ℝ) → ℝ) p.1 *
      B.indicator 1 p.2) = (A ×ˢ B).indicator 1 := by
    funext p; by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ B <;> simp [h1, h2]
  simpa only [hind, integral_indicator_one (hA.prod hB), integral_indicator_one hA,
    integral_indicator_one hB] using h

/-! ### Balanced `[-1, 1]`-valued Gaussian noise stability bounds -/

private theorem gaussianNoiseStability_eq_four_mul_sub_one {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {F : (ι → ℝ) → ℝ} (hF : Measurable F) (hF11 : ∀ z, F z ∈ Icc (-1) 1)
    (hmean : ∫ z, F z ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 0) :
    gaussianNoiseStability ρ F =
      4 * gaussianNoiseStability ρ (fun z => (F z + 1) / 2) - 1 := by
  unfold gaussianNoiseStability
  have hF_int : Integrable F (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    Integrable.of_mem_Icc (-1) 1 hF.aemeasurable (ae_of_all _ hF11)
  have hF1 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => F p.1) (correlatedGaussianPi ι ρ) :=
    (measurePreserving_fst_correlatedGaussianPi ι ρ).integrable_comp_of_integrable hF_int
  have hF2 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => F p.2) (correlatedGaussianPi ι ρ) :=
    (measurePreserving_snd_correlatedGaussianPi ι hρ).integrable_comp_of_integrable hF_int
  have hFF : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => F p.1 * F p.2)
      (correlatedGaussianPi ι ρ) :=
    Integrable.of_mem_Icc (-1) 1 (by fun_prop) (ae_of_all _ fun p =>
      ⟨by nlinarith [(hF11 p.1).1, (hF11 p.1).2, (hF11 p.2).1, (hF11 p.2).2],
        by nlinarith [(hF11 p.1).1, (hF11 p.1).2, (hF11 p.2).1, (hF11 p.2).2]⟩)
  have hEq : (fun p : (ι → ℝ) × (ι → ℝ) => 4 * ((F p.1 + 1) / 2 * ((F p.2 + 1) / 2))) =
      fun p => F p.1 * F p.2 + F p.1 + F p.2 + 1 := by
    funext p; ring
  have hI1 : (∫ p : (ι → ℝ) × (ι → ℝ), F p.1 ∂correlatedGaussianPi ι ρ) = 0 := by
    rw [← integral_map measurable_fst.aemeasurable
      (by rw [correlatedGaussianPi_map_fst]; exact hF.aestronglyMeasurable),
      correlatedGaussianPi_map_fst, hmean]
  have hI2 : (∫ p : (ι → ℝ) × (ι → ℝ), F p.2 ∂correlatedGaussianPi ι ρ) = 0 := by
    rw [← integral_map measurable_snd.aemeasurable
      (by rw [correlatedGaussianPi_map_snd ι hρ]; exact hF.aestronglyMeasurable),
      correlatedGaussianPi_map_snd ι hρ, hmean]
  have h12 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => F p.1 * F p.2 + F p.1)
      (correlatedGaussianPi ι ρ) := hFF.add hF1
  have h123 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => F p.1 * F p.2 + F p.1 + F p.2)
      (correlatedGaussianPi ι ρ) := h12.add hF2
  rw [← integral_const_mul, hEq, integral_add h123 (integrable_const 1), integral_add h12 hF2,
    integral_add hFF hF1, hI1, hI2, integral_const, probReal_univ, one_smul]
  ring

/-- **Unconditional balanced Gaussian noise stability upper bound** (`ρ ∈ [0, 1]`):
for measurable `F : (ι → ℝ) → [-1, 1]` with mean `0`, `Stab_ρ[F] ≤ 1 - (2 / π) arccos ρ`. -/
theorem gaussianNoiseStability_le_of_mem_Icc_neg_one_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {F : (ι → ℝ) → ℝ} (hF : Measurable F) (hF11 : ∀ z, F z ∈ Icc (-1) 1)
    (hmean : ∫ z, F z ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 0) :
    gaussianNoiseStability ρ F ≤ 1 - 2 / π * arccos ρ := by
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1⟩
  let f : (ι → ℝ) → ℝ := fun z => (F z + 1) / 2
  have hf : Measurable f := (hF.add measurable_const).div_const 2
  have hf01 (z : ι → ℝ) : f z ∈ Icc 0 1 :=
    ⟨by dsimp only [f]; linarith [(hF11 z).1], by dsimp only [f]; linarith [(hF11 z).2]⟩
  have hF_int : Integrable F (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    Integrable.of_mem_Icc (-1) 1 hF.aemeasurable (ae_of_all _ hF11)
  have hf_mean : ∫ z, f z ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 1 / 2 := by
    simp only [f, integral_div, integral_add hF_int (integrable_const 1), hmean, zero_add,
      integral_const, probReal_univ, one_smul]
  have hB := gaussianNoiseStability_le_gaussianQuadrant hρ0 hρ1 hf hf01
  rw [hf_mean, gaussianQuadrant_half_half hρ] at hB
  rw [gaussianNoiseStability_eq_four_mul_sub_one hρ hF hF11 hmean]
  have hpi : 4 * (1 / 2 - arccos ρ / (2 * π)) - 1 = 1 - 2 / π * arccos ρ := by ring
  linarith

/-- **Unconditional balanced Gaussian noise stability lower bound** (`ρ ∈ [-1, 0]`):
for measurable `F : (ι → ℝ) → [-1, 1]` with mean `0`, `1 - (2 / π) arccos ρ ≤ Stab_ρ[F]`. -/
theorem le_gaussianNoiseStability_of_mem_Icc_neg_one_one {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 0)
    {F : (ι → ℝ) → ℝ} (hF : Measurable F) (hF11 : ∀ z, F z ∈ Icc (-1) 1)
    (hmean : ∫ z, F z ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 0) :
    1 - 2 / π * arccos ρ ≤ gaussianNoiseStability ρ F := by
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨hρ0, by linarith⟩
  let f : (ι → ℝ) → ℝ := fun z => (F z + 1) / 2
  have hf : Measurable f := (hF.add measurable_const).div_const 2
  have hf01 (z : ι → ℝ) : f z ∈ Icc 0 1 :=
    ⟨by dsimp only [f]; linarith [(hF11 z).1], by dsimp only [f]; linarith [(hF11 z).2]⟩
  have hF_int : Integrable F (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    Integrable.of_mem_Icc (-1) 1 hF.aemeasurable (ae_of_all _ hF11)
  have hf_mean : ∫ z, f z ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 1 / 2 := by
    simp only [f, integral_div, integral_add hF_int (integrable_const 1), hmean, zero_add,
      integral_const, probReal_univ, one_smul]
  have hB := gaussianQuadrant_le_gaussianNoiseStability hρ0 hρ1 hf hf01
  rw [hf_mean, gaussianQuadrant_half_half hρ] at hB
  rw [gaussianNoiseStability_eq_four_mul_sub_one hρ hF hF11 hmean]
  have hpi : 4 * (1 / 2 - arccos ρ / (2 * π)) - 1 = 1 - 2 / π * arccos ρ := by ring
  linarith

end ProbabilityTheory
