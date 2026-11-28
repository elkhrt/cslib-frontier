module


public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Variance

/-!
# One-Dimensional Ornstein–Uhlenbeck Heat Flow and Fokker–Planck PDE

Constructs the one-dimensional Ornstein–Uhlenbeck semigroup
`P_t f(x) = E[f(e^{-t} x + √(1 - e^{-2t}) Y)]` (`ouOp1D`), proves its Fokker–Planck PDE
`d/dt (P_t f(x)) = (P_t f)''(x) - x * (P_t f)'(x)` for bounded measurable `f : ℝ → [0, 1]`,
establishes uniform global bounds on `(P_t f)'` and `(P_t f)''`, and proves pointwise convergence
`P_t f(x) → E[f]` as `t → +∞`.

## Main definitions

* `CslibFrontier.Foundations.Probability.Gaussian.ouOp1D`: one-dimensional Ornstein–Uhlenbeck
  semigroup `P_t f(x)`.

## Main results

* `CslibFrontier.Foundations.Probability.Gaussian.hasDerivAt_ouOp1D_x`,
  `CslibFrontier.Foundations.Probability.Gaussian.hasDerivAt_deriv_ouOp1D_x`: spatial smoothness of
  `P_t f` for `t > 0`.
* `CslibFrontier.Foundations.Probability.Gaussian.hasDerivAt_ouOp1D_t`: one-dimensional
  Fokker–Planck PDE.
* `CslibFrontier.Foundations.Probability.Gaussian.abs_deriv_ouOp1D_le`,
  `CslibFrontier.Foundations.Probability.Gaussian.abs_deriv_deriv_ouOp1D_le`: uniform bounds on
  `(P_t f)'`, `(P_t f)''`.
* `CslibFrontier.Foundations.Probability.Gaussian.tendsto_ouOp1D_atTop`: `P_t f(x) → E[f]` as `t →
  +∞` (with exponential
  helpers `one_sub_exp_neg_two_pos`, `sq_exp_neg`).
-/

public section

namespace CslibFrontier.Foundations.Probability.Gaussian

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal

/-- One-dimensional Ornstein–Uhlenbeck heat kernel at time `t > 0`. -/
private noncomputable def ouKernel (t x u : ℝ) : ℝ :=
  (√(2 * π * (1 - rexp (-(2 * t)))))⁻¹ *
    rexp (-((u - rexp (-t) * x) ^ 2) / (2 * (1 - rexp (-(2 * t)))))

/-- One-dimensional Ornstein–Uhlenbeck semigroup
`P_t f(x) = E[f(e^{-t} x + √(1 - e^{-2t}) Y)]`. -/
noncomputable def ouOp1D (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) ∂gaussianReal 0 1

/-- Formula for `ouOp1D t f x`. -/
theorem ouOp1D_apply (t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ouOp1D t f x = ∫ y, f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) ∂gaussianReal 0 1 := by rfl

theorem one_sub_exp_neg_two_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - rexp (-(2 * t)) := by
  have : rexp (-(2 * t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

theorem sq_exp_neg (t : ℝ) : rexp (-t) ^ 2 = rexp (-(2 * t)) := by
  rw [sq, ← Real.exp_add]; congr 1; ring

private theorem ouKernel_nonneg (t x u : ℝ) : 0 ≤ ouKernel t x u := by
  unfold ouKernel; positivity

private theorem ouKernel_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) (x u : ℝ) :
    ouKernel t x u = gaussianPDFReal (rexp (-t) * x) (1 - rexp (-(2 * t))).toNNReal u := by
  have hv : 0 < 1 - rexp (-(2 * t)) := one_sub_exp_neg_two_pos ht
  unfold ouKernel gaussianPDFReal
  rw [Real.coe_toNNReal _ hv.le]

private theorem gaussianReal_map_ou {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (gaussianReal 0 1).map (fun y => rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) =
      gaussianReal (rexp (-t) * x) (1 - rexp (-(2 * t))).toNNReal := by
  have hv : 0 < 1 - rexp (-(2 * t)) := one_sub_exp_neg_two_pos ht
  have hcomp : (fun y => rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) =
      (fun s => rexp (-t) * x + s) ∘ (fun y => √(1 - rexp (-(2 * t))) * y) := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · ring
  · ext
    simp [Real.sq_sqrt hv.le, Real.coe_toNNReal _ hv.le]

private theorem ouOp1D_eq_integral_kernel {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Measurable f) (x : ℝ) :
    ouOp1D t f x = ∫ u, ouKernel t x u * f u := by
  have hv : 0 < 1 - rexp (-(2 * t)) := one_sub_exp_neg_two_pos ht
  have hv_ne : (1 - rexp (-(2 * t))).toNNReal ≠ 0 := by
    intro h
    have := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
    rw [NNReal.coe_zero, Real.coe_toNNReal _ hv.le] at this
    linarith
  unfold ouOp1D
  rw [← integral_map (by fun_prop) hf.aestronglyMeasurable, gaussianReal_map_ou ht x,
    integral_gaussianReal_eq_integral_smul hv_ne]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [smul_eq_mul, ouKernel_eq_gaussianPDFReal ht]

/-- `ouOp1D` preserves any range interval `[a, b]`. -/
theorem ouOp1D_mem_Icc {t a b : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hfab : ∀ x, f x ∈ Icc a b) (x : ℝ) :
    ouOp1D t f x ∈ Icc a b := by
  have hint : Integrable (fun y => f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y))
      (gaussianReal 0 1) :=
    Integrable.of_mem_Icc a b (hf.comp (by fun_prop)).aemeasurable
      (ae_of_all _ fun _ => hfab _)
  refine ⟨?_, ?_⟩
  · calc a = ∫ _y, a ∂gaussianReal 0 1 := by simp
      _ ≤ ouOp1D t f x := integral_mono (integrable_const a) hint fun y => (hfab _).1
  · calc ouOp1D t f x ≤ ∫ _y, b ∂gaussianReal 0 1 :=
          integral_mono hint (integrable_const b) fun y => (hfab _).2
      _ = b := by simp

private noncomputable def ouKernelDx (t x u : ℝ) : ℝ :=
  (rexp (-t) * (u - rexp (-t) * x) / (1 - rexp (-(2 * t)))) * ouKernel t x u

private noncomputable def ouKernelDxx (t x u : ℝ) : ℝ :=
  ((rexp (-t) * (u - rexp (-t) * x) / (1 - rexp (-(2 * t)))) ^ 2 -
    rexp (-(2 * t)) / (1 - rexp (-(2 * t)))) * ouKernel t x u

private noncomputable def ouKernelDt (t x u : ℝ) : ℝ :=
  ouKernelDxx t x u - x * ouKernelDx t x u

private theorem hasDerivAt_ouKernel_x {t : ℝ} (ht : 0 < t) (x u : ℝ) :
    HasDerivAt (fun x' => ouKernel t x' u) (ouKernelDx t x u) x := by
  have hv : 0 < 1 - rexp (-(2 * t)) := one_sub_exp_neg_two_pos ht
  unfold ouKernelDx ouKernel
  have hw : HasDerivAt (fun x' => u - rexp (-t) * x') (-(rexp (-t))) x := by
    have h1 : HasDerivAt (fun x' => rexp (-t) * x') (rexp (-t)) x := by
      simpa using (hasDerivAt_id x).const_mul (rexp (-t))
    simpa using (hasDerivAt_const x u).fun_sub h1
  have hsq : HasDerivAt (fun x' => (u - rexp (-t) * x') ^ 2)
      (2 * (u - rexp (-t) * x) ^ (2 - 1) * (-(rexp (-t)))) x := hw.pow 2
  have hexp_arg : HasDerivAt
      (fun x' => -((u - rexp (-t) * x') ^ 2) / (2 * (1 - rexp (-(2 * t)))))
      (-(2 * (u - rexp (-t) * x) ^ (2 - 1) * (-(rexp (-t)))) /
        (2 * (1 - rexp (-(2 * t))))) x :=
    hsq.fun_neg.div_const _
  refine ((hexp_arg.exp).const_mul (√(2 * π * (1 - rexp (-(2 * t)))))⁻¹).congr_deriv ?_
  have hv_ne : 1 - rexp (-(2 * t)) ≠ 0 := hv.ne'
  simp only [Nat.reduceSub, pow_one]
  field_simp [hv_ne]

private theorem hasDerivAt_ouKernelDx_x {t : ℝ} (ht : 0 < t) (x u : ℝ) :
    HasDerivAt (fun x' => ouKernelDx t x' u) (ouKernelDxx t x u) x := by
  have hv : 0 < 1 - rexp (-(2 * t)) := one_sub_exp_neg_two_pos ht
  unfold ouKernelDx ouKernelDxx
  have hw : HasDerivAt (fun x' => u - rexp (-t) * x') (-(rexp (-t))) x := by
    have h1 : HasDerivAt (fun x' => rexp (-t) * x') (rexp (-t)) x := by
      simpa using (hasDerivAt_id x).const_mul (rexp (-t))
    simpa using (hasDerivAt_const x u).fun_sub h1
  have hlin : HasDerivAt (fun x' => rexp (-t) * (u - rexp (-t) * x') / (1 - rexp (-(2 * t))))
      (rexp (-t) * (-(rexp (-t))) / (1 - rexp (-(2 * t)))) x :=
    (hw.const_mul (rexp (-t))).div_const _
  refine (hlin.mul (hasDerivAt_ouKernel_x ht x u)).congr_deriv ?_
  unfold ouKernelDx
  rw [← sq_exp_neg t]
  have hv_ne : 1 - rexp (-(2 * t)) ≠ 0 := hv.ne'
  field_simp [hv_ne]
  ring

private theorem hasDerivAt_ouKernel_t {t : ℝ} (ht : 0 < t) (x u : ℝ) :
    HasDerivAt (fun t' => ouKernel t' x u) (ouKernelDt t x u) t := by
  have hv : 0 < 1 - rexp (-(2 * t)) := one_sub_exp_neg_two_pos ht
  have hv_ne : 1 - rexp (-(2 * t)) ≠ 0 := hv.ne'
  have hpi : 0 < 2 * π * (1 - rexp (-(2 * t))) := by positivity
  have hsqrt_ne : √(2 * π * (1 - rexp (-(2 * t)))) ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hs : HasDerivAt (fun t' => rexp (-t')) (-(rexp (-t))) t := by
    simpa using (hasDerivAt_id t).fun_neg.exp
  have hs2 : HasDerivAt (fun t' => rexp (-(2 * t'))) (-2 * rexp (-(2 * t))) t := by
    have h1 : HasDerivAt (fun t' => -(2 * t')) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).fun_neg
    simpa [mul_comm] using h1.exp
  have hv_d : HasDerivAt (fun t' => 1 - rexp (-(2 * t'))) (2 * rexp (-(2 * t))) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hs2
  have hsqrt_d : HasDerivAt (fun t' => √(2 * π * (1 - rexp (-(2 * t')))))
      (1 / (2 * √(2 * π * (1 - rexp (-(2 * t))))) * (2 * π * (2 * rexp (-(2 * t))))) t :=
    (Real.hasDerivAt_sqrt hpi.ne').comp t (hv_d.const_mul (2 * π))
  have hpref := hsqrt_d.fun_inv hsqrt_ne
  have hw : HasDerivAt (fun t' => u - rexp (-t') * x) (rexp (-t) * x) t := by
    have h1 := hs.mul_const x
    simpa using (hasDerivAt_const t u).fun_sub h1
  have hnum : HasDerivAt (fun t' => -((u - rexp (-t') * x) ^ 2))
      (-(2 * (u - rexp (-t) * x) ^ (2 - 1) * (rexp (-t) * x))) t := (hw.pow 2).fun_neg
  have hden : HasDerivAt (fun t' => 2 * (1 - rexp (-(2 * t')))) (4 * rexp (-(2 * t))) t := by
    have h1 := hv_d.const_mul (2 : ℝ)
    convert h1 using 1
    ring
  have hexp_arg := hnum.fun_div hden (by positivity)
  refine (hpref.mul hexp_arg.exp).congr_deriv ?_
  unfold ouKernelDt ouKernelDxx ouKernelDx ouKernel
  have hsq_sqrt : √(2 * π * (1 - rexp (-(2 * t)))) ^ 2 = 2 * π * (1 - rexp (-(2 * t))) :=
    Real.sq_sqrt hpi.le
  rw [hsq_sqrt, ← sq_exp_neg t]
  simp only [Nat.reduceSub, pow_one]
  field_simp [hsqrt_ne, hv_ne, Real.pi_ne_zero]
  ring

private theorem integrable_poly_exp_neg_quarter :
    Integrable (fun u : ℝ => (1 + |u| + u ^ 2) * rexp (-(u ^ 2) / 4)) := by
  have h0 : Integrable (fun u : ℝ => rexp (-(1 / 4 : ℝ) * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h1 : Integrable (fun u : ℝ => |u| * rexp (-(1 / 4 : ℝ) * u ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num)
      (s := (1 : ℝ)) (by norm_num)
    refine h.norm.congr (ae_of_all _ fun u => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, Real.rpow_one, abs_of_pos (Real.exp_pos _)]
  have h2 : Integrable (fun u : ℝ => u ^ 2 * rexp (-(1 / 4 : ℝ) * u ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num)
      (s := (2 : ℝ)) (by norm_num)
    refine h.congr (ae_of_all _ fun u => ?_)
    dsimp only
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ((h0.add h1).add h2).congr (ae_of_all _ fun u => ?_)
  simp only [Pi.add_apply]
  rw [show -(u ^ 2) / 4 = -(1 / 4 : ℝ) * u ^ 2 by ring]
  ring

private theorem ouKernel_le_bound {a R : ℝ} (ha : 0 < a)
    {t x : ℝ} (ht : a ≤ t) (hx : |x| ≤ R) (u : ℝ) :
    ouKernel t x u ≤
      (√(2 * π * (1 - rexp (-(2 * a)))))⁻¹ * rexp (R ^ 2 / (2 * (1 - rexp (-(2 * a))))) *
        rexp (-(u ^ 2) / 4) := by
  have hva : 0 < 1 - rexp (-(2 * a)) := one_sub_exp_neg_two_pos ha
  have hvt : 0 < 1 - rexp (-(2 * t)) := one_sub_exp_neg_two_pos (lt_of_lt_of_le ha ht)
  have hva_le_vt : 1 - rexp (-(2 * a)) ≤ 1 - rexp (-(2 * t)) := by
    have : rexp (-(2 * t)) ≤ rexp (-(2 * a)) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hvt_le1 : 1 - rexp (-(2 * t)) ≤ 1 := by linarith [Real.exp_pos (-(2 * t))]
  have hs_le1 : rexp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hs_pos : 0 < rexp (-t) := Real.exp_pos _
  have hsx_le : |rexp (-t) * x| ≤ R := by
    rw [abs_mul, abs_of_pos hs_pos]
    calc rexp (-t) * |x| ≤ 1 * R := mul_le_mul hs_le1 hx (abs_nonneg _) zero_le_one
      _ = R := one_mul R
  have hsq : u ^ 2 / 2 - R ^ 2 ≤ (u - rexp (-t) * x) ^ 2 := by
    have h1 : (rexp (-t) * x) ^ 2 ≤ R ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hsx_le 2
      rwa [sq_abs] at this
    nlinarith [sq_nonneg (u - 2 * (rexp (-t) * x))]
  have hexp_le : -((u - rexp (-t) * x) ^ 2) / (2 * (1 - rexp (-(2 * t)))) ≤
      R ^ 2 / (2 * (1 - rexp (-(2 * a)))) + -(u ^ 2) / 4 := by
    have hstep1 : -((u - rexp (-t) * x) ^ 2) / (2 * (1 - rexp (-(2 * t)))) ≤
        (R ^ 2 - u ^ 2 / 2) / (2 * (1 - rexp (-(2 * t)))) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hstep2 : R ^ 2 / (2 * (1 - rexp (-(2 * t)))) ≤
        R ^ 2 / (2 * (1 - rexp (-(2 * a)))) :=
      div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) (by linarith)
    have hstep3 : u ^ 2 / 4 ≤ (u ^ 2 / 2) / (2 * (1 - rexp (-(2 * t)))) := by
      rw [div_div,
        show (2 : ℝ) * (2 * (1 - rexp (-(2 * t)))) = 4 * (1 - rexp (-(2 * t))) by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
    rw [sub_div] at hstep1
    linarith
  have hpref_le : (√(2 * π * (1 - rexp (-(2 * t)))))⁻¹ ≤
      (√(2 * π * (1 - rexp (-(2 * a)))))⁻¹ := by
    apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  unfold ouKernel
  calc (√(2 * π * (1 - rexp (-(2 * t)))))⁻¹ *
        rexp (-((u - rexp (-t) * x) ^ 2) / (2 * (1 - rexp (-(2 * t)))))
      ≤ (√(2 * π * (1 - rexp (-(2 * a)))))⁻¹ *
        rexp (R ^ 2 / (2 * (1 - rexp (-(2 * a)))) + -(u ^ 2) / 4) :=
        mul_le_mul hpref_le (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
    _ = (√(2 * π * (1 - rexp (-(2 * a)))))⁻¹ *
          rexp (R ^ 2 / (2 * (1 - rexp (-(2 * a))))) * rexp (-(u ^ 2) / 4) := by
        rw [Real.exp_add, ← mul_assoc]

/-- Combined uniform polynomial-Gaussian bound on `ouKernel`, `ouKernelDx`, `ouKernelDxx`, and
`ouKernelDt` for all `t ≥ a > 0` and `|x| ≤ R`. -/
private theorem ouKernel_all_bounds {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    {t x : ℝ} (ht : a ≤ t) (hx : |x| ≤ R) (u : ℝ) :
    let v_a := 1 - rexp (-(2 * a))
    let C0 := (√(2 * π * v_a))⁻¹ * rexp (R ^ 2 / (2 * v_a))
    let g := (1 + |u| + u ^ 2) * rexp (-(u ^ 2) / 4)
    |ouKernel t x u| ≤ C0 * g ∧
    |ouKernelDx t x u| ≤ ((1 + R) / v_a) * C0 * g ∧
    |ouKernelDxx t x u| ≤ (2 * (1 + R) ^ 2 / v_a ^ 2 + 1 / v_a) * C0 * g ∧
    |ouKernelDt t x u| ≤
      (2 * (1 + R) ^ 2 / v_a ^ 2 + 1 / v_a + R * (1 + R) / v_a) * C0 * g := by
  intro v_a C0 g
  have hva : 0 < v_a := one_sub_exp_neg_two_pos ha
  have hvt : 0 < 1 - rexp (-(2 * t)) := one_sub_exp_neg_two_pos (lt_of_lt_of_le ha ht)
  have hva_le : v_a ≤ 1 - rexp (-(2 * t)) := by
    have : rexp (-(2 * t)) ≤ rexp (-(2 * a)) := Real.exp_le_exp.mpr (by linarith); linarith
  have hK : ouKernel t x u ≤ C0 * rexp (-(u ^ 2) / 4) := ouKernel_le_bound ha ht hx u
  have hKnn : 0 ≤ ouKernel t x u := ouKernel_nonneg t x u
  have h1u : 1 ≤ 1 + |u| + u ^ 2 := by nlinarith [abs_nonneg u, sq_nonneg u]
  have hs_le1 : rexp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hs_pos : 0 < rexp (-t) := Real.exp_pos _
  have hs2_le1 : rexp (-(2 * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hw : |u - rexp (-t) * x| ≤ |u| + R := by
    calc |u - rexp (-t) * x| ≤ |u| + |rexp (-t) * x| := abs_sub _ _
      _ = |u| + rexp (-t) * |x| := by rw [abs_mul, abs_of_pos hs_pos]
      _ ≤ |u| + 1 * R := by linarith [mul_le_mul hs_le1 hx (abs_nonneg _) zero_le_one]
      _ = |u| + R := by ring
  have hw2 : (u - rexp (-t) * x) ^ 2 ≤ 2 * (1 + R) ^ 2 * (1 + |u| + u ^ 2) := by
    have h1 : (u - rexp (-t) * x) ^ 2 ≤ (|u| + R) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hw 2; rwa [sq_abs] at this
    have h2 : (|u| + R) ^ 2 ≤ 2 * (u ^ 2 + R ^ 2) := by
      nlinarith [sq_nonneg (|u| - R), sq_abs u]
    nlinarith [abs_nonneg u, sq_nonneg u]
  have hfac_x : |rexp (-t) * (u - rexp (-t) * x) / (1 - rexp (-(2 * t)))| ≤
      ((1 + R) / v_a) * (1 + |u| + u ^ 2) := by
    rw [abs_div, abs_mul, abs_of_pos hs_pos, abs_of_pos hvt]
    have h1 : rexp (-t) * |u - rexp (-t) * x| ≤ (1 + R) * (1 + |u| + u ^ 2) := by
      calc rexp (-t) * |u - rexp (-t) * x|
          ≤ 1 * (|u| + R) := mul_le_mul hs_le1 hw (abs_nonneg _) zero_le_one
        _ ≤ (1 + R) * (1 + |u| + u ^ 2) := by nlinarith [abs_nonneg u, sq_nonneg u]
    calc rexp (-t) * |u - rexp (-t) * x| / (1 - rexp (-(2 * t)))
        ≤ (1 + R) * (1 + |u| + u ^ 2) / v_a := div_le_div₀ (by positivity) h1 hva hva_le
      _ = _ := by ring
  have hfac_xx : |(rexp (-t) * (u - rexp (-t) * x) / (1 - rexp (-(2 * t)))) ^ 2 -
      rexp (-(2 * t)) / (1 - rexp (-(2 * t)))| ≤
      (2 * (1 + R) ^ 2 / v_a ^ 2 + 1 / v_a) * (1 + |u| + u ^ 2) := by
    have ht1 : (rexp (-t) * (u - rexp (-t) * x) / (1 - rexp (-(2 * t)))) ^ 2 ≤
        2 * (1 + R) ^ 2 / v_a ^ 2 * (1 + |u| + u ^ 2) := by
      rw [div_pow, mul_pow]
      have hs2 : rexp (-t) ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hs_pos.le hs_le1 2
      have hnum : rexp (-t) ^ 2 * (u - rexp (-t) * x) ^ 2 ≤
          2 * (1 + R) ^ 2 * (1 + |u| + u ^ 2) :=
        (mul_le_mul hs2 hw2 (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
      calc rexp (-t) ^ 2 * (u - rexp (-t) * x) ^ 2 / (1 - rexp (-(2 * t))) ^ 2
          ≤ 2 * (1 + R) ^ 2 * (1 + |u| + u ^ 2) / v_a ^ 2 :=
            div_le_div₀ (by positivity) hnum (sq_pos_of_pos hva)
              (pow_le_pow_left₀ hva.le hva_le 2)
        _ = _ := by ring
    have ht2 : rexp (-(2 * t)) / (1 - rexp (-(2 * t))) ≤ 1 / v_a * (1 + |u| + u ^ 2) := by
      calc rexp (-(2 * t)) / (1 - rexp (-(2 * t)))
          ≤ (1 * (1 + |u| + u ^ 2)) / v_a :=
            div_le_div₀ (by positivity) (by nlinarith) hva hva_le
        _ = _ := by ring
    calc |(rexp (-t) * (u - rexp (-t) * x) / (1 - rexp (-(2 * t)))) ^ 2 -
          rexp (-(2 * t)) / (1 - rexp (-(2 * t)))|
        ≤ |(rexp (-t) * (u - rexp (-t) * x) / (1 - rexp (-(2 * t)))) ^ 2| +
          |rexp (-(2 * t)) / (1 - rexp (-(2 * t)))| := abs_sub _ _
      _ = (rexp (-t) * (u - rexp (-t) * x) / (1 - rexp (-(2 * t)))) ^ 2 +
          rexp (-(2 * t)) / (1 - rexp (-(2 * t))) := by
          rw [abs_of_nonneg (sq_nonneg _),
            abs_of_nonneg (div_nonneg (Real.exp_pos _).le hvt.le)]
      _ ≤ _ := by linarith
  have hb0 : |ouKernel t x u| ≤ C0 * g := by
    rw [abs_of_nonneg hKnn]
    have hC0 : 0 ≤ C0 := by positivity
    exact hK.trans (by dsimp only [g]; nlinarith [Real.exp_pos (-(u ^ 2) / 4)])
  have hb1 : |ouKernelDx t x u| ≤ ((1 + R) / v_a) * C0 * g := by
    rw [ouKernelDx, abs_mul, abs_of_nonneg hKnn]
    calc |rexp (-t) * (u - rexp (-t) * x) / (1 - rexp (-(2 * t)))| * ouKernel t x u
        ≤ ((1 + R) / v_a * (1 + |u| + u ^ 2)) * (C0 * rexp (-(u ^ 2) / 4)) :=
          mul_le_mul hfac_x hK hKnn (by positivity)
      _ = ((1 + R) / v_a) * C0 * g := by dsimp only [g]; ring
  have hb2 : |ouKernelDxx t x u| ≤ (2 * (1 + R) ^ 2 / v_a ^ 2 + 1 / v_a) * C0 * g := by
    rw [ouKernelDxx, abs_mul, abs_of_nonneg hKnn]
    calc |(rexp (-t) * (u - rexp (-t) * x) / (1 - rexp (-(2 * t)))) ^ 2 -
          rexp (-(2 * t)) / (1 - rexp (-(2 * t)))| * ouKernel t x u
        ≤ ((2 * (1 + R) ^ 2 / v_a ^ 2 + 1 / v_a) * (1 + |u| + u ^ 2)) *
            (C0 * rexp (-(u ^ 2) / 4)) := mul_le_mul hfac_xx hK hKnn (by positivity)
      _ = (2 * (1 + R) ^ 2 / v_a ^ 2 + 1 / v_a) * C0 * g := by dsimp only [g]; ring
  have hb3 : |ouKernelDt t x u| ≤
      (2 * (1 + R) ^ 2 / v_a ^ 2 + 1 / v_a + R * (1 + R) / v_a) * C0 * g := by
    calc |ouKernelDt t x u|
        ≤ |ouKernelDxx t x u| + |x * ouKernelDx t x u| := abs_sub _ _
      _ = |ouKernelDxx t x u| + |x| * |ouKernelDx t x u| := by rw [abs_mul]
      _ ≤ (2 * (1 + R) ^ 2 / v_a ^ 2 + 1 / v_a) * C0 * g +
          R * (((1 + R) / v_a) * C0 * g) :=
          add_le_add hb2 (mul_le_mul hx hb1 (abs_nonneg _) hR)
      _ = _ := by ring
  exact ⟨hb0, hb1, hb2, hb3⟩

private theorem hasDerivAt_ouOp1D_x_kernel {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ u, f u ∈ Icc 0 1) (x : ℝ) :
    HasDerivAt (ouOp1D t f) (∫ u, ouKernelDx t x u * f u) x := by
  let R := |x| + 1
  have hR : 0 ≤ R := by positivity
  have hv : 0 < 1 - rexp (-(2 * t)) := one_sub_exp_neg_two_pos ht
  let C0 := (√(2 * π * (1 - rexp (-(2 * t)))))⁻¹ * rexp (R ^ 2 / (2 * (1 - rexp (-(2 * t)))))
  let M := ((1 + R) / (1 - rexp (-(2 * t)))) * C0
  have hball : ∀ x' ∈ Metric.ball x 1, |x'| ≤ R := fun x' hx' => by
    rw [Metric.mem_ball, Real.dist_eq] at hx'
    have htri : |x'| ≤ |x' - x| + |x| := by simpa [sub_add_cancel] using abs_add_le (x' - x) x
    linarith
  have hf1 : ∀ u, |f u| ≤ 1 := fun u => by rw [abs_of_nonneg (hf01 u).1]; exact (hf01 u).2
  have hmeas_F : ∀ x', AEStronglyMeasurable (fun u => ouKernel t x' u * f u) volume := fun x' =>
    ((by unfold ouKernel; fun_prop :
      Measurable fun u => ouKernel t x' u).mul hf).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (fun u => ouKernelDx t x u * f u) volume :=
    ((by unfold ouKernelDx ouKernel; fun_prop :
      Measurable fun u => ouKernelDx t x u).mul hf).aestronglyMeasurable
  have hint_F : Integrable (fun u => ouKernel t x u * f u) volume :=
    (integrable_poly_exp_neg_quarter.const_mul C0).mono' (hmeas_F x) (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hf1 u) (abs_nonneg _)).trans_eq (mul_one _) |>.trans
        (ouKernel_all_bounds ht hR le_rfl (by simp [R]) u).1)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall hmeas_F) hint_F hmeas_F'
    (ae_of_all _ fun u x' hx' => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hf1 u) (abs_nonneg _)).trans_eq (mul_one _) |>.trans
        (ouKernel_all_bounds ht hR le_rfl (hball x' hx') u).2.1)
    (integrable_poly_exp_neg_quarter.const_mul M)
    (ae_of_all _ fun u x' _ => (hasDerivAt_ouKernel_x ht x' u).mul_const (f u))).2
  exact hd.congr_of_eventuallyEq
    (Eventually.of_forall fun x' => ouOp1D_eq_integral_kernel ht hf x')

/-- `ouOp1D t f` is everywhere differentiable for `t > 0`. -/
theorem differentiable_ouOp1D {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ u, f u ∈ Icc 0 1) :
    Differentiable ℝ (ouOp1D t f) :=
  fun x => (hasDerivAt_ouOp1D_x_kernel ht hf hf01 x).differentiableAt

private theorem hasDerivAt_deriv_ouOp1D_x_kernel {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ u, f u ∈ Icc 0 1) (x : ℝ) :
    HasDerivAt (deriv (ouOp1D t f)) (∫ u, ouKernelDxx t x u * f u) x := by
  let R := |x| + 1
  have hR : 0 ≤ R := by positivity
  let v_t := 1 - rexp (-(2 * t))
  let C0 := (√(2 * π * v_t))⁻¹ * rexp (R ^ 2 / (2 * v_t))
  let M1 := ((1 + R) / v_t) * C0
  let M2 := (2 * (1 + R) ^ 2 / v_t ^ 2 + 1 / v_t) * C0
  have hball : ∀ x' ∈ Metric.ball x 1, |x'| ≤ R := fun x' hx' => by
    rw [Metric.mem_ball, Real.dist_eq] at hx'
    have htri : |x'| ≤ |x' - x| + |x| := by simpa [sub_add_cancel] using abs_add_le (x' - x) x
    linarith
  have hf1 : ∀ u, |f u| ≤ 1 := fun u => by rw [abs_of_nonneg (hf01 u).1]; exact (hf01 u).2
  have hmeas_F : ∀ x', AEStronglyMeasurable (fun u => ouKernelDx t x' u * f u) volume :=
    fun x' =>
      ((by unfold ouKernelDx ouKernel; fun_prop :
        Measurable fun u => ouKernelDx t x' u).mul hf).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (fun u => ouKernelDxx t x u * f u) volume :=
    ((by unfold ouKernelDxx ouKernel; fun_prop :
      Measurable fun u => ouKernelDxx t x u).mul hf).aestronglyMeasurable
  have hint_F : Integrable (fun u => ouKernelDx t x u * f u) volume :=
    (integrable_poly_exp_neg_quarter.const_mul M1).mono' (hmeas_F x) (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hf1 u) (abs_nonneg _)).trans_eq (mul_one _) |>.trans
        (ouKernel_all_bounds ht hR le_rfl (by simp [R]) u).2.1)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall hmeas_F) hint_F hmeas_F'
    (ae_of_all _ fun u x' hx' => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hf1 u) (abs_nonneg _)).trans_eq (mul_one _) |>.trans
        (ouKernel_all_bounds ht hR le_rfl (hball x' hx') u).2.2.1)
    (integrable_poly_exp_neg_quarter.const_mul M2)
    (ae_of_all _ fun u x' _ => (hasDerivAt_ouKernelDx_x ht x' u).mul_const (f u))).2
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun x' =>
    (hasDerivAt_ouOp1D_x_kernel ht hf hf01 x').deriv)

/-- `deriv (ouOp1D t f)` is everywhere differentiable for `t > 0`. -/
theorem differentiable_deriv_ouOp1D {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ u, f u ∈ Icc 0 1) :
    Differentiable ℝ (deriv (ouOp1D t f)) :=
  fun x => (hasDerivAt_deriv_ouOp1D_x_kernel ht hf hf01 x).differentiableAt

/-- **1D Fokker–Planck PDE**: `d/dt (P_t f(x)) = (P_t f)''(x) - x * (P_t f)'(x)` for `t > 0`. -/
theorem hasDerivAt_ouOp1D_t {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ u, f u ∈ Icc 0 1) (x : ℝ) :
    HasDerivAt (fun t' => ouOp1D t' f x)
      (deriv (deriv (ouOp1D t f)) x - x * deriv (ouOp1D t f) x) t := by
  let a := t / 2
  have ha : 0 < a := by positivity
  let R := |x|
  have hR : 0 ≤ R := abs_nonneg x
  let v_a := 1 - rexp (-(2 * a))
  let C0 := (√(2 * π * v_a))⁻¹ * rexp (R ^ 2 / (2 * v_a))
  let M1 := ((1 + R) / v_a) * C0
  let M2 := (2 * (1 + R) ^ 2 / v_a ^ 2 + 1 / v_a) * C0
  let M3 := (2 * (1 + R) ^ 2 / v_a ^ 2 + 1 / v_a + R * (1 + R) / v_a) * C0
  have hball : ∀ t' ∈ Metric.ball t a, a ≤ t' := fun t' ht' => by
    rw [Metric.mem_ball, Real.dist_eq] at ht'
    have := (abs_lt.mp ht').1; dsimp only [a] at *; linarith
  have hf1 : ∀ u, |f u| ≤ 1 := fun u => by rw [abs_of_nonneg (hf01 u).1]; exact (hf01 u).2
  have hmeas_F : ∀ t', AEStronglyMeasurable (fun u => ouKernel t' x u * f u) volume := fun t' =>
    ((by unfold ouKernel; fun_prop :
      Measurable fun u => ouKernel t' x u).mul hf).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (fun u => ouKernelDt t x u * f u) volume :=
    ((by unfold ouKernelDt ouKernelDxx ouKernelDx ouKernel; fun_prop :
      Measurable fun u => ouKernelDt t x u).mul hf).aestronglyMeasurable
  have hint_F : Integrable (fun u => ouKernel t x u * f u) volume :=
    (integrable_poly_exp_neg_quarter.const_mul C0).mono' (hmeas_F t) (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hf1 u) (abs_nonneg _)).trans_eq (mul_one _) |>.trans
        (ouKernel_all_bounds ha hR (by dsimp only [a]; linarith) le_rfl u).1)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t ha)
    (Eventually.of_forall hmeas_F) hint_F hmeas_F'
    (ae_of_all _ fun u t' ht' => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hf1 u) (abs_nonneg _)).trans_eq (mul_one _) |>.trans
        (ouKernel_all_bounds ha hR (hball t' ht') le_rfl u).2.2.2)
    (integrable_poly_exp_neg_quarter.const_mul M3)
    (ae_of_all _ fun u t' ht' =>
      (hasDerivAt_ouKernel_t (lt_of_lt_of_le ha (hball t' ht')) x u).mul_const (f u))).2
  have hcongr : (fun t' => ouOp1D t' f x) =ᶠ[𝓝 t] fun t' => ∫ u, ouKernel t' x u * f u :=
    Filter.mem_of_superset (Metric.ball_mem_nhds t ha) fun t' ht' =>
      ouOp1D_eq_integral_kernel (lt_of_lt_of_le ha (hball t' ht')) hf x
  have hd' := hd.congr_of_eventuallyEq hcongr
  have hint_dx : Integrable (fun u => ouKernelDx t x u * f u) volume :=
    (integrable_poly_exp_neg_quarter.const_mul M1).mono'
      ((by unfold ouKernelDx ouKernel; fun_prop :
        Measurable fun u => ouKernelDx t x u).mul hf).aestronglyMeasurable
      (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hf1 u) (abs_nonneg _)).trans_eq (mul_one _) |>.trans
          (ouKernel_all_bounds ha hR (by dsimp only [a]; linarith) le_rfl u).2.1)
  have hint_dxx : Integrable (fun u => ouKernelDxx t x u * f u) volume :=
    (integrable_poly_exp_neg_quarter.const_mul M2).mono'
      ((by unfold ouKernelDxx ouKernel; fun_prop :
        Measurable fun u => ouKernelDxx t x u).mul hf).aestronglyMeasurable
      (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hf1 u) (abs_nonneg _)).trans_eq (mul_one _) |>.trans
          (ouKernel_all_bounds ha hR (by dsimp only [a]; linarith) le_rfl u).2.2.1)
  have hEq : (∫ u, ouKernelDt t x u * f u) =
      deriv (deriv (ouOp1D t f)) x - x * deriv (ouOp1D t f) x := by
    rw [(hasDerivAt_deriv_ouOp1D_x_kernel ht hf hf01 x).deriv,
      (hasDerivAt_ouOp1D_x_kernel ht hf hf01 x).deriv,
      ← integral_const_mul, ← integral_sub hint_dxx (hint_dx.const_mul x)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only; unfold ouKernelDt; ring
  exact hEq ▸ hd'

/-! ### Uniform global bounds on spatial derivatives `(P_t f)'` and `(P_t f)''` -/

/-- Uniform bound on `|(P_t f)'(x)|` for `t > 0` and `[0, 1]`-valued measurable `f`. -/
theorem abs_deriv_ouOp1D_le {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ u, f u ∈ Icc 0 1) (x : ℝ) :
    |deriv (ouOp1D t f) x| ≤ (√(1 - rexp (-(2 * t))))⁻¹ * ∫ y : ℝ, |y| ∂gaussianReal 0 1 := by
  have hv : 0 < 1 - rexp (-(2 * t)) := one_sub_exp_neg_two_pos ht
  have hv_ne : (1 - rexp (-(2 * t))).toNNReal ≠ 0 := by
    intro h; have := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
    rw [NNReal.coe_zero, Real.coe_toNNReal _ hv.le] at this; linarith
  rw [(hasDerivAt_ouOp1D_x_kernel ht hf hf01 x).deriv]
  have hrew : (∫ u, ouKernelDx t x u * f u) =
      ∫ y, (rexp (-t) / √(1 - rexp (-(2 * t)))) * y *
        f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) ∂gaussianReal 0 1 := by
    have hg_meas : Measurable (fun u => (rexp (-t) * (u - rexp (-t) * x) /
        (1 - rexp (-(2 * t)))) * f u) := (by fun_prop : Measurable _).mul hf
    have h1 : (∫ u, ouKernelDx t x u * f u) =
        ∫ u, (rexp (-t) * (u - rexp (-t) * x) / (1 - rexp (-(2 * t)))) * f u
          ∂gaussianReal (rexp (-t) * x) (1 - rexp (-(2 * t))).toNNReal := by
      rw [integral_gaussianReal_eq_integral_smul hv_ne]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only; rw [smul_eq_mul, ← ouKernel_eq_gaussianPDFReal ht, ouKernelDx]; ring
    rw [h1, ← gaussianReal_map_ou ht x, integral_map (by fun_prop) hg_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have hne : √(1 - rexp (-(2 * t))) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have hsub : rexp (-t) * x + √(1 - rexp (-(2 * t))) * y - rexp (-t) * x =
        √(1 - rexp (-(2 * t))) * y := by ring
    rw [hsub]
    have hdiv : √(1 - rexp (-(2 * t))) / (1 - rexp (-(2 * t))) =
        (√(1 - rexp (-(2 * t))))⁻¹ := by
      rw [div_eq_iff hv.ne', inv_mul_eq_div, eq_div_iff hne]
      exact Real.mul_self_sqrt hv.le
    calc rexp (-t) * (√(1 - rexp (-(2 * t))) * y) / (1 - rexp (-(2 * t))) *
            f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y)
        = rexp (-t) * (√(1 - rexp (-(2 * t))) / (1 - rexp (-(2 * t)))) * y *
            f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) := by ring
      _ = rexp (-t) * (√(1 - rexp (-(2 * t))))⁻¹ * y *
            f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) := by rw [hdiv]
      _ = rexp (-t) / √(1 - rexp (-(2 * t))) * y *
            f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) := by rw [div_eq_mul_inv]
  rw [hrew]
  have hint_abs : Integrable (fun y : ℝ => |y|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
  have hbound : ∀ y, ‖(rexp (-t) / √(1 - rexp (-(2 * t)))) * y *
      f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y)‖ ≤ (√(1 - rexp (-(2 * t))))⁻¹ * |y| := by
    intro y
    have hs1 : rexp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hs0 : 0 < rexp (-t) := Real.exp_pos _
    have hf1 : |f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y)| ≤ 1 := by
      rw [abs_of_nonneg (hf01 _).1]; exact (hf01 _).2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (div_pos hs0 (Real.sqrt_pos.mpr hv))]
    calc rexp (-t) / √(1 - rexp (-(2 * t))) * |y| * |f _|
        ≤ rexp (-t) / √(1 - rexp (-(2 * t))) * |y| * 1 :=
          mul_le_mul_of_nonneg_left hf1 (by positivity)
      _ ≤ (1 / √(1 - rexp (-(2 * t)))) * |y| := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hs1 (Real.sqrt_nonneg _)) (abs_nonneg y)
      _ = (√(1 - rexp (-(2 * t))))⁻¹ * |y| := by rw [one_div]
  calc |∫ y, (rexp (-t) / √(1 - rexp (-(2 * t)))) * y *
        f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) ∂gaussianReal 0 1|
      ≤ ∫ y, ‖(rexp (-t) / √(1 - rexp (-(2 * t)))) * y *
        f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y)‖ ∂gaussianReal 0 1 := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, (√(1 - rexp (-(2 * t))))⁻¹ * |y| ∂gaussianReal 0 1 :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (hint_abs.const_mul _) (ae_of_all _ hbound)
    _ = _ := integral_const_mul _ _

/-- Uniform bound on `|(P_t f)''(x)|` for `t > 0` and `[0, 1]`-valued measurable `f`. -/
theorem abs_deriv_deriv_ouOp1D_le {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ u, f u ∈ Icc 0 1) (x : ℝ) :
    |deriv (deriv (ouOp1D t f)) x| ≤ (1 - rexp (-(2 * t)))⁻¹ * 2 := by
  have hv : 0 < 1 - rexp (-(2 * t)) := one_sub_exp_neg_two_pos ht
  have hv_ne : (1 - rexp (-(2 * t))).toNNReal ≠ 0 := by
    intro h; have := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
    rw [NNReal.coe_zero, Real.coe_toNNReal _ hv.le] at this; linarith
  rw [(hasDerivAt_deriv_ouOp1D_x_kernel ht hf hf01 x).deriv]
  have hrew : (∫ u, ouKernelDxx t x u * f u) =
      ∫ y, (rexp (-(2 * t)) / (1 - rexp (-(2 * t)))) * (y ^ 2 - 1) *
        f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) ∂gaussianReal 0 1 := by
    have hg_meas : Measurable (fun u => ((rexp (-t) * (u - rexp (-t) * x) /
        (1 - rexp (-(2 * t)))) ^ 2 - rexp (-(2 * t)) / (1 - rexp (-(2 * t)))) * f u) :=
      (by fun_prop : Measurable _).mul hf
    have h1 : (∫ u, ouKernelDxx t x u * f u) =
        ∫ u, ((rexp (-t) * (u - rexp (-t) * x) / (1 - rexp (-(2 * t)))) ^ 2 -
            rexp (-(2 * t)) / (1 - rexp (-(2 * t)))) * f u
          ∂gaussianReal (rexp (-t) * x) (1 - rexp (-(2 * t))).toNNReal := by
      rw [integral_gaussianReal_eq_integral_smul hv_ne]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only; rw [smul_eq_mul, ← ouKernel_eq_gaussianPDFReal ht, ouKernelDxx]; ring
    rw [h1, ← gaussianReal_map_ou ht x, integral_map (by fun_prop) hg_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have hsq : √(1 - rexp (-(2 * t))) ^ 2 = 1 - rexp (-(2 * t)) := Real.sq_sqrt hv.le
    have hsub : rexp (-t) * x + √(1 - rexp (-(2 * t))) * y - rexp (-t) * x =
        √(1 - rexp (-(2 * t))) * y := by ring
    rw [hsub]
    have hcoeff : (rexp (-t) * (√(1 - rexp (-(2 * t))) * y) / (1 - rexp (-(2 * t)))) ^ 2 -
        rexp (-(2 * t)) / (1 - rexp (-(2 * t))) =
        rexp (-(2 * t)) / (1 - rexp (-(2 * t))) * (y ^ 2 - 1) := by
      rw [div_pow, mul_pow, mul_pow, sq_exp_neg, hsq]
      field_simp [hv.ne']
    rw [hcoeff]
  rw [hrew]
  have hsq_int : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hint_y2 : Integrable (fun y : ℝ => y ^ 2 + 1) (gaussianReal 0 1) :=
    hsq_int.add (integrable_const 1)
  have hint_sq : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
    simpa [integral_id_gaussianReal] using hvar
  have hint_val : ∫ y : ℝ, (y ^ 2 + 1) ∂gaussianReal 0 1 = 2 := by
    rw [integral_add hsq_int (integrable_const 1), hint_sq]
    norm_num
  have hbound : ∀ y, ‖(rexp (-(2 * t)) / (1 - rexp (-(2 * t)))) * (y ^ 2 - 1) *
      f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y)‖ ≤
      (1 - rexp (-(2 * t)))⁻¹ * (y ^ 2 + 1) := by
    intro y
    have hs1 : rexp (-(2 * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hs0 : 0 < rexp (-(2 * t)) := Real.exp_pos _
    have hf1 : |f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y)| ≤ 1 := by
      rw [abs_of_nonneg (hf01 _).1]; exact (hf01 _).2
    have hy : |y ^ 2 - 1| ≤ y ^ 2 + 1 := by
      calc |y ^ 2 - 1| ≤ |y ^ 2| + |1| := abs_sub _ _
        _ = y ^ 2 + 1 := by rw [abs_of_nonneg (sq_nonneg y), abs_one]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (div_pos hs0 hv)]
    calc rexp (-(2 * t)) / (1 - rexp (-(2 * t))) * |y ^ 2 - 1| * |f _|
        ≤ rexp (-(2 * t)) / (1 - rexp (-(2 * t))) * |y ^ 2 - 1| * 1 :=
          mul_le_mul_of_nonneg_left hf1 (by positivity)
      _ ≤ (1 / (1 - rexp (-(2 * t)))) * (y ^ 2 + 1) := by
          rw [mul_one]
          exact mul_le_mul (div_le_div_of_nonneg_right hs1 hv.le) hy (abs_nonneg _) (by positivity)
      _ = (1 - rexp (-(2 * t)))⁻¹ * (y ^ 2 + 1) := by rw [one_div]
  calc |∫ y, (rexp (-(2 * t)) / (1 - rexp (-(2 * t)))) * (y ^ 2 - 1) *
        f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) ∂gaussianReal 0 1|
      ≤ ∫ y, ‖(rexp (-(2 * t)) / (1 - rexp (-(2 * t)))) * (y ^ 2 - 1) *
        f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y)‖ ∂gaussianReal 0 1 := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, (1 - rexp (-(2 * t)))⁻¹ * (y ^ 2 + 1) ∂gaussianReal 0 1 :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (hint_y2.const_mul _) (ae_of_all _ hbound)
    _ = (1 - rexp (-(2 * t)))⁻¹ * 2 := by rw [integral_const_mul, hint_val]

/-- Pointwise convergence `P_t h(x) → E[h]` as `t → +∞` for `[0, 1]`-valued measurable `h`. -/
theorem tendsto_ouOp1D_atTop {h : ℝ → ℝ} (hh : Measurable h) (hh01 : ∀ u, h u ∈ Icc 0 1)
    (x : ℝ) :
    Tendsto (fun t => ouOp1D t h x) atTop (𝓝 (∫ u, h u ∂gaussianReal 0 1)) := by
  let hC0 : ℝ := (√(2 * π * (1 - rexp (-(2 * 1)))))⁻¹ *
    rexp (|x| ^ 2 / (2 * (1 - rexp (-(2 * 1)))))
  have hconv : Tendsto (fun t => ∫ u, ouKernel t x u * h u) atTop
      (𝓝 (∫ u, gaussianPDFReal 0 1 u * h u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => hC0 * ((1 + |u| + u ^ 2) * rexp (-(u ^ 2) / 4)))
      (Eventually.of_forall fun t =>
        ((by unfold ouKernel; fun_prop :
          Measurable fun u => ouKernel t x u).mul hh).aestronglyMeasurable)
      (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        filter_upwards with u
        have hh1 : |h u| ≤ 1 := by rw [abs_of_nonneg (hh01 u).1]; exact (hh01 u).2
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left hh1 (abs_nonneg _)).trans_eq (mul_one _) |>.trans
          (ouKernel_all_bounds zero_lt_one (abs_nonneg x) ht le_rfl u).1)
      (integrable_poly_exp_neg_quarter.const_mul hC0)
      (ae_of_all _ fun u => ?_)
    have he1 : Tendsto (fun t : ℝ => rexp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have he2 : Tendsto (fun t : ℝ => rexp (-(2 * t))) atTop (𝓝 0) := by
      have : Tendsto (fun t : ℝ => -(2 * t)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (by norm_num) tendsto_id)
      exact Real.tendsto_exp_atBot.comp this
    have hv1 : Tendsto (fun t : ℝ => 1 - rexp (-(2 * t))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub he2
    have hpref : Tendsto (fun t : ℝ => (√(2 * π * (1 - rexp (-(2 * t)))))⁻¹) atTop
        (𝓝 (√(2 * π))⁻¹) := by
      have h1 : Tendsto (fun t : ℝ => 2 * π * (1 - rexp (-(2 * t)))) atTop (𝓝 (2 * π)) := by
        simpa using tendsto_const_nhds.mul hv1
      exact (h1.sqrt).inv₀ (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp : Tendsto (fun t : ℝ =>
        rexp (-((u - rexp (-t) * x) ^ 2) / (2 * (1 - rexp (-(2 * t)))))) atTop
        (𝓝 (rexp (-(u ^ 2) / 2))) := by
      have hnum : Tendsto (fun t : ℝ => -((u - rexp (-t) * x) ^ 2)) atTop (𝓝 (-(u ^ 2))) := by
        simpa using ((tendsto_const_nhds.sub (he1.mul_const x)).pow 2).neg
      have hden : Tendsto (fun t : ℝ => 2 * (1 - rexp (-(2 * t)))) atTop (𝓝 2) := by
        simpa using tendsto_const_nhds.mul hv1
      exact Real.continuous_exp.continuousAt.tendsto.comp (hnum.div hden (by norm_num))
    have hK_lim : Tendsto (fun t => ouKernel t x u) atTop (𝓝 (gaussianPDFReal 0 1 u)) := by
      have hEq : gaussianPDFReal 0 1 u = (√(2 * π))⁻¹ * rexp (-(u ^ 2) / 2) := by
        unfold gaussianPDFReal; simp [neg_div]
      rw [hEq]; exact hpref.mul hexp
    exact hK_lim.mul_const (h u)
  have hEq_int : (∫ u, gaussianPDFReal 0 1 u * h u) = ∫ u, h u ∂gaussianReal 0 1 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; simp [smul_eq_mul]
  rw [hEq_int] at hconv
  exact hconv.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (ouOp1D_eq_integral_kernel ht hh x).symm)

end CslibFrontier.Foundations.Probability.Gaussian

end
