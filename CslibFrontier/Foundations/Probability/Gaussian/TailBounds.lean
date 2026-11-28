/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Foundations.Probability.Gaussian.CDF
public import CslibFrontier.Foundations.Probability.Gaussian.Correlated
public import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Gaussian Tail Bounds, Mills' Ratio Monotonicity, and Willink's Bivariate Tail Bound

Two-sided asymptotic bounds on the standard Gaussian upper tail $1 - \Phi(r)$, monotonicity of
Mills' ratio $R(x) = \Phi(-x) / \varphi(x)$ on $\mathbb{R}$, and Willink's upper bound on
joint upper-quadrant probabilities $\Pr[Z_1 > h \wedge Z_2 > k]$ for $\rho$-correlated standard
Gaussians (`correlatedGaussian ρ`).

## Main results

* `CslibFrontier.Foundations.Probability.gaussian_tail_le_mills`:
  $1 - \Phi(r) \le \frac{1}{\sqrt{2\pi}\, r} e^{-r^2 / 2}$ for $r > 0$.
* `CslibFrontier.Foundations.Probability.gaussian_tail_lower`:
  $\frac{1}{\sqrt{2\pi}} \left(\frac{1}{r} - \frac{1}{r^3}\right) e^{-r^2 / 2} \le 1 - \Phi(r)$ for
  $r > 0$.
* `CslibFrontier.Foundations.Probability.gaussian_tail_upper`:
  $1 - \Phi(r) \le \frac{1}{\sqrt{2\pi}} \left(\frac{1}{r} - \frac{1}{r^3} + \frac{3}{r^5}\right)
  e^{-r^2 / 2}$ for $r > 0$.
* `CslibFrontier.Foundations.Probability.antitone_millsRatio`:
  Mills' ratio $R(x) = \Phi(-x) / \varphi(x)$ is antitone on $\mathbb{R}$.
* `CslibFrontier.Foundations.Probability.bivariate_gaussian_tail`:
  Willink's upper bound for $(Z_1, Z_2) \sim \mathrm{correlatedGaussian}(\rho)$ ($0 < \rho < 1$).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace CslibFrontier.Foundations.Probability

/-- Standard Gaussian cumulative distribution function $\Phi(r) = \Pr_{g \sim N(0, 1)}[g \le r]$. -/
noncomputable abbrev stdGaussianCDF (r : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) r

/-- Standard Gaussian density $\varphi(r) = \frac{1}{\sqrt{2\pi}} e^{-r^2 / 2}$. -/
noncomputable abbrev stdGaussianPDF (r : ℝ) : ℝ :=
  gaussianPDFReal 0 1 r

private theorem stdGaussianPDF_eq (r : ℝ) :
    stdGaussianPDF r = (√(2 * π))⁻¹ * Real.exp (-r ^ 2 / 2) := by
  simp [stdGaussianPDF, gaussianPDFReal_def]

private theorem stdGaussianPDF_neg (r : ℝ) : stdGaussianPDF (-r) = stdGaussianPDF r := by
  simp [stdGaussianPDF_eq]

private theorem hasDerivAt_stdGaussianPDF (x : ℝ) :
    HasDerivAt stdGaussianPDF (-x * stdGaussianPDF x) x := by
  have heq : stdGaussianPDF = fun y ↦ (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) :=
    funext stdGaussianPDF_eq
  rw [heq]
  have hd : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1
    ring
  convert (hd.exp.const_mul (√(2 * π))⁻¹) using 1
  ring

private theorem hasDerivAt_stdGaussianCDF (x : ℝ) :
    HasDerivAt stdGaussianCDF (stdGaussianPDF x) x := by
  have hIic_sub : ∀ {a b : ℝ}, a ≤ b →
      (∫ t in Iic b, stdGaussianPDF t) - (∫ t in Iic a, stdGaussianPDF t) =
        ∫ t in Ioc a b, stdGaussianPDF t := fun {a b} hab ↦ by
    have hu : Iic a ∪ Ioc a b = Iic b := by
      ext t
      simp only [mem_union, mem_Iic, mem_Ioc]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.trans hab) And.right,
        fun h ↦ (le_or_gt t a).imp id (fun hgt ↦ ⟨hgt, h⟩)⟩
    have hd : Disjoint (Iic a) (Ioc a b) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ h1.not_gt h2.1
    have hadd := setIntegral_union hd measurableSet_Ioc
      (integrable_gaussianPDFReal 0 1).integrableOn
      (integrable_gaussianPDFReal 0 1).integrableOn (f := stdGaussianPDF)
    rw [hu] at hadd
    linarith
  have hdiff : ∀ y : ℝ, stdGaussianCDF y - stdGaussianCDF 0 =
      ∫ t in (0 : ℝ)..y, stdGaussianPDF t := fun y ↦ by
    dsimp only [stdGaussianCDF]
    rw [cdf_gaussianReal_eq_integral 0 one_ne_zero y,
      cdf_gaussianReal_eq_integral 0 one_ne_zero 0]
    rcases le_total 0 y with hy | hy
    · rw [intervalIntegral.integral_of_le hy]
      exact hIic_sub hy
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hy]
      have h := hIic_sub hy
      dsimp [stdGaussianPDF] at h ⊢
      linarith
  have heq : stdGaussianCDF = fun y ↦ stdGaussianCDF 0 + ∫ t in (0 : ℝ)..y, stdGaussianPDF t :=
    funext fun y ↦ by linarith [hdiff y]
  rw [heq]
  have hftc := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ))
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
    ((continuous_gaussianPDFReal 0 1).stronglyMeasurableAtFilter volume (𝓝 x))
    (continuous_gaussianPDFReal 0 1).continuousAt
  simpa using hftc.const_add (stdGaussianCDF 0)

private theorem one_sub_stdGaussianCDF_eq_integral_Ioi (r : ℝ) :
    1 - stdGaussianCDF r = ∫ x in Ioi r, stdGaussianPDF x := by
  have h1 : 1 - stdGaussianCDF r = (gaussianReal 0 1).real (Ioi r) := by
    rw [stdGaussianCDF, cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [h1, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Ioi r),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
      fun _ _ ↦ gaussianPDFReal_nonneg 0 1 _)]

private theorem tendsto_pow_neg_mul_stdGaussianPDF_atTop (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ (-(k : ℤ)) * stdGaussianPDF x) atTop (𝓝 0) := by
  have hpdf : Tendsto stdGaussianPDF atTop (𝓝 0) := by
    have heq : stdGaussianPDF = fun x : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) :=
      funext stdGaussianPDF_eq
    rw [heq]
    have hq : Tendsto (fun x : ℝ ↦ -x ^ 2 / 2) atTop atBot :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_neg
        (by norm_num : (-1 / 2 : ℝ) < 0) tendsto_const_nhds).congr fun x ↦ by ring
    simpa using (Real.tendsto_exp_atBot.comp hq).const_mul (√(2 * π))⁻¹
  have hpow : ∀ᶠ x : ℝ in atTop, ‖x ^ (-(k : ℤ))‖ ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [Real.norm_eq_abs, zpow_neg, abs_inv, zpow_natCast, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hx)
  refine squeeze_zero_norm' ?_ hpdf
  filter_upwards [hpow] with x hx
  rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  exact mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 x) hx

/-- **Mills' upper bound** on the standard Gaussian upper tail:
$1 - \Phi(r) \le \frac{1}{\sqrt{2\pi}\, r} e^{-r^2 / 2}$ for all $r > 0$. -/
theorem gaussian_tail_le_mills {r : ℝ} (hr : 0 < r) :
    1 - stdGaussianCDF r ≤ (√(2 * π))⁻¹ * (1 / r) * Real.exp (-r ^ 2 / 2) := by
  let g : ℝ → ℝ := fun x ↦ -(x⁻¹ * stdGaussianPDF x)
  let g' : ℝ → ℝ := fun x ↦ (1 + x ^ (-2 : ℤ)) * stdGaussianPDF x
  have hderiv : ∀ x ∈ Ioi r, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := (hr.trans hx).ne'
    have h1 := ((hasDerivAt_inv hx0).mul (hasDerivAt_stdGaussianPDF x)).neg
    refine h1.congr_deriv ?_
    have hz : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by norm_num [zpow_neg]
    dsimp [g']
    rw [hz]
    field_simp
    ring
  have htend : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (tendsto_pow_neg_mul_stdGaussianPDF_atTop 1).neg
  have hcont_r : ContinuousWithinAt g (Ici r) r := by
    have hr0 : r ≠ 0 := hr.ne'
    exact (((continuousAt_inv₀ hr0).mul
      (continuous_gaussianPDFReal 0 1).continuousAt).neg).continuousWithinAt
  have hint_g' : IntegrableOn g' (Ioi r) := by
    refine integrableOn_Ioi_deriv_of_nonneg hcont_r hderiv (fun x hx ↦ ?_) htend
    have hxpos : 0 < x := hr.trans hx
    exact mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 x)
  have hval : ∫ x in Ioi r, g' x = 0 - g r :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont_r hderiv hint_g' htend
  rw [one_sub_stdGaussianCDF_eq_integral_Ioi]
  calc ∫ x in Ioi r, stdGaussianPDF x
      ≤ ∫ x in Ioi r, g' x := by
        refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn hint_g'
          measurableSet_Ioi fun x hx ↦ ?_
        have hxpos : 0 < x := hr.trans hx
        have hpos2 : 0 ≤ x ^ (-2 : ℤ) := zpow_nonneg hxpos.le _
        dsimp [g']
        nlinarith [gaussianPDFReal_nonneg 0 1 x]
    _ = -g r := by linarith [hval]
    _ = (√(2 * π))⁻¹ * (1 / r) * Real.exp (-r ^ 2 / 2) := by
        simp only [g, neg_neg, stdGaussianPDF_eq]
        ring

/-- **Third-order lower bound** on the standard Gaussian upper tail:
$\frac{1}{\sqrt{2\pi}} \left(\frac{1}{r} - \frac{1}{r^3}\right) e^{-r^2 / 2} \le 1 - \Phi(r)$ for
all $r > 0$. -/
theorem gaussian_tail_lower {r : ℝ} (hr : 0 < r) :
    1 / √(2 * π) * (1 / r - 1 / r ^ 3) * Real.exp (-r ^ 2 / 2) ≤ 1 - stdGaussianCDF r := by
  let g : ℝ → ℝ := fun x ↦ -((x ^ (-1 : ℤ) - x ^ (-3 : ℤ)) * stdGaussianPDF x)
  let g' : ℝ → ℝ := fun x ↦ (1 - 3 * x ^ (-4 : ℤ)) * stdGaussianPDF x
  have hderiv : ∀ x ∈ Ioi r, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := (hr.trans hx).ne'
    have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ (-1 : ℤ)) ((-1 : ℤ) * x ^ (-2 : ℤ)) x :=
      hasDerivAt_zpow (-1) x (Or.inl hx0)
    have hp3 : HasDerivAt (fun y : ℝ ↦ y ^ (-3 : ℤ)) ((-3 : ℤ) * x ^ (-4 : ℤ)) x :=
      hasDerivAt_zpow (-3) x (Or.inl hx0)
    have h1 := ((hp1.sub hp3).mul (hasDerivAt_stdGaussianPDF x)).neg
    refine h1.congr_deriv ?_
    have hz1 : x ^ (-1 : ℤ) = x⁻¹ := zpow_neg_one x
    have hz2 : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by norm_num [zpow_neg]
    have hz3 : x ^ (-3 : ℤ) = (x ^ 3)⁻¹ := by norm_num [zpow_neg]
    have hz4 : x ^ (-4 : ℤ) = (x ^ 4)⁻¹ := by norm_num [zpow_neg]
    dsimp [g']
    rw [hz1, hz2, hz3, hz4]
    push_cast
    field_simp
    ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have h := (tendsto_pow_neg_mul_stdGaussianPDF_atTop 1).sub
      (tendsto_pow_neg_mul_stdGaussianPDF_atTop 3)
    simpa [g, sub_mul] using h.neg
  have hint_g' : IntegrableOn g' (Ioi r) := by
    have hb : ∀ x ∈ Ioi r, ‖g' x‖ ≤ (1 + 3 * r ^ (-4 : ℤ)) * stdGaussianPDF x := fun x hx ↦ by
      have hxpos : 0 < x := hr.trans hx
      have hle4 : x ^ (-4 : ℤ) ≤ r ^ (-4 : ℤ) := by
        rw [zpow_neg, zpow_neg]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le hx.out.le 4)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (gaussianPDFReal_nonneg 0 1 x)
      · have : 0 ≤ r ^ (-4 : ℤ) := by positivity
        linarith
      · have : 0 ≤ x ^ (-4 : ℤ) := by positivity
        linarith
    have hgm : AEStronglyMeasurable g' (volume.restrict (Ioi r)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      have hx0 : x ≠ 0 := (hr.trans hx).ne'
      exact ((continuousAt_const.sub
        (continuousAt_const.mul (continuousAt_id.zpow₀ (-4) (Or.inl hx0)))).mul
        (continuous_gaussianPDFReal 0 1).continuousAt).continuousWithinAt
    exact Integrable.mono' (((integrable_gaussianPDFReal 0 1).integrableOn).const_mul _) hgm
      ((ae_restrict_mem measurableSet_Ioi).mono hb)
  have hcont_r : ContinuousWithinAt g (Ici r) r := by
    have hr0 : r ≠ 0 := hr.ne'
    exact ((((continuousAt_id.zpow₀ (-1) (Or.inl hr0)).sub
      (continuousAt_id.zpow₀ (-3) (Or.inl hr0))).mul
      (continuous_gaussianPDFReal 0 1).continuousAt).neg).continuousWithinAt
  have hval : ∫ x in Ioi r, g' x = 0 - g r :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont_r hderiv hint_g' htend
  rw [one_sub_stdGaussianCDF_eq_integral_Ioi]
  calc 1 / √(2 * π) * (1 / r - 1 / r ^ 3) * Real.exp (-r ^ 2 / 2)
      = -g r := by
        have hz1 : r ^ (-1 : ℤ) = r⁻¹ := zpow_neg_one r
        have hz3 : r ^ (-3 : ℤ) = (r ^ 3)⁻¹ := by norm_num [zpow_neg]
        simp only [g, neg_neg, hz1, hz3, stdGaussianPDF_eq]
        ring
    _ = ∫ x in Ioi r, g' x := by linarith [hval]
    _ ≤ ∫ x in Ioi r, stdGaussianPDF x := by
        refine setIntegral_mono_on hint_g' (integrable_gaussianPDFReal 0 1).integrableOn
          measurableSet_Ioi fun x hx ↦ ?_
        have hxpos : 0 < x := hr.trans hx
        have hpos4 : 0 ≤ x ^ (-4 : ℤ) := zpow_nonneg hxpos.le _
        dsimp [g']
        nlinarith [gaussianPDFReal_nonneg 0 1 x]

/-- **Fifth-order upper bound** on the standard Gaussian upper tail:
$1 - \Phi(r) \le \frac{1}{\sqrt{2\pi}} \left(\frac{1}{r} - \frac{1}{r^3} + \frac{3}{r^5}\right)
e^{-r^2 / 2}$ for all $r > 0$. -/
theorem gaussian_tail_upper {r : ℝ} (hr : 0 < r) :
    1 - stdGaussianCDF r ≤
      1 / √(2 * π) * (1 / r - 1 / r ^ 3 + 3 / r ^ 5) * Real.exp (-r ^ 2 / 2) := by
  let g : ℝ → ℝ := fun x ↦ -((x ^ (-1 : ℤ) - x ^ (-3 : ℤ) + 3 * x ^ (-5 : ℤ)) * stdGaussianPDF x)
  let g' : ℝ → ℝ := fun x ↦ (1 + 15 * x ^ (-6 : ℤ)) * stdGaussianPDF x
  have hderiv : ∀ x ∈ Ioi r, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := (hr.trans hx).ne'
    have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ (-1 : ℤ)) ((-1 : ℤ) * x ^ (-2 : ℤ)) x :=
      hasDerivAt_zpow (-1) x (Or.inl hx0)
    have hp3 : HasDerivAt (fun y : ℝ ↦ y ^ (-3 : ℤ)) ((-3 : ℤ) * x ^ (-4 : ℤ)) x :=
      hasDerivAt_zpow (-3) x (Or.inl hx0)
    have hp5 : HasDerivAt (fun y : ℝ ↦ y ^ (-5 : ℤ)) ((-5 : ℤ) * x ^ (-6 : ℤ)) x :=
      hasDerivAt_zpow (-5) x (Or.inl hx0)
    have h1 := (((hp1.sub hp3).add (hp5.const_mul 3)).mul (hasDerivAt_stdGaussianPDF x)).neg
    refine h1.congr_deriv ?_
    have hz1 : x ^ (-1 : ℤ) = x⁻¹ := zpow_neg_one x
    have hz2 : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by norm_num [zpow_neg]
    have hz3 : x ^ (-3 : ℤ) = (x ^ 3)⁻¹ := by norm_num [zpow_neg]
    have hz4 : x ^ (-4 : ℤ) = (x ^ 4)⁻¹ := by norm_num [zpow_neg]
    have hz5 : x ^ (-5 : ℤ) = (x ^ 5)⁻¹ := by norm_num [zpow_neg]
    have hz6 : x ^ (-6 : ℤ) = (x ^ 6)⁻¹ := by norm_num [zpow_neg]
    dsimp [g']
    rw [hz1, hz2, hz3, hz4, hz5, hz6]
    push_cast
    field_simp
    ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have h := ((tendsto_pow_neg_mul_stdGaussianPDF_atTop 1).sub
      (tendsto_pow_neg_mul_stdGaussianPDF_atTop 3)).add
      ((tendsto_pow_neg_mul_stdGaussianPDF_atTop 5).const_mul 3)
    simpa [g, sub_mul, add_mul, mul_assoc] using h.neg
  have hcont_r : ContinuousWithinAt g (Ici r) r := by
    have hr0 : r ≠ 0 := hr.ne'
    exact (((((continuousAt_id.zpow₀ (-1) (Or.inl hr0)).sub
      (continuousAt_id.zpow₀ (-3) (Or.inl hr0))).add
      (continuousAt_const.mul (continuousAt_id.zpow₀ (-5) (Or.inl hr0)))).mul
      (continuous_gaussianPDFReal 0 1).continuousAt).neg).continuousWithinAt
  have hint_g' : IntegrableOn g' (Ioi r) := by
    refine integrableOn_Ioi_deriv_of_nonneg hcont_r hderiv (fun x hx ↦ ?_) htend
    have hxpos : 0 < x := hr.trans hx
    exact mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 x)
  have hval : ∫ x in Ioi r, g' x = 0 - g r :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont_r hderiv hint_g' htend
  rw [one_sub_stdGaussianCDF_eq_integral_Ioi]
  calc ∫ x in Ioi r, stdGaussianPDF x
      ≤ ∫ x in Ioi r, g' x := by
        refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn hint_g'
          measurableSet_Ioi fun x hx ↦ ?_
        have hxpos : 0 < x := hr.trans hx
        have hpos6 : 0 ≤ x ^ (-6 : ℤ) := zpow_nonneg hxpos.le _
        dsimp [g']
        nlinarith [gaussianPDFReal_nonneg 0 1 x]
    _ = -g r := by linarith [hval]
    _ = 1 / √(2 * π) * (1 / r - 1 / r ^ 3 + 3 / r ^ 5) * Real.exp (-r ^ 2 / 2) := by
        have hz1 : r ^ (-1 : ℤ) = r⁻¹ := zpow_neg_one r
        have hz3 : r ^ (-3 : ℤ) = (r ^ 3)⁻¹ := by norm_num [zpow_neg]
        have hz5 : r ^ (-5 : ℤ) = (r ^ 5)⁻¹ := by norm_num [zpow_neg]
        simp only [g, neg_neg, hz1, hz3, hz5, stdGaussianPDF_eq]
        ring

/-- Mills' ratio $R(x) := \frac{\Phi(-x)}{\varphi(x)}$ of the standard Gaussian. -/
@[expose]
noncomputable def millsRatio (x : ℝ) : ℝ :=
  stdGaussianCDF (-x) / stdGaussianPDF x

/-- **Monotonicity of Mills' ratio**: $R(x) = \Phi(-x) / \varphi(x)$ is antitone on $\mathbb{R}$. -/
theorem antitone_millsRatio : Antitone millsRatio := by
  have hderiv : ∀ x : ℝ, HasDerivAt millsRatio (x * millsRatio x - 1) x := fun x ↦ by
    have hd_num : HasDerivAt (fun y : ℝ ↦ stdGaussianCDF (-y)) (-stdGaussianPDF x) x :=
      ((hasDerivAt_stdGaussianCDF (-x)).comp x (hasDerivAt_neg x)).congr_deriv
        (by simp [stdGaussianPDF_neg])
    have hpdf_ne : stdGaussianPDF x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
    refine (hd_num.div (hasDerivAt_stdGaussianPDF x) hpdf_ne).congr_deriv ?_
    dsimp [millsRatio]
    field_simp
    ring
  have hanti : AntitoneOn millsRatio univ := by
    refine antitoneOn_of_deriv_nonpos convex_univ
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x _ ↦ ?_
    rw [(hderiv x).deriv]
    have hpdf_pos : 0 < stdGaussianPDF x := gaussianPDFReal_pos 0 1 x one_ne_zero
    rcases le_or_gt x 0 with hx | hx
    · have hphi_nonneg : 0 ≤ stdGaussianCDF (-x) := cdf_nonneg (gaussianReal 0 1) (-x)
      have hm_nonneg : 0 ≤ millsRatio x := div_nonneg hphi_nonneg hpdf_pos.le
      nlinarith
    · have htail := gaussian_tail_le_mills hx
      have hneg : stdGaussianCDF (-x) = 1 - stdGaussianCDF x := cdf_gaussianReal_neg one_ne_zero x
      have hm_le : millsRatio x ≤ 1 / x := by
        rw [millsRatio, div_le_iff₀ hpdf_pos, hneg, stdGaussianPDF_eq]
        calc 1 - stdGaussianCDF x ≤ (√(2 * π))⁻¹ * (1 / x) * Real.exp (-x ^ 2 / 2) := htail
          _ = 1 / x * ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)) := by ring
      have := mul_le_mul_of_nonneg_left hm_le hx.le
      rw [mul_one_div_cancel hx.ne'] at this
      linarith
  exact fun x y hxy ↦ hanti trivial trivial hxy

/-- **Willink's Bivariate Gaussian Tail Bound**:
for $(Z_1, Z_2) \sim \mathrm{correlatedGaussian}(\rho)$ ($0 < \rho < 1$) and any $h, k \in
\mathbb{R}$,
$\Pr[Z_1 > h \wedge Z_2 > k] \le \Phi(-h)\left(\Phi\left(\frac{\rho h - k}{\sqrt{1 - \rho^2}}\right)
+ \rho e^{(h^2 - k^2) / 2} \Phi\left(\frac{\rho k - h}{\sqrt{1 - \rho^2}}\right)\right)$.
-/
theorem bivariate_gaussian_tail {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (h k : ℝ) :
    (correlatedGaussian ρ).real {p : ℝ × ℝ | h < p.1 ∧ k < p.2} ≤
      stdGaussianCDF (-h) * (stdGaussianCDF ((ρ * h - k) / √(1 - ρ ^ 2)) +
        ρ * Real.exp ((h ^ 2 - k ^ 2) / 2) * stdGaussianCDF ((ρ * k - h) / √(1 - ρ ^ 2))) := by
  set σ : ℝ := √(1 - ρ ^ 2)
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 h1ρ
  have hσ_sq : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1ρ.le
  have hS : MeasurableSet {p : ℝ × ℝ | h < p.1 ∧ k < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hfub : (correlatedGaussian ρ).real {p : ℝ × ℝ | h < p.1 ∧ k < p.2} =
      ∫ x in Ioi h, stdGaussianPDF x * stdGaussianCDF ((ρ * x - k) / σ) := by
    have hcond : ∀ x : ℝ, (gaussianReal 0 1).real {y : ℝ | k < ρ * x + σ * y} =
        stdGaussianCDF ((ρ * x - k) / σ) := fun x ↦ by
      have hset : {y : ℝ | k < ρ * x + σ * y} = (Set.Iic ((k - ρ * x) / σ))ᶜ := by
        ext y
        simp only [mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic, not_le, div_lt_iff₀ hσ_pos]
        constructor <;> intro hy <;> linarith
      rw [hset, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
        ← cdf_gaussianReal_neg one_ne_zero]
      congr 1
      ring
    rw [measureReal_def, correlatedGaussian_def, Measure.map_apply (by fun_prop) hS,
      Measure.prod_apply (hS.preimage (by fun_prop))]
    have hslice : ∀ x : ℝ, (gaussianReal 0 1) {y : ℝ | h < x ∧ k < ρ * x + σ * y} =
        (Set.Ioi h).indicator (fun z ↦ ENNReal.ofReal (stdGaussianCDF ((ρ * z - k) / σ))) x :=
      fun x ↦ by
        by_cases hx : h < x
        · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hx), ← hcond x, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
          congr 1; ext y; simp [hx]
        · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hx)]
          have hemp : {y : ℝ | h < x ∧ k < ρ * x + σ * y} = ∅ := by ext y; simp [hx]
          rw [hemp, measure_empty]
    have hl_eq :
        (∫⁻ x, (gaussianReal 0 1)
          (Prod.mk x ⁻¹' ((fun g : ℝ × ℝ ↦ (g.1, ρ * g.1 + √(1 - ρ ^ 2) * g.2)) ⁻¹'
            {p | h < p.1 ∧ k < p.2})) ∂gaussianReal 0 1) =
        ∫⁻ x, (Set.Ioi h).indicator
          (fun z ↦ ENNReal.ofReal (stdGaussianCDF ((ρ * z - k) / σ))) x ∂gaussianReal 0 1 :=
      lintegral_congr fun x ↦ hslice x
    rw [hl_eq, lintegral_indicator measurableSet_Ioi, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      restrict_withDensity measurableSet_Ioi,
      lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF 0 1).aemeasurable
        (by fun_prop)]
    have hint_prod : IntegrableOn
        (fun x : ℝ ↦ stdGaussianPDF x * stdGaussianCDF ((ρ * x - k) / σ)) (Ioi h) := by
      refine Integrable.mono' (integrable_gaussianPDFReal 0 1).integrableOn ?_
        (ae_of_all _ fun x ↦ ?_)
      · exact ((continuous_gaussianPDFReal 0 1).mul
          ((continuous_cdf_gaussianReal 0 one_ne_zero).comp
            (((continuous_id.const_mul ρ).sub continuous_const).div_const σ))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x),
          abs_of_nonneg (cdf_nonneg _ _)]
        exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 x) (cdf_le_one _ _)
    have hcongr : ∫⁻ x in Ioi h,
          (gaussianPDF 0 1 * fun z ↦ ENNReal.ofReal (stdGaussianCDF ((ρ * z - k) / σ))) x =
        ∫⁻ x in Ioi h,
          ENNReal.ofReal (stdGaussianPDF x * stdGaussianCDF ((ρ * x - k) / σ)) := by
      refine lintegral_congr fun x ↦ ?_
      simp [Pi.mul_apply, gaussianPDF_def, stdGaussianPDF,
        ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_prod
      (ae_of_all _ fun x ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (cdf_nonneg _ _)),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
        fun x _ ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (cdf_nonneg _ _))]
  let G : ℝ → ℝ := fun x ↦
    -(stdGaussianCDF (-x) * stdGaussianCDF ((ρ * x - k) / σ) +
      stdGaussianCDF (-h) * ρ * Real.exp ((h ^ 2 - k ^ 2) / 2) * stdGaussianCDF ((ρ * k - x) / σ))
  let G' : ℝ → ℝ := fun x ↦
    stdGaussianPDF x * stdGaussianCDF ((ρ * x - k) / σ) -
      stdGaussianCDF (-x) * (ρ / σ) * stdGaussianPDF ((ρ * x - k) / σ) +
      stdGaussianCDF (-h) * (ρ / σ) * Real.exp ((h ^ 2 - k ^ 2) / 2) *
        stdGaussianPDF ((ρ * k - x) / σ)
  have hgauss_sq : ∀ x : ℝ,
      (stdGaussianCDF (-h) / stdGaussianPDF h) * stdGaussianPDF x *
        stdGaussianPDF ((ρ * x - k) / σ) =
      stdGaussianCDF (-h) * Real.exp ((h ^ 2 - k ^ 2) / 2) *
        stdGaussianPDF ((ρ * k - x) / σ) := fun x ↦ by
    have hpdf_h_ne : (√(2 * π))⁻¹ * Real.exp (-h ^ 2 / 2) ≠ 0 := by positivity
    simp only [stdGaussianPDF_eq]
    have hexp : -x ^ 2 / 2 + -((ρ * x - k) / σ) ^ 2 / 2 - (-h ^ 2 / 2) =
        (h ^ 2 - k ^ 2) / 2 + -((ρ * k - x) / σ) ^ 2 / 2 := by
      rw [div_pow, div_pow, hσ_sq]
      field_simp
      ring
    calc stdGaussianCDF (-h) / ((√(2 * π))⁻¹ * Real.exp (-h ^ 2 / 2)) *
          ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)) *
          ((√(2 * π))⁻¹ * Real.exp (-((ρ * x - k) / σ) ^ 2 / 2))
        = stdGaussianCDF (-h) * (√(2 * π))⁻¹ *
            (Real.exp (-x ^ 2 / 2) * Real.exp (-((ρ * x - k) / σ) ^ 2 / 2) /
              Real.exp (-h ^ 2 / 2)) := by
          field_simp
      _ = stdGaussianCDF (-h) * (√(2 * π))⁻¹ *
            Real.exp (-x ^ 2 / 2 + -((ρ * x - k) / σ) ^ 2 / 2 - (-h ^ 2 / 2)) := by
          rw [← Real.exp_add, ← Real.exp_sub]
      _ = stdGaussianCDF (-h) * Real.exp ((h ^ 2 - k ^ 2) / 2) *
            ((√(2 * π))⁻¹ * Real.exp (-((ρ * k - x) / σ) ^ 2 / 2)) := by
          rw [hexp, Real.exp_add]
          ring
  have hG_deriv : ∀ x ∈ Set.Ioi h, HasDerivAt G (G' x) x := fun x _ ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ stdGaussianCDF (-y)) (-stdGaussianPDF x) x :=
      ((hasDerivAt_stdGaussianCDF (-x)).comp x (hasDerivAt_neg x)).congr_deriv
        (by simp [stdGaussianPDF_neg])
    have hd2 : HasDerivAt (fun y : ℝ ↦ stdGaussianCDF ((ρ * y - k) / σ))
        (stdGaussianPDF ((ρ * x - k) / σ) * (ρ / σ)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ (ρ * y - k) / σ) (ρ / σ) x :=
        ((((hasDerivAt_id x).const_mul ρ).sub_const k).div_const σ).congr_deriv (by ring)
      exact (hasDerivAt_stdGaussianCDF ((ρ * x - k) / σ)).comp x hlin
    have hd3 : HasDerivAt (fun y : ℝ ↦ stdGaussianCDF ((ρ * k - y) / σ))
        (stdGaussianPDF ((ρ * k - x) / σ) * (-1 / σ)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ (ρ * k - y) / σ) (-1 / σ) x :=
        (((hasDerivAt_const x (ρ * k)).sub (hasDerivAt_id x)).div_const σ).congr_deriv (by ring)
      exact (hasDerivAt_stdGaussianCDF ((ρ * k - x) / σ)).comp x hlin
    refine (((hd1.mul hd2).add
      (hd3.const_mul (stdGaussianCDF (-h) * ρ * Real.exp ((h ^ 2 -
        k ^ 2) / 2)))).neg).congr_deriv ?_
    dsimp [G']
    ring
  have hG'_ge : ∀ x ∈ Set.Ioi h,
      stdGaussianPDF x * stdGaussianCDF ((ρ * x - k) / σ) ≤ G' x := fun x hx ↦ by
    have hmills : stdGaussianCDF (-x) ≤
        (stdGaussianCDF (-h) / stdGaussianPDF h) * stdGaussianPDF x := by
      have hle := antitone_millsRatio hx.out.le
      rwa [millsRatio, millsRatio, div_le_iff₀ (gaussianPDFReal_pos 0 1 x one_ne_zero)] at hle
    have hterm : stdGaussianCDF (-x) * (ρ / σ) * stdGaussianPDF ((ρ * x - k) / σ) ≤
        stdGaussianCDF (-h) * (ρ / σ) * Real.exp ((h ^ 2 - k ^ 2) / 2) *
          stdGaussianPDF ((ρ * k - x) / σ) := by
      calc stdGaussianCDF (-x) * (ρ / σ) * stdGaussianPDF ((ρ * x - k) / σ)
          ≤ ((stdGaussianCDF (-h) / stdGaussianPDF h) * stdGaussianPDF x) * (ρ / σ) *
              stdGaussianPDF ((ρ * x - k) / σ) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmills (by positivity))
              (gaussianPDFReal_nonneg 0 1 _)
        _ = (ρ / σ) * ((stdGaussianCDF (-h) / stdGaussianPDF h) * stdGaussianPDF x *
              stdGaussianPDF ((ρ * x - k) / σ)) := by ring
        _ = stdGaussianCDF (-h) * (ρ / σ) * Real.exp ((h ^ 2 - k ^ 2) / 2) *
              stdGaussianPDF ((ρ * k - x) / σ) := by
            rw [hgauss_sq x]
            ring
    dsimp [G']
    linarith
  have hG_tend : Tendsto G atTop (𝓝 0) := by
    have ht1 : Tendsto (fun x : ℝ ↦ stdGaussianCDF (-x) * stdGaussianCDF ((ρ * x - k) / σ))
        atTop (𝓝 0) := by
      have hphi0 : Tendsto (fun x : ℝ ↦ stdGaussianCDF (-x)) atTop (𝓝 0) :=
        (tendsto_cdf_atBot (gaussianReal 0 1)).comp tendsto_neg_atTop_atBot
      refine squeeze_zero (fun x ↦ mul_nonneg (cdf_nonneg _ _) (cdf_nonneg _ _))
        (fun x ↦ mul_le_of_le_one_right (cdf_nonneg _ _) (cdf_le_one _ _)) hphi0
    have ht2 : Tendsto (fun x : ℝ ↦ stdGaussianCDF ((ρ * k - x) / σ)) atTop (𝓝 0) := by
      have hlin_bot : Tendsto (fun x : ℝ ↦ (ρ * k - x) / σ) atTop atBot := by
        have h1 : Tendsto (fun x : ℝ ↦ ρ * k - x) atTop atBot :=
          (tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot).congr
            fun x ↦ (sub_eq_add_neg (ρ * k) x).symm
        exact h1.atBot_div_const hσ_pos
      exact (tendsto_cdf_atBot (gaussianReal 0 1)).comp hlin_bot
    simpa [G] using (ht1.add (ht2.const_mul
      (stdGaussianCDF (-h) * ρ * Real.exp ((h ^ 2 - k ^ 2) / 2)))).neg
  have hG_cont : Continuous G := by
    have hc := continuous_cdf_gaussianReal 0 one_ne_zero
    exact (((hc.comp continuous_neg).mul
      (hc.comp (((continuous_id.const_mul ρ).sub continuous_const).div_const σ))).add
      (continuous_const.mul
        (hc.comp ((continuous_const.sub continuous_id).div_const σ)))).neg
  have hint_G' : IntegrableOn G' (Ioi h) := by
    refine integrableOn_Ioi_deriv_of_nonneg hG_cont.continuousWithinAt hG_deriv (fun x hx ↦ ?_)
      hG_tend
    exact (mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (cdf_nonneg _ _)).trans (hG'_ge x hx)
  have hint_lhs : IntegrableOn
      (fun x : ℝ ↦ stdGaussianPDF x * stdGaussianCDF ((ρ * x - k) / σ)) (Ioi h) := by
    refine Integrable.mono' hint_G' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
    · exact ((continuous_gaussianPDFReal 0 1).mul
        ((continuous_cdf_gaussianReal 0 one_ne_zero).comp
          (((continuous_id.const_mul ρ).sub continuous_const).div_const σ))).aestronglyMeasurable
    · rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (cdf_nonneg _ _))]
      exact hG'_ge x hx
  have hval : ∫ x in Ioi h, G' x = 0 - G h :=
    integral_Ioi_of_hasDerivAt_of_tendsto hG_cont.continuousWithinAt hG_deriv hint_G' hG_tend
  rw [hfub]
  calc ∫ x in Ioi h, stdGaussianPDF x * stdGaussianCDF ((ρ * x - k) / σ)
      ≤ ∫ x in Ioi h, G' x := setIntegral_mono_on hint_lhs hint_G' measurableSet_Ioi hG'_ge
    _ = -G h := by linarith [hval]
    _ = stdGaussianCDF (-h) * (stdGaussianCDF ((ρ * h - k) / σ) +
          ρ * Real.exp ((h ^ 2 - k ^ 2) / 2) * stdGaussianCDF ((ρ * k - h) / σ)) := by
        dsimp [G]
        ring

end CslibFrontier.Foundations.Probability
