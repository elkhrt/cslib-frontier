module


public import CslibFrontier.Foundations.Probability.Gaussian.Borell
public import CslibFrontier.Foundations.Probability.Gaussian.Quadrant

import CslibFrontier.Foundations.Probability.Gaussian.Correlated
import CslibFrontier.Foundations.Probability.Gaussian.NoiseOperator
import CslibFrontier.Foundations.Probability.Gaussian.NoiseSemigroup
import CslibFrontier.Foundations.Probability.Gaussian.OrnsteinUhlenbeck
import CslibFrontier.Foundations.Probability.Gaussian.QuadrantDeriv
import CslibFrontier.Foundations.Probability.Gaussian.Quantile
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import CslibFrontier.Foundations.Probability.Gaussian.OUHeatFlow1D

/-!
# One-Dimensional Two-Function Borell Inequality and Gaussian Noise Stability Gap

Completes Borell's Isoperimetric Theorem for all finite dimensions `ι` and all `ρ ∈ [0, 1]` by
proving the one-dimensional Two-Function Borell Inequality (`TwoFunctionBorellInequality ρ (Fin 1)`)
via the Mossel–Neeman Ornstein–Uhlenbeck heat-flow method (O'Donnell, Exercise 11.29), and derives
the quantitative `√(1 - ρ)` noise-stability gap `p - Λ_ρ(p, p) ≥ c_p √(1 - ρ)` for every
`p ∈ (0, 1)`.

## Main results

* `CslibFrontier.Foundations.Probability.Gaussian.twoFunctionBorellInequality_fin_one`: the
  one-dimensional Two-Function
  Borell inequality `TwoFunctionBorellInequality ρ (Fin 1)` for all `ρ ∈ [0, 1]`.
* `CslibFrontier.Foundations.Probability.Gaussian.gaussianNoiseStability_le_gaussianQuadrant`:
  Borell's Isoperimetric
  Theorem `Stab_ρ[f] ≤ Λ_ρ(E f, E f)` in every finite dimension `ι` for all `ρ ∈ [0, 1]`.
* `CslibFrontier.Foundations.Probability.Gaussian.exists_sub_gaussianQuadrant_ge_sqrt`: quantitative
  `√(1 - ρ)` gap
  `p - Λ_ρ(p, p) ≥ c_p √(1 - ρ)` for every `p ∈ (0, 1)` and `ρ` sufficiently close to `1`.
-/

public section

namespace CslibFrontier.Foundations.Probability.Gaussian

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal

/-! ### Continuity and boundedness of `Λ_ρ` partials + bivariate Stein IBP -/

private theorem continuousOn_gaussianQuadrant_partials {ρ : ℝ} (hρ : |ρ| < 1) :
    let U : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun a => gaussianQuadrant ρ a p.2) p.1) U ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun b => gaussianQuadrant ρ p.1 b) p.2) U ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      deriv (fun a => deriv (fun a => gaussianQuadrant ρ a p.2) a) p.1) U ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) p.1) p.2) U ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      deriv (fun a => deriv (fun b => gaussianQuadrant ρ a b) p.2) p.1) U ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      deriv (fun b => deriv (fun b => gaussianQuadrant ρ p.1 b) b) p.2) U := by
  intro U
  have hQ := continuousOn_gaussianQuantile
  have hq1 : ContinuousOn (fun p : ℝ × ℝ => gaussianQuantile p.1) U :=
    hQ.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hq2 : ContinuousOn (fun p : ℝ × ℝ => gaussianQuantile p.2) U :=
    hQ.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hphi : Continuous (gaussianPDFReal 0 1) := continuous_gaussianPDFReal 0 1
  have hne : ∀ (a : ℝ), gaussianPDFReal 0 1 a ≠ 0 :=
    fun _ => (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  refine ⟨fun p hp =>
      (hasFDerivAt_deriv_gaussianQuadrant_left hρ hp.1 hp.2).continuousAt.continuousWithinAt,
    fun p hp =>
      (hasFDerivAt_deriv_gaussianQuadrant_right hρ hp.1 hp.2).continuousAt.continuousWithinAt,
    ?_, ?_, ?_, ?_⟩
  · refine ((continuousOn_const.mul ((hphi.comp_continuousOn hq1).inv₀ fun _ _ => hne _)).mul
      (hphi.comp_continuousOn ((hq2.sub (continuousOn_const.mul hq1)).div_const _))).congr
      fun p hp => (hasDerivAt_gaussianQuadrant_left_left hρ hp.1 hp.2).deriv
  · refine ((continuousOn_const.mul ((hphi.comp_continuousOn hq2).inv₀ fun _ _ => hne _)).mul
      (hphi.comp_continuousOn ((hq2.sub (continuousOn_const.mul hq1)).div_const _))).congr
      fun p hp => (hasDerivAt_gaussianQuadrant_left_right hρ hp.1 hp.2).deriv
  · refine ((continuousOn_const.mul ((hphi.comp_continuousOn hq1).inv₀ fun _ _ => hne _)).mul
      (hphi.comp_continuousOn ((hq1.sub (continuousOn_const.mul hq2)).div_const _))).congr
      fun p hp => (hasDerivAt_gaussianQuadrant_right_left hρ hp.1 hp.2).deriv
  · refine ((continuousOn_const.mul ((hphi.comp_continuousOn hq2).inv₀ fun _ _ => hne _)).mul
      (hphi.comp_continuousOn ((hq1.sub (continuousOn_const.mul hq2)).div_const _))).congr
      fun p hp => (hasDerivAt_gaussianQuadrant_right_right hρ hp.1 hp.2).deriv

private theorem exists_bound_deriv_gaussianQuadrant {ρ δ : ℝ} (hρ : |ρ| < 1) (hδ0 : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ α ∈ Icc δ (1 - δ), ∀ β ∈ Icc δ (1 - δ),
      |deriv (fun a => gaussianQuadrant ρ a β) α| ≤ M ∧
      |deriv (fun b => gaussianQuadrant ρ α b) β| ≤ M ∧
      |deriv (fun a => deriv (fun a => gaussianQuadrant ρ a β) a) α| ≤ M ∧
      |deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) α) β| ≤ M ∧
      |deriv (fun a => deriv (fun b => gaussianQuadrant ρ a b) β) α| ≤ M ∧
      |deriv (fun b => deriv (fun b => gaussianQuadrant ρ α b) b) β| ≤ M := by
  let K : Set (ℝ × ℝ) := Icc δ (1 - δ) ×ˢ Icc δ (1 - δ)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ Ioo 0 1 ×ˢ Ioo 0 1 := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  obtain ⟨hc1, hc2, hc11, hc12, hc21, hc22⟩ := continuousOn_gaussianQuadrant_partials hρ
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (hc1.mono hsub)
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn (hc2.mono hsub)
  obtain ⟨M11, hM11⟩ := hK.exists_bound_of_continuousOn (hc11.mono hsub)
  obtain ⟨M12, hM12⟩ := hK.exists_bound_of_continuousOn (hc12.mono hsub)
  obtain ⟨M21, hM21⟩ := hK.exists_bound_of_continuousOn (hc21.mono hsub)
  obtain ⟨M22, hM22⟩ := hK.exists_bound_of_continuousOn (hc22.mono hsub)
  refine ⟨max 0 (max M1 (max M2 (max M11 (max M12 (max M21 M22))))), le_max_left _ _,
    fun α hα β hβ => ?_⟩
  have hp : (α, β) ∈ K := ⟨hα, hβ⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Real.norm_eq_abs _ ▸ hM1 (α, β) hp).trans (by simp [le_max_iff])
  · exact (Real.norm_eq_abs _ ▸ hM2 (α, β) hp).trans (by simp [le_max_iff])
  · exact (Real.norm_eq_abs _ ▸ hM11 (α, β) hp).trans (by simp [le_max_iff])
  · exact (Real.norm_eq_abs _ ▸ hM12 (α, β) hp).trans (by simp [le_max_iff])
  · exact (Real.norm_eq_abs _ ▸ hM21 (α, β) hp).trans (by simp [le_max_iff])
  · exact (Real.norm_eq_abs _ ▸ hM22 (α, β) hp).trans (by simp [le_max_iff])

/-- Bivariate Gaussian integration by parts in the first coordinate: for smooth
`ft, gt : ℝ → (0, 1)` with bounded first and second derivatives and bounded `Λ_ρ` partials,
`E[Λ₁(ft X, gt Y) (X ft'(X) - ft''(X))] = E[ft'(X) (Λ₁₁ ft'(X) + ρ Λ₁₂ gt'(Y))]`. -/
private theorem bivariate_stein_ibp_left {ρ : ℝ} (hρ : |ρ| < 1) {ft gt : ℝ → ℝ}
    {M C1 C2 : ℝ} (hM0 : 0 ≤ M) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hft_d : Differentiable ℝ ft) (hft_dd : Differentiable ℝ (deriv ft))
    (hgt_d : Differentiable ℝ gt) (hgt_dd : Differentiable ℝ (deriv gt))
    (hft_Ioo : ∀ x, ft x ∈ Ioo 0 1) (hgt_Ioo : ∀ y, gt y ∈ Ioo 0 1)
    (hft1_le : ∀ x, |deriv ft x| ≤ C1) (hft2_le : ∀ x, |deriv (deriv ft) x| ≤ C2)
    (hgt1_le : ∀ y, |deriv gt y| ≤ C1)
    (hΛ1_le : ∀ x y, |deriv (fun a => gaussianQuadrant ρ a (gt y)) (ft x)| ≤ M)
    (hΛ11_le : ∀ x y,
      |deriv (fun a => deriv (fun a => gaussianQuadrant ρ a (gt y)) a) (ft x)| ≤ M)
    (hΛ12_le : ∀ x y,
      |deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) (ft x)) (gt y)| ≤ M) :
    ∫ p, deriv (fun a => gaussianQuadrant ρ a (gt p.2)) (ft p.1) *
        (p.1 * deriv ft p.1 - deriv (deriv ft) p.1) ∂correlatedGaussian ρ =
      ∫ p, deriv ft p.1 *
        (deriv (fun a => deriv (fun a => gaussianQuadrant ρ a (gt p.2)) a) (ft p.1) *
            deriv ft p.1 +
          ρ * deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) (ft p.1)) (gt p.2) *
            deriv gt p.2) ∂correlatedGaussian ρ := by
  let Λ1 : ℝ → ℝ → ℝ := fun α β => deriv (fun a => gaussianQuadrant ρ a β) α
  let Λ11 : ℝ → ℝ → ℝ := fun α β => deriv (fun a => Λ1 a β) α
  let Λ12 : ℝ → ℝ → ℝ := fun α β => deriv (fun b => Λ1 α b) β
  obtain ⟨hc1, _, hc11, hc12, _, _⟩ := continuousOn_gaussianQuadrant_partials hρ
  have hpair_cont : Continuous (fun p : ℝ × ℝ => (ft p.1, gt p.2)) :=
    (hft_d.continuous.comp continuous_fst).prodMk (hgt_d.continuous.comp continuous_snd)
  have hpair_in : ∀ p : ℝ × ℝ, (ft p.1, gt p.2) ∈ Ioo 0 1 ×ˢ Ioo 0 1 := fun p =>
    ⟨hft_Ioo p.1, hgt_Ioo p.2⟩
  have hm_Λ1 : Continuous (fun p : ℝ × ℝ => Λ1 (ft p.1) (gt p.2)) :=
    hc1.comp_continuous hpair_cont hpair_in
  have hm_Λ11 : Continuous (fun p : ℝ × ℝ => Λ11 (ft p.1) (gt p.2)) :=
    hc11.comp_continuous hpair_cont hpair_in
  have hm_Λ12 : Continuous (fun p : ℝ × ℝ => Λ12 (ft p.1) (gt p.2)) :=
    hc12.comp_continuous hpair_cont hpair_in
  have hm_lhs : Measurable (fun p : ℝ × ℝ =>
      Λ1 (ft p.1) (gt p.2) * (p.1 * deriv ft p.1 - deriv (deriv ft) p.1)) :=
    hm_Λ1.measurable.mul ((measurable_fst.mul
      (hft_dd.continuous.measurable.comp measurable_fst)).sub
      ((measurable_deriv (deriv ft)).comp measurable_fst))
  have hm_rhs : Measurable (fun p : ℝ × ℝ =>
      deriv ft p.1 * (Λ11 (ft p.1) (gt p.2) * deriv ft p.1 +
        ρ * Λ12 (ft p.1) (gt p.2) * deriv gt p.2)) :=
    (hft_dd.continuous.measurable.comp measurable_fst).mul
      ((hm_Λ11.measurable.mul (hft_dd.continuous.measurable.comp measurable_fst)).add
        ((measurable_const.mul hm_Λ12.measurable).mul
          (hgt_dd.continuous.measurable.comp measurable_snd)))
  let φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, ρ * q.1 + √(1 - ρ ^ 2) * q.2)
  have hφ_m : Measurable φ := by fun_prop
  have hprod_int1 : Integrable (fun q : ℝ × ℝ =>
      Λ1 (ft (φ q).1) (gt (φ q).2) * ((φ q).1 * deriv ft (φ q).1 - deriv (deriv ft) (φ q).1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have hdom : Integrable (fun q : ℝ × ℝ => M * (C1 * |q.1| + C2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      ((((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm.comp_fst
        (gaussianReal 0 1)).const_mul C1 |>.add (integrable_const C2)).const_mul M
    refine hdom.mono' (hm_lhs.comp hφ_m).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hb : |q.1 * deriv ft q.1 - deriv (deriv ft) q.1| ≤ C1 * |q.1| + C2 := by
      calc |q.1 * deriv ft q.1 - deriv (deriv ft) q.1|
          ≤ |q.1 * deriv ft q.1| + |deriv (deriv ft) q.1| := abs_sub _ _
        _ = |q.1| * |deriv ft q.1| + |deriv (deriv ft) q.1| := by rw [abs_mul]
        _ ≤ |q.1| * C1 + C2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hft1_le q.1) (abs_nonneg _)) (hft2_le q.1)
        _ = C1 * |q.1| + C2 := by ring
    exact mul_le_mul (hΛ1_le _ _) hb (abs_nonneg _) hM0
  have hprod_int2 : Integrable (fun q : ℝ × ℝ =>
      deriv ft (φ q).1 * (Λ11 (ft (φ q).1) (gt (φ q).2) * deriv ft (φ q).1 +
        ρ * Λ12 (ft (φ q).1) (gt (φ q).2) * deriv gt (φ q).2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine (integrable_const (C1 * (M * C1 + M * C1))).mono'
      (hm_rhs.comp hφ_m).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h2 : |Λ11 (ft (φ q).1) (gt (φ q).2) * deriv ft (φ q).1 +
        ρ * Λ12 (ft (φ q).1) (gt (φ q).2) * deriv gt (φ q).2| ≤ M * C1 + M * C1 := by
      calc |Λ11 (ft (φ q).1) (gt (φ q).2) * deriv ft (φ q).1 +
            ρ * Λ12 (ft (φ q).1) (gt (φ q).2) * deriv gt (φ q).2|
          ≤ |Λ11 (ft (φ q).1) (gt (φ q).2) * deriv ft (φ q).1| +
            |ρ * Λ12 (ft (φ q).1) (gt (φ q).2) * deriv gt (φ q).2| := abs_add_le _ _
        _ = |Λ11 (ft (φ q).1) (gt (φ q).2)| * |deriv ft (φ q).1| +
            |ρ| * |Λ12 (ft (φ q).1) (gt (φ q).2)| * |deriv gt (φ q).2| := by
            simp only [abs_mul]
        _ ≤ M * C1 + 1 * M * C1 :=
            add_le_add (mul_le_mul (hΛ11_le _ _) (hft1_le _) (abs_nonneg _) hM0)
              (mul_le_mul (mul_le_mul hρ.le (hΛ12_le _ _) (abs_nonneg _) zero_le_one)
                (hgt1_le _) (abs_nonneg _) (by positivity))
        _ = M * C1 + M * C1 := by ring
    exact mul_le_mul (hft1_le _) h2 (abs_nonneg _) hC1
  rw [correlatedGaussian_def, integral_map hφ_m.aemeasurable hm_lhs.aestronglyMeasurable,
    integral_map hφ_m.aemeasurable hm_rhs.aestronglyMeasurable,
    integral_prod_symm _ hprod_int1, integral_prod_symm _ hprod_int2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  let Gz : ℝ → ℝ := fun x => Λ1 (ft x) (gt (ρ * x + √(1 - ρ ^ 2) * z))
  have hGz_deriv : ∀ x, HasDerivAt Gz
      (Λ11 (ft x) (gt (ρ * x + √(1 - ρ ^ 2) * z)) * deriv ft x +
        ρ * Λ12 (ft x) (gt (ρ * x + √(1 - ρ ^ 2) * z)) *
          deriv gt (ρ * x + √(1 - ρ ^ 2) * z)) x := fun x => by
    let y := ρ * x + √(1 - ρ ^ 2) * z
    have hF := hasFDerivAt_deriv_gaussianQuadrant_left hρ (hft_Ioo x) (hgt_Ioo y)
    have hy' : HasDerivAt (fun x' => ρ * x' + √(1 - ρ ^ 2) * z) ρ x := by
      simpa using ((hasDerivAt_id x).const_mul ρ).add_const (√(1 - ρ ^ 2) * z)
    have hpair' :=
      (hft_d x).hasDerivAt.hasFDerivAt.prodMk ((hgt_d y).hasDerivAt.comp x hy').hasFDerivAt
    have hc := (hF.comp x hpair').hasDerivAt
    refine hc.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', add_apply, smul_apply, smul_eq_mul, Λ11, Λ12, Λ1]
    rw [(hasDerivAt_gaussianQuadrant_left_left hρ (hft_Ioo x) (hgt_Ioo y)).deriv,
      (hasDerivAt_gaussianQuadrant_left_right hρ (hft_Ioo x) (hgt_Ioo y)).deriv]
    ring
  have hGz_d : Differentiable ℝ Gz := fun x => (hGz_deriv x).differentiableAt
  have hGz'_le : ∀ x, |deriv Gz x| ≤ M * C1 + M * C1 := fun x => by
    rw [(hGz_deriv x).deriv]
    calc |Λ11 (ft x) (gt (ρ * x + √(1 - ρ ^ 2) * z)) * deriv ft x +
          ρ * Λ12 (ft x) (gt (ρ * x + √(1 - ρ ^ 2) * z)) *
            deriv gt (ρ * x + √(1 - ρ ^ 2) * z)|
        ≤ |Λ11 (ft x) (gt (ρ * x + √(1 - ρ ^ 2) * z)) * deriv ft x| +
          |ρ * Λ12 (ft x) (gt (ρ * x + √(1 - ρ ^ 2) * z)) *
            deriv gt (ρ * x + √(1 - ρ ^ 2) * z)| := abs_add_le _ _
      _ = |Λ11 (ft x) (gt (ρ * x + √(1 - ρ ^ 2) * z))| * |deriv ft x| +
          |ρ| * |Λ12 (ft x) (gt (ρ * x + √(1 - ρ ^ 2) * z))| *
            |deriv gt (ρ * x + √(1 - ρ ^ 2) * z)| := by simp only [abs_mul]
      _ ≤ M * C1 + 1 * M * C1 :=
          add_le_add (mul_le_mul (hΛ11_le _ _) (hft1_le _) (abs_nonneg _) hM0)
            (mul_le_mul (mul_le_mul hρ.le (hΛ12_le _ _) (abs_nonneg _) zero_le_one)
              (hgt1_le _) (abs_nonneg _) (by positivity))
      _ = M * C1 + M * C1 := by ring
  have h1 : Integrable (fun x => deriv ft x * Gz x) (gaussianReal 0 1) :=
    (integrable_const (C1 * M)).mono'
      (hft_dd.continuous.mul hGz_d.continuous).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hft1_le x) (hΛ1_le x _) (abs_nonneg _) hC1)
  have h2 : Integrable (fun x => x * deriv ft x * Gz x) (gaussianReal 0 1) :=
    ((((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm).const_mul
        (C1 * M)).mono'
      (((continuous_id.mul hft_dd.continuous).mul hGz_d.continuous).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |x| * |deriv ft x| * |Gz x| ≤ |x| * C1 * M :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hft1_le x) (abs_nonneg x))
                (hΛ1_le x _) (abs_nonneg _) (by positivity)
          _ = C1 * M * |x| := by ring)
  have h3 : Integrable (fun x => deriv (deriv ft) x * Gz x) (gaussianReal 0 1) :=
    (integrable_const (C2 * M)).mono'
      ((measurable_deriv (deriv ft)).mul hGz_d.continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hft2_le x) (hΛ1_le x _) (abs_nonneg _) hC2)
  have h4 : Integrable (fun x => deriv ft x * deriv Gz x) (gaussianReal 0 1) :=
    (integrable_const (C1 * (M * C1 + M * C1))).mono'
      (hft_dd.continuous.measurable.mul (measurable_deriv Gz)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hft1_le x) (hGz'_le x) (abs_nonneg _) hC1)
  have hstein := integral_mul_deriv_sub_deriv_deriv_mul_gaussianReal hft_dd hGz_d h1 h2 h3 h4
  calc ∫ x, Λ1 (ft x) (gt (ρ * x + √(1 - ρ ^ 2) * z)) *
          (x * deriv ft x - deriv (deriv ft) x) ∂gaussianReal 0 1
      = ∫ x, (x * deriv ft x - deriv (deriv ft) x) * Gz x ∂gaussianReal 0 1 :=
        integral_congr_ae (ae_of_all _ fun x => by dsimp only [Gz]; ring)
    _ = ∫ x, deriv ft x * deriv Gz x ∂gaussianReal 0 1 := hstein
    _ = ∫ x, deriv ft x * (Λ11 (ft x) (gt (ρ * x + √(1 - ρ ^ 2) * z)) * deriv ft x +
          ρ * Λ12 (ft x) (gt (ρ * x + √(1 - ρ ^ 2) * z)) *
            deriv gt (ρ * x + √(1 - ρ ^ 2) * z)) ∂gaussianReal 0 1 :=
        integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [(hGz_deriv x).deriv])

/-- **1D Two-Function Borell Inequality for strictly interior functions
`f, g : ℝ → [δ, 1 - δ]`**. -/
private theorem twoFunctionBorell_1d_interior {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ0 : 0 < δ) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfδ : ∀ x, f x ∈ Icc δ (1 - δ)) (hgδ : ∀ x, g x ∈ Icc δ (1 - δ)) :
    ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ ≤
      gaussianQuadrant ρ (∫ x, f x ∂gaussianReal 0 1) (∫ x, g x ∂gaussianReal 0 1) := by
  have hρ_abs : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ1⟩
  have hf01 : ∀ x, f x ∈ Icc 0 1 := fun x => ⟨by linarith [(hfδ x).1], by linarith [(hfδ x).2]⟩
  have hg01 : ∀ x, g x ∈ Icc 0 1 := fun x => ⟨by linarith [(hgδ x).1], by linarith [(hgδ x).2]⟩
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_gaussianQuadrant hρ_abs hδ0
  obtain ⟨hc1, hc2, hc11, hc12, hc21, hc22⟩ := continuousOn_gaussianQuadrant_partials hρ_abs
  let H : ℝ → ℝ := fun t =>
    ∫ p, gaussianQuadrant ρ (ouOp1D t f p.1) (ouOp1D t g p.2) ∂correlatedGaussian ρ
  have hmp1 : MeasurePreserving Prod.fst (correlatedGaussian ρ) (gaussianReal 0 1) :=
    ⟨measurable_fst, correlatedGaussian_map_fst ρ⟩
  have hmp2 : MeasurePreserving Prod.snd (correlatedGaussian ρ) (gaussianReal 0 1) :=
    ⟨measurable_snd, correlatedGaussian_map_snd hρ_abs.le⟩
  have hmpS : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))
      (correlatedGaussian ρ) (correlatedGaussian ρ) :=
    ⟨MeasurableEquiv.prodComm.measurable, correlatedGaussian_map_swap hρ_abs.le⟩
  -- Step 1: For every `t > 0`, `H` has a nonnegative derivative.
  have hH_deriv : ∀ t > 0, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt H d t := by
    intro t ht
    let a := t / 2
    have ha : 0 < a := by positivity
    have hva : 0 < 1 - rexp (-(2 * a)) := one_sub_exp_neg_two_pos ha
    let Iabs := ∫ y : ℝ, |y| ∂gaussianReal 0 1
    have hIabs_nn : 0 ≤ Iabs := integral_nonneg fun _ => abs_nonneg _
    let C1 := (√(1 - rexp (-(2 * a))))⁻¹ * Iabs
    let C2 := (1 - rexp (-(2 * a)))⁻¹ * 2
    have hC1_nn : 0 ≤ C1 := by positivity
    have hC2_nn : 0 ≤ C2 := by positivity
    let F' : ℝ → ℝ × ℝ → ℝ := fun t' p =>
      deriv (fun α => gaussianQuadrant ρ α (ouOp1D t' g p.2)) (ouOp1D t' f p.1) *
        (deriv (deriv (ouOp1D t' f)) p.1 - p.1 * deriv (ouOp1D t' f) p.1) +
      deriv (fun β => gaussianQuadrant ρ (ouOp1D t' f p.1) β) (ouOp1D t' g p.2) *
        (deriv (deriv (ouOp1D t' g)) p.2 - p.2 * deriv (ouOp1D t' g) p.2)
    have hball : ∀ t' ∈ Metric.ball t a, a ≤ t' := fun t' ht' => by
      rw [Metric.mem_ball, Real.dist_eq] at ht'
      have := (abs_lt.mp ht').1; dsimp only [a] at *; linarith
    have hpt_deriv : ∀ p : ℝ × ℝ, ∀ t' ∈ Metric.ball t a,
        HasDerivAt (fun s => gaussianQuadrant ρ (ouOp1D s f p.1) (ouOp1D s g p.2))
          (F' t' p) t' := fun p t' ht' => by
      have ht'p : 0 < t' := lt_of_lt_of_le ha (hball t' ht')
      have hf_I := ouOp1D_mem_Icc hf hfδ p.1 (t := t')
      have hg_I := ouOp1D_mem_Icc hg hgδ p.2 (t := t')
      have hf_in : ouOp1D t' f p.1 ∈ Ioo 0 1 := ⟨by linarith [hf_I.1], by linarith [hf_I.2]⟩
      have hg_in : ouOp1D t' g p.2 ∈ Ioo 0 1 := ⟨by linarith [hg_I.1], by linarith [hg_I.2]⟩
      have hpair' := (hasDerivAt_ouOp1D_t ht'p hf hf01 p.1).hasFDerivAt.prodMk
        (hasDerivAt_ouOp1D_t ht'p hg hg01 p.2).hasFDerivAt
      have hcomp := ((hasFDerivAt_gaussianQuadrant hρ_abs hf_in hg_in).comp t' hpair').hasDerivAt
      refine hcomp.congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_mul, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', add_apply, smul_apply, smul_eq_mul, F',
        deriv_gaussianQuadrant_left hρ_abs hf_in hg_in,
        deriv_gaussianQuadrant_right hρ_abs hf_in hg_in]
    have hdom : ∀ p : ℝ × ℝ, ∀ t' ∈ Metric.ball t a,
        ‖F' t' p‖ ≤ M * (2 * C2 + C1 * (|p.1| + |p.2|)) := fun p t' ht' => by
      have hat' : a ≤ t' := hball t' ht'
      have ht'p : 0 < t' := lt_of_lt_of_le ha hat'
      have hva_le : 1 - rexp (-(2 * a)) ≤ 1 - rexp (-(2 * t')) := by
        have : rexp (-(2 * t')) ≤ rexp (-(2 * a)) := Real.exp_le_exp.mpr (by linarith); linarith
      have hfI : ouOp1D t' f p.1 ∈ Icc δ (1 - δ) := ouOp1D_mem_Icc hf hfδ p.1
      have hgI : ouOp1D t' g p.2 ∈ Icc δ (1 - δ) := ouOp1D_mem_Icc hg hgδ p.2
      have hdf1 : |deriv (ouOp1D t' f) p.1| ≤ C1 :=
        (abs_deriv_ouOp1D_le ht'p hf hf01 p.1).trans <|
          mul_le_mul_of_nonneg_right
            (inv_anti₀ (Real.sqrt_pos.mpr hva) (Real.sqrt_le_sqrt hva_le)) hIabs_nn
      have hdg1 : |deriv (ouOp1D t' g) p.2| ≤ C1 :=
        (abs_deriv_ouOp1D_le ht'p hg hg01 p.2).trans <|
          mul_le_mul_of_nonneg_right
            (inv_anti₀ (Real.sqrt_pos.mpr hva) (Real.sqrt_le_sqrt hva_le)) hIabs_nn
      have hdf2 : |deriv (deriv (ouOp1D t' f)) p.1| ≤ C2 :=
        (abs_deriv_deriv_ouOp1D_le ht'p hf hf01 p.1).trans <|
          mul_le_mul_of_nonneg_right (inv_anti₀ hva hva_le) (by norm_num)
      have hdg2 : |deriv (deriv (ouOp1D t' g)) p.2| ≤ C2 :=
        (abs_deriv_deriv_ouOp1D_le ht'p hg hg01 p.2).trans <|
          mul_le_mul_of_nonneg_right (inv_anti₀ hva hva_le) (by norm_num)
      have hb1 : |deriv (deriv (ouOp1D t' f)) p.1 - p.1 * deriv (ouOp1D t' f) p.1| ≤
          C2 + C1 * |p.1| := by
        calc |deriv (deriv (ouOp1D t' f)) p.1 - p.1 * deriv (ouOp1D t' f) p.1|
            ≤ |deriv (deriv (ouOp1D t' f)) p.1| + |p.1 * deriv (ouOp1D t' f) p.1| := abs_sub _ _
          _ = |deriv (deriv (ouOp1D t' f)) p.1| + |p.1| * |deriv (ouOp1D t' f) p.1| := by
              rw [abs_mul]
          _ ≤ C2 + |p.1| * C1 :=
              add_le_add hdf2 (mul_le_mul_of_nonneg_left hdf1 (abs_nonneg _))
          _ = C2 + C1 * |p.1| := by ring
      have hb2 : |deriv (deriv (ouOp1D t' g)) p.2 - p.2 * deriv (ouOp1D t' g) p.2| ≤
          C2 + C1 * |p.2| := by
        calc |deriv (deriv (ouOp1D t' g)) p.2 - p.2 * deriv (ouOp1D t' g) p.2|
            ≤ |deriv (deriv (ouOp1D t' g)) p.2| + |p.2 * deriv (ouOp1D t' g) p.2| := abs_sub _ _
          _ = |deriv (deriv (ouOp1D t' g)) p.2| + |p.2| * |deriv (ouOp1D t' g) p.2| := by
              rw [abs_mul]
          _ ≤ C2 + |p.2| * C1 :=
              add_le_add hdg2 (mul_le_mul_of_nonneg_left hdg1 (abs_nonneg _))
          _ = C2 + C1 * |p.2| := by ring
      rw [Real.norm_eq_abs]
      calc |F' t' p|
          ≤ |deriv (fun α => gaussianQuadrant ρ α (ouOp1D t' g p.2)) (ouOp1D t' f p.1) *
              (deriv (deriv (ouOp1D t' f)) p.1 - p.1 * deriv (ouOp1D t' f) p.1)| +
            |deriv (fun β => gaussianQuadrant ρ (ouOp1D t' f p.1) β) (ouOp1D t' g p.2) *
              (deriv (deriv (ouOp1D t' g)) p.2 - p.2 * deriv (ouOp1D t' g) p.2)| := abs_add_le _ _
        _ = |deriv (fun α => gaussianQuadrant ρ α (ouOp1D t' g p.2)) (ouOp1D t' f p.1)| *
              |deriv (deriv (ouOp1D t' f)) p.1 - p.1 * deriv (ouOp1D t' f) p.1| +
            |deriv (fun β => gaussianQuadrant ρ (ouOp1D t' f p.1) β) (ouOp1D t' g p.2)| *
              |deriv (deriv (ouOp1D t' g)) p.2 - p.2 * deriv (ouOp1D t' g) p.2| := by
            simp only [abs_mul]
        _ ≤ M * (C2 + C1 * |p.1|) + M * (C2 + C1 * |p.2|) :=
            add_le_add (mul_le_mul (hM _ hfI _ hgI).1 hb1 (abs_nonneg _) hM0)
              (mul_le_mul (hM _ hfI _ hgI).2.1 hb2 (abs_nonneg _) hM0)
        _ = M * (2 * C2 + C1 * (|p.1| + |p.2|)) := by ring
    have hint_bound : Integrable (fun p : ℝ × ℝ => M * (2 * C2 + C1 * (|p.1| + |p.2|)))
        (correlatedGaussian ρ) := by
      have habs_int : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
        ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
      exact ((integrable_const (2 * C2)).add
        (((hmp1.integrable_comp_of_integrable habs_int).add
          (hmp2.integrable_comp_of_integrable habs_int)).const_mul C1)).const_mul M
    have hcont_ou : ∀ (s : ℝ) (hs : 0 < s) (h : ℝ → ℝ), Measurable h → (∀ u, h u ∈ Icc 0 1) →
        Continuous (ouOp1D s h) := fun s hs h hh hh01 =>
      (differentiable_ouOp1D hs hh hh01).continuous
    have hmeas_F : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable
        (fun p : ℝ × ℝ => gaussianQuadrant ρ (ouOp1D s f p.1) (ouOp1D s g p.2))
        (correlatedGaussian ρ) := by
      filter_upwards [Metric.ball_mem_nhds t ha] with s hs
      have hsp : 0 < s := lt_of_lt_of_le ha (hball s hs)
      exact ((measurable_gaussianQuadrant hρ_abs.le).comp
        (((hcont_ou s hsp f hf hf01).measurable.comp measurable_fst).prodMk
          ((hcont_ou s hsp g hg hg01).measurable.comp measurable_snd))).aestronglyMeasurable
    have hint_F : Integrable
        (fun p : ℝ × ℝ => gaussianQuadrant ρ (ouOp1D t f p.1) (ouOp1D t g p.2))
        (correlatedGaussian ρ) :=
      Integrable.of_mem_Icc 0 1 (hmeas_F.self_of_nhds).aemeasurable
        (ae_of_all _ fun _ => ⟨gaussianQuadrant_nonneg _ _ _, gaussianQuadrant_le_one _ _ _⟩)
    let ft := ouOp1D t f
    let gt := ouOp1D t g
    have hft_I : ∀ x, ft x ∈ Icc δ (1 - δ) := fun x => ouOp1D_mem_Icc hf hfδ x
    have hgt_I : ∀ y, gt y ∈ Icc δ (1 - δ) := fun y => ouOp1D_mem_Icc hg hgδ y
    have hft_Ioo : ∀ x, ft x ∈ Ioo 0 1 := fun x =>
      ⟨by linarith [(hft_I x).1], by linarith [(hft_I x).2]⟩
    have hgt_Ioo : ∀ y, gt y ∈ Ioo 0 1 := fun y =>
      ⟨by linarith [(hgt_I y).1], by linarith [(hgt_I y).2]⟩
    have hft_d : Differentiable ℝ ft := differentiable_ouOp1D ht hf hf01
    have hft_dd : Differentiable ℝ (deriv ft) := differentiable_deriv_ouOp1D ht hf hf01
    have hgt_d : Differentiable ℝ gt := differentiable_ouOp1D ht hg hg01
    have hgt_dd : Differentiable ℝ (deriv gt) := differentiable_deriv_ouOp1D ht hg hg01
    have hva_t : 1 - rexp (-(2 * a)) ≤ 1 - rexp (-(2 * t)) := by
      have : rexp (-(2 * t)) ≤ rexp (-(2 * a)) := Real.exp_le_exp.mpr (by dsimp only [a]; linarith)
      linarith
    have hft1_le : ∀ x, |deriv ft x| ≤ C1 := fun x =>
      (abs_deriv_ouOp1D_le ht hf hf01 x).trans <|
        mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.sqrt_pos.mpr hva) (Real.sqrt_le_sqrt hva_t)) hIabs_nn
    have hgt1_le : ∀ y, |deriv gt y| ≤ C1 := fun y =>
      (abs_deriv_ouOp1D_le ht hg hg01 y).trans <|
        mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.sqrt_pos.mpr hva) (Real.sqrt_le_sqrt hva_t)) hIabs_nn
    have hft2_le : ∀ x, |deriv (deriv ft) x| ≤ C2 := fun x =>
      (abs_deriv_deriv_ouOp1D_le ht hf hf01 x).trans <|
        mul_le_mul_of_nonneg_right (inv_anti₀ hva hva_t) (by norm_num)
    have hgt2_le : ∀ y, |deriv (deriv gt) y| ≤ C2 := fun y =>
      (abs_deriv_deriv_ouOp1D_le ht hg hg01 y).trans <|
        mul_le_mul_of_nonneg_right (inv_anti₀ hva hva_t) (by norm_num)
    have hpair_cont : Continuous (fun p : ℝ × ℝ => (ft p.1, gt p.2)) :=
      (hft_d.continuous.comp continuous_fst).prodMk (hgt_d.continuous.comp continuous_snd)
    have hpair_in : ∀ p : ℝ × ℝ, (ft p.1, gt p.2) ∈ Ioo 0 1 ×ˢ Ioo 0 1 := fun p =>
      ⟨hft_Ioo p.1, hgt_Ioo p.2⟩
    have hm_t1 : Measurable (fun p : ℝ × ℝ =>
        deriv (fun α => gaussianQuadrant ρ α (gt p.2)) (ft p.1) *
          (deriv (deriv ft) p.1 - p.1 * deriv ft p.1)) :=
      (hc1.comp_continuous hpair_cont hpair_in).measurable.mul
        (((measurable_deriv (deriv ft)).comp measurable_fst).sub
          (measurable_fst.mul (hft_dd.continuous.measurable.comp measurable_fst)))
    have hm_t2 : Measurable (fun p : ℝ × ℝ =>
        deriv (fun β => gaussianQuadrant ρ (ft p.1) β) (gt p.2) *
          (deriv (deriv gt) p.2 - p.2 * deriv gt p.2)) :=
      (hc2.comp_continuous hpair_cont hpair_in).measurable.mul
        (((measurable_deriv (deriv gt)).comp measurable_snd).sub
          (measurable_snd.mul (hgt_dd.continuous.measurable.comp measurable_snd)))
    have hHd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t ha)
      hmeas_F hint_F (hm_t1.add hm_t2).aestronglyMeasurable (ae_of_all _ hdom) hint_bound
      (ae_of_all _ hpt_deriv)).2
    have hIBP1 := bivariate_stein_ibp_left hρ_abs hM0 hC1_nn hC2_nn hft_d hft_dd hgt_d hgt_dd
      hft_Ioo hgt_Ioo hft1_le hft2_le hgt1_le
      (fun x y => (hM _ (hft_I x) _ (hgt_I y)).1)
      (fun x y => (hM _ (hft_I x) _ (hgt_I y)).2.2.1)
      (fun x y => (hM _ (hft_I x) _ (hgt_I y)).2.2.2.1)
    have hIBP2_swap := bivariate_stein_ibp_left hρ_abs hM0 hC1_nn hC2_nn hgt_d hgt_dd hft_d hft_dd
      hgt_Ioo hft_Ioo hgt1_le hgt2_le hft1_le
      (fun y x => (hM _ (hgt_I y) _ (hft_I x)).1)
      (fun y x => (hM _ (hgt_I y) _ (hft_I x)).2.2.1)
      (fun y x => (hM _ (hgt_I y) _ (hft_I x)).2.2.2.1)
    have hIBP2 : ∫ p, deriv (fun b => gaussianQuadrant ρ (ft p.1) b) (gt p.2) *
          (p.2 * deriv gt p.2 - deriv (deriv gt) p.2) ∂correlatedGaussian ρ =
        ∫ p, deriv gt p.2 *
          (deriv (fun b => deriv (fun b => gaussianQuadrant ρ (ft p.1) b) b) (gt p.2) *
              deriv gt p.2 +
            ρ * deriv (fun a => deriv (fun b => gaussianQuadrant ρ a b) (gt p.2)) (ft p.1) *
              deriv ft p.1) ∂correlatedGaussian ρ := by
      have hL := (hmpS.integral_comp' (g := fun p : ℝ × ℝ =>
        deriv (fun a => gaussianQuadrant ρ a (ft p.2)) (gt p.1) *
          (p.1 * deriv gt p.1 - deriv (deriv gt) p.1))).symm
      have hR := (hmpS.integral_comp' (g := fun p : ℝ × ℝ =>
        deriv gt p.1 *
          (deriv (fun a => deriv (fun a => gaussianQuadrant ρ a (ft p.2)) a) (gt p.1) *
              deriv gt p.1 +
            ρ * deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) (gt p.1)) (ft p.2) *
              deriv ft p.2))).symm
      have hmid : ∫ p, (fun q : ℝ × ℝ =>
            deriv (fun a => gaussianQuadrant ρ a (ft q.2)) (gt q.1) *
              (q.1 * deriv gt q.1 - deriv (deriv gt) q.1)) (p.2, p.1) ∂correlatedGaussian ρ =
          ∫ p, (fun q : ℝ × ℝ =>
            deriv gt q.1 *
              (deriv (fun a => deriv (fun a => gaussianQuadrant ρ a (ft q.2)) a) (gt q.1) *
                  deriv gt q.1 +
                ρ * deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) (gt q.1)) (ft q.2) *
                  deriv ft q.2)) (p.2, p.1) ∂correlatedGaussian ρ := by
        exact hL.symm.trans (hIBP2_swap.trans hR)
      refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans (hmid.trans
        (integral_congr_ae (ae_of_all _ fun p => ?_)))
      · dsimp only
        simp_rw [gaussianQuadrant_comm hρ_abs.le (ft p.1)]
      · dsimp only
        simp_rw [gaussianQuadrant_comm hρ_abs.le (ft p.1)]
        have hcomm_d :
            deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) (gt p.2)) (ft p.1) =
            deriv (fun a => deriv (fun b => gaussianQuadrant ρ a b) (gt p.2)) (ft p.1) := by
          congr 1; funext a; congr 1; funext b; exact gaussianQuadrant_comm hρ_abs.le b a
        rw [hcomm_d]
    have hint_t1 : Integrable (fun p : ℝ × ℝ =>
        deriv (fun α => gaussianQuadrant ρ α (gt p.2)) (ft p.1) *
          (deriv (deriv ft) p.1 - p.1 * deriv ft p.1)) (correlatedGaussian ρ) :=
      hint_bound.mono' hm_t1.aestronglyMeasurable (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        have hb : |deriv (deriv ft) p.1 - p.1 * deriv ft p.1| ≤ C2 + C1 * |p.1| := by
          calc |deriv (deriv ft) p.1 - p.1 * deriv ft p.1|
              ≤ |deriv (deriv ft) p.1| + |p.1 * deriv ft p.1| := abs_sub _ _
            _ = |deriv (deriv ft) p.1| + |p.1| * |deriv ft p.1| := by rw [abs_mul]
            _ ≤ C2 + |p.1| * C1 :=
                add_le_add (hft2_le _) (mul_le_mul_of_nonneg_left (hft1_le _) (abs_nonneg _))
            _ = C2 + C1 * |p.1| := by ring
        exact (mul_le_mul (hM _ (hft_I _) _ (hgt_I _)).1 hb (abs_nonneg _) hM0).trans
          (by nlinarith [mul_nonneg hM0 hC2_nn, mul_nonneg hM0 hC1_nn, abs_nonneg p.2]))
    have hint_t2 : Integrable (fun p : ℝ × ℝ =>
        deriv (fun β => gaussianQuadrant ρ (ft p.1) β) (gt p.2) *
          (deriv (deriv gt) p.2 - p.2 * deriv gt p.2)) (correlatedGaussian ρ) :=
      hint_bound.mono' hm_t2.aestronglyMeasurable (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        have hb : |deriv (deriv gt) p.2 - p.2 * deriv gt p.2| ≤ C2 + C1 * |p.2| := by
          calc |deriv (deriv gt) p.2 - p.2 * deriv gt p.2|
              ≤ |deriv (deriv gt) p.2| + |p.2 * deriv gt p.2| := abs_sub _ _
            _ = |deriv (deriv gt) p.2| + |p.2| * |deriv gt p.2| := by rw [abs_mul]
            _ ≤ C2 + |p.2| * C1 :=
                add_le_add (hgt2_le _) (mul_le_mul_of_nonneg_left (hgt1_le _) (abs_nonneg _))
            _ = C2 + C1 * |p.2| := by ring
        exact (mul_le_mul (hM _ (hft_I _) _ (hgt_I _)).2.1 hb (abs_nonneg _) hM0).trans
          (by nlinarith [mul_nonneg hM0 hC2_nn, mul_nonneg hM0 hC1_nn, abs_nonneg p.1]))
    have hq1_int : Integrable (fun p : ℝ × ℝ =>
        deriv ft p.1 * (deriv (fun a => deriv (fun a => gaussianQuadrant ρ a (gt p.2)) a) (ft p.1) *
          deriv ft p.1 + ρ * deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) (ft p.1))
            (gt p.2) * deriv gt p.2)) (correlatedGaussian ρ) :=
      (integrable_const (C1 * (M * C1 + M * C1))).mono'
        ((hft_dd.continuous.measurable.comp measurable_fst).mul
          (((hc11.comp_continuous hpair_cont hpair_in).measurable.mul
              (hft_dd.continuous.measurable.comp measurable_fst)).add
            ((measurable_const.mul (hc12.comp_continuous hpair_cont hpair_in).measurable).mul
              (hgt_dd.continuous.measurable.comp measurable_snd)))).aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul]
          have h2 : |deriv (fun a => deriv (fun a => gaussianQuadrant ρ a (gt p.2)) a) (ft p.1) *
              deriv ft p.1 + ρ * deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) (ft p.1))
                (gt p.2) * deriv gt p.2| ≤ M * C1 + M * C1 := by
            calc _ ≤ |deriv (fun a => deriv (fun a => gaussianQuadrant ρ a (gt p.2)) a) (ft p.1) *
                  deriv ft p.1| + |ρ *
                  deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) (ft p.1)) (gt p.2) *
                  deriv gt p.2| := abs_add_le _ _
              _ = |deriv (fun a => deriv (fun a => gaussianQuadrant ρ a (gt p.2)) a) (ft p.1)| *
                  |deriv ft p.1| + |ρ| *
                  |deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) (ft p.1)) (gt p.2)| *
                  |deriv gt p.2| := by simp only [abs_mul]
              _ ≤ M * C1 + 1 * M * C1 :=
                  add_le_add (mul_le_mul (hM _ (hft_I _) _ (hgt_I _)).2.2.1 (hft1_le _)
                    (abs_nonneg _) hM0)
                    (mul_le_mul (mul_le_mul hρ_abs.le (hM _ (hft_I _) _ (hgt_I _)).2.2.2.1
                      (abs_nonneg _) zero_le_one) (hgt1_le _) (abs_nonneg _) (by positivity))
              _ = M * C1 + M * C1 := by ring
          exact mul_le_mul (hft1_le _) h2 (abs_nonneg _) hC1_nn)
    have hq2_int : Integrable (fun p : ℝ × ℝ =>
        deriv gt p.2 * (deriv (fun b => deriv (fun b => gaussianQuadrant ρ (ft p.1) b) b) (gt p.2) *
          deriv gt p.2 + ρ * deriv (fun a => deriv (fun b => gaussianQuadrant ρ a b) (gt p.2))
            (ft p.1) * deriv ft p.1)) (correlatedGaussian ρ) :=
      (integrable_const (C1 * (M * C1 + M * C1))).mono'
        ((hgt_dd.continuous.measurable.comp measurable_snd).mul
          (((hc22.comp_continuous hpair_cont hpair_in).measurable.mul
              (hgt_dd.continuous.measurable.comp measurable_snd)).add
            ((measurable_const.mul (hc21.comp_continuous hpair_cont hpair_in).measurable).mul
              (hft_dd.continuous.measurable.comp measurable_fst)))).aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul]
          have h2 : |deriv (fun b => deriv (fun b => gaussianQuadrant ρ (ft p.1) b) b) (gt p.2) *
              deriv gt p.2 + ρ * deriv (fun a => deriv (fun b => gaussianQuadrant ρ a b) (gt p.2))
                (ft p.1) * deriv ft p.1| ≤ M * C1 + M * C1 := by
            calc _ ≤ |deriv (fun b => deriv (fun b => gaussianQuadrant ρ (ft p.1) b) b) (gt p.2) *
                  deriv gt p.2| + |ρ *
                  deriv (fun a => deriv (fun b => gaussianQuadrant ρ a b) (gt p.2)) (ft p.1) *
                  deriv ft p.1| := abs_add_le _ _
              _ = |deriv (fun b => deriv (fun b => gaussianQuadrant ρ (ft p.1) b) b) (gt p.2)| *
                  |deriv gt p.2| + |ρ| *
                  |deriv (fun a => deriv (fun b => gaussianQuadrant ρ a b) (gt p.2)) (ft p.1)| *
                  |deriv ft p.1| := by simp only [abs_mul]
              _ ≤ M * C1 + 1 * M * C1 :=
                  add_le_add (mul_le_mul (hM _ (hft_I _) _ (hgt_I _)).2.2.2.2.2 (hgt1_le _)
                    (abs_nonneg _) hM0)
                    (mul_le_mul (mul_le_mul hρ_abs.le (hM _ (hft_I _) _ (hgt_I _)).2.2.2.2.1
                      (abs_nonneg _) zero_le_one) (hft1_le _) (abs_nonneg _) (by positivity))
              _ = M * C1 + M * C1 := by ring
          exact mul_le_mul (hgt1_le _) h2 (abs_nonneg _) hC1_nn)
    have hnonneg : 0 ≤ ∫ p, F' t p ∂correlatedGaussian ρ := by
      have hneg1 : (∫ p, deriv (fun α => gaussianQuadrant ρ α (gt p.2)) (ft p.1) *
            (deriv (deriv ft) p.1 - p.1 * deriv ft p.1) ∂correlatedGaussian ρ) =
          -(∫ p, deriv (fun α => gaussianQuadrant ρ α (gt p.2)) (ft p.1) *
            (p.1 * deriv ft p.1 - deriv (deriv ft) p.1) ∂correlatedGaussian ρ) := by
        rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; ring)
      have hneg2 : (∫ p, deriv (fun β => gaussianQuadrant ρ (ft p.1) β) (gt p.2) *
            (deriv (deriv gt) p.2 - p.2 * deriv gt p.2) ∂correlatedGaussian ρ) =
          -(∫ p, deriv (fun β => gaussianQuadrant ρ (ft p.1) β) (gt p.2) *
            (p.2 * deriv gt p.2 - deriv (deriv gt) p.2) ∂correlatedGaussian ρ) := by
        rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; ring)
      have hsplit : ∫ p, F' t p ∂correlatedGaussian ρ =
          -(∫ p, (deriv ft p.1 *
              (deriv (fun a => deriv (fun a => gaussianQuadrant ρ a (gt p.2)) a) (ft p.1) *
                deriv ft p.1 +
              ρ * deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) (ft p.1)) (gt p.2) *
                deriv gt p.2) +
            deriv gt p.2 *
              (deriv (fun b => deriv (fun b => gaussianQuadrant ρ (ft p.1) b) b) (gt p.2) *
                deriv gt p.2 +
              ρ * deriv (fun a => deriv (fun b => gaussianQuadrant ρ a b) (gt p.2)) (ft p.1) *
                deriv ft p.1)) ∂correlatedGaussian ρ) := by
        change (∫ p, (deriv (fun α => gaussianQuadrant ρ α (gt p.2)) (ft p.1) *
              (deriv (deriv ft) p.1 - p.1 * deriv ft p.1) +
            deriv (fun β => gaussianQuadrant ρ (ft p.1) β) (gt p.2) *
              (deriv (deriv gt) p.2 - p.2 * deriv gt p.2)) ∂correlatedGaussian ρ) = _
        rw [integral_add hint_t1 hint_t2, hneg1, hneg2, hIBP1, hIBP2, integral_add hq1_int hq2_int]
        ring
      rw [hsplit, neg_nonneg]
      calc ∫ p, (deriv ft p.1 *
              (deriv (fun a => deriv (fun a => gaussianQuadrant ρ a (gt p.2)) a) (ft p.1) *
                deriv ft p.1 +
              ρ * deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) (ft p.1)) (gt p.2) *
                deriv gt p.2) +
            deriv gt p.2 *
              (deriv (fun b => deriv (fun b => gaussianQuadrant ρ (ft p.1) b) b) (gt p.2) *
                deriv gt p.2 +
              ρ * deriv (fun a => deriv (fun b => gaussianQuadrant ρ a b) (gt p.2)) (ft p.1) *
                deriv ft p.1)) ∂correlatedGaussian ρ
          ≤ ∫ _p, (0 : ℝ) ∂correlatedGaussian ρ := by
            refine integral_mono (hq1_int.add hq2_int) (integrable_const 0) fun p => ?_
            have hquad := dotProduct_mulVec_rhoHessian_gaussianQuadrant_nonpos hρ0 hρ1
              (hft_Ioo p.1) (hgt_Ioo p.2) ![deriv ft p.1, deriv gt p.2]
            rw [rhoHessian_def] at hquad
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hquad
            linarith
        _ = 0 := by simp
    exact ⟨∫ p, F' t p ∂correlatedGaussian ρ, hnonneg, hHd⟩
  -- Step 2: `H` is monotone on `(0, ∞)`.
  have hH_mono : MonotoneOn H (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (hH_deriv t ht).choose_spec.2.continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ioi] at ht
        exact (hH_deriv t ht).choose_spec.2.differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ioi] at ht
        obtain ⟨d, hd0, hd⟩ := hH_deriv t ht; rwa [hd.deriv])
  -- Step 3: Limit as `t → 0+` equals `E[Λ_ρ(f(X), g(Y))]`.
  have hlim_zero : Tendsto H (𝓝[>] 0)
      (𝓝 (∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ)) := by
    have hL1_to_zero : ∀ (h : ℝ → ℝ), Measurable h → (∀ u, h u ∈ Icc 0 1) →
        Tendsto (fun t => ∫ x, |ouOp1D t h x - h x| ∂gaussianReal 0 1) (𝓝[>] 0) (𝓝 0) := by
      intro h hh hh01
      let h1 : (Fin 1 → ℝ) → ℝ := fun z => h (z 0)
      have hh1_int : Integrable h1 (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) :=
        Integrable.of_mem_Icc 0 1 (hh.comp (measurable_pi_apply 0)).aemeasurable
          (ae_of_all _ fun _ => hh01 _)
      have hexp_to_one : Tendsto (fun t : ℝ => rexp (-t)) (𝓝[>] 0) (𝓝[<] 1) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by
              have hc : Tendsto (fun t : ℝ => rexp (-t)) (𝓝 0) (𝓝 1) := by
                have h0 : ContinuousAt (fun t : ℝ => rexp (-t)) 0 :=
                  (Real.continuous_exp.comp continuous_neg).continuousAt
                simpa [Real.exp_zero] using h0.tendsto
              exact hc.mono_left nhdsWithin_le_nhds,
           eventually_nhdsWithin_of_forall fun t (ht : 0 < t) =>
             Real.exp_lt_one_iff.mpr (by linarith)⟩
      have htend_eLp := (tendsto_eLpNorm_gaussianNoiseOp_sub hh1_int).comp hexp_to_one
      have htend_real : Tendsto (fun t => (eLpNorm (gaussianNoiseOp (rexp (-t)) h1 - h1) 1
          (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)).toReal) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_eLp
      refine htend_real.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
      have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
          (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) (gaussianReal 0 1) :=
        measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)
      have hpt : ∀ z : Fin 1 → ℝ, gaussianNoiseOp (rexp (-t)) h1 z = ouOp1D t h (z 0) := fun z => by
        rw [gaussianNoiseOp, ouOp1D_apply]
        dsimp only [h1]
        rw [← hmp.integral_comp']
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only [Function.comp_apply]
        rw [sq_exp_neg]
        rfl
      have hint_diff : Integrable (fun x => |ouOp1D t h x - h x|) (gaussianReal 0 1) :=
        Integrable.of_mem_Icc 0 1
          (continuous_abs.measurable.comp
            ((differentiable_ouOp1D ht hh hh01).continuous.measurable.sub hh)).aemeasurable
          (ae_of_all _ fun x => by
            have h1' := ouOp1D_mem_Icc hh hh01 x (t := t); have h2' := hh01 x
            exact ⟨abs_nonneg _,
              abs_le.mpr ⟨by linarith [h1'.1, h2'.2], by linarith [h1'.2, h2'.1]⟩⟩)
      have hsub_eq : (fun z : Fin 1 → ℝ => |(gaussianNoiseOp (rexp (-t)) h1 - h1) z|) =
          fun z => |ouOp1D t h (MeasurableEquiv.funUnique (Fin 1) ℝ z) -
            h (MeasurableEquiv.funUnique (Fin 1) ℝ z)| := by
        funext z; simp [Pi.sub_apply, hpt z, h1]
      have hsub_meas : AEStronglyMeasurable (gaussianNoiseOp (rexp (-t)) h1 - h1)
          (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) := by
        have hEq : (gaussianNoiseOp (rexp (-t)) h1 - h1) =
            fun z : Fin 1 → ℝ => ouOp1D t h (z 0) - h (z 0) := by
          funext z; simp [Pi.sub_apply, hpt z, h1]
        rw [hEq]
        exact (((differentiable_ouOp1D ht hh hh01).continuous.measurable.comp
          (measurable_pi_apply 0)).sub (hh.comp (measurable_pi_apply 0))).aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm hsub_meas]
      simp_rw [Real.eNorm_eq_ofReal_abs]
      rw [← integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ => abs_nonneg _)
        (by rw [hsub_eq]; exact (hmp.integrable_comp_of_integrable hint_diff).aestronglyMeasurable),
        hsub_eq]
      exact hmp.integral_comp' (g := fun x => |ouOp1D t h x - h x|)
    have hsum : Tendsto (fun t => (∫ x, |ouOp1D t f x - f x| ∂gaussianReal 0 1) +
        (∫ y, |ouOp1D t g y - g y| ∂gaussianReal 0 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hL1_to_zero f hf hf01).add (hL1_to_zero g hg hg01)
    rw [Metric.tendsto_nhds] at hsum ⊢
    intro ε hε
    filter_upwards [hsum ε hε, self_mem_nhdsWithin] with t ht_eps (ht : 0 < t)
    rw [Real.dist_eq] at ht_eps ⊢
    rw [sub_zero, abs_of_nonneg (add_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => abs_nonneg _))] at ht_eps
    have hcf : Continuous (ouOp1D t f) := (differentiable_ouOp1D ht hf hf01).continuous
    have hcg : Continuous (ouOp1D t g) := (differentiable_ouOp1D ht hg hg01).continuous
    have hint1 : Integrable
        (fun p : ℝ × ℝ => gaussianQuadrant ρ (ouOp1D t f p.1) (ouOp1D t g p.2))
        (correlatedGaussian ρ) :=
      Integrable.of_mem_Icc 0 1
        ((measurable_gaussianQuadrant hρ_abs.le).comp
          ((hcf.measurable.comp measurable_fst).prodMk
            (hcg.measurable.comp measurable_snd))).aemeasurable
        (ae_of_all _ fun _ => ⟨gaussianQuadrant_nonneg _ _ _, gaussianQuadrant_le_one _ _ _⟩)
    have hint2 : Integrable (fun p : ℝ × ℝ => gaussianQuadrant ρ (f p.1) (g p.2))
        (correlatedGaussian ρ) :=
      Integrable.of_mem_Icc 0 1
        ((measurable_gaussianQuadrant hρ_abs.le).comp
          ((hf.comp measurable_fst).prodMk (hg.comp measurable_snd))).aemeasurable
        (ae_of_all _ fun _ => ⟨gaussianQuadrant_nonneg _ _ _, gaussianQuadrant_le_one _ _ _⟩)
    have hint_fdiff : Integrable (fun x => |ouOp1D t f x - f x|) (gaussianReal 0 1) :=
      Integrable.of_mem_Icc 0 1
        (continuous_abs.measurable.comp (hcf.measurable.sub hf)).aemeasurable
        (ae_of_all _ fun x => by
          have h1' := ouOp1D_mem_Icc hf hf01 x (t := t); have h2' := hf01 x
          exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [h1'.1, h2'.2], by linarith [h1'.2, h2'.1]⟩⟩)
    have hint_gdiff : Integrable (fun y => |ouOp1D t g y - g y|) (gaussianReal 0 1) :=
      Integrable.of_mem_Icc 0 1
        (continuous_abs.measurable.comp (hcg.measurable.sub hg)).aemeasurable
        (ae_of_all _ fun y => by
          have h1' := ouOp1D_mem_Icc hg hg01 y (t := t); have h2' := hg01 y
          exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [h1'.1, h2'.2], by linarith [h1'.2, h2'.1]⟩⟩)
    have hf1_int : Integrable (fun p : ℝ × ℝ => |ouOp1D t f p.1 - f p.1|) (correlatedGaussian ρ) :=
      hmp1.integrable_comp_of_integrable hint_fdiff
    have hg1_int : Integrable (fun p : ℝ × ℝ => |ouOp1D t g p.2 - g p.2|) (correlatedGaussian ρ) :=
      hmp2.integrable_comp_of_integrable hint_gdiff
    calc |H t - ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ|
        = |∫ p, (gaussianQuadrant ρ (ouOp1D t f p.1) (ouOp1D t g p.2) -
            gaussianQuadrant ρ (f p.1) (g p.2)) ∂correlatedGaussian ρ| := by
          rw [← integral_sub hint1 hint2]
      _ ≤ ∫ p, |gaussianQuadrant ρ (ouOp1D t f p.1) (ouOp1D t g p.2) -
            gaussianQuadrant ρ (f p.1) (g p.2)| ∂correlatedGaussian ρ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p, (|ouOp1D t f p.1 - f p.1| + |ouOp1D t g p.2 - g p.2|) ∂correlatedGaussian ρ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (hf1_int.add hg1_int)
            (ae_of_all _ fun p => abs_gaussianQuadrant_sub_le hρ_abs.le _ _ _ _)
      _ = (∫ x, |ouOp1D t f x - f x| ∂gaussianReal 0 1) +
          (∫ y, |ouOp1D t g y - g y| ∂gaussianReal 0 1) := by
          rw [integral_add hf1_int hg1_int]
          congr 1
          · rw [← hmp1.map_eq,
              integral_map measurable_fst.aemeasurable
                (hmp1.map_eq ▸ hint_fdiff.aestronglyMeasurable)]
          · rw [← hmp2.map_eq,
              integral_map measurable_snd.aemeasurable
                (hmp2.map_eq ▸ hint_gdiff.aestronglyMeasurable)]
      _ < ε := ht_eps
  -- Step 4: Limit as `t → +∞` equals `Λ_ρ(E f, E g)`.
  have hlim_inf : Tendsto H atTop
      (𝓝 (gaussianQuadrant ρ (∫ x, f x ∂gaussianReal 0 1) (∫ x, g x ∂gaussianReal 0 1))) := by
    have hmean_in : ∀ (h : ℝ → ℝ), Measurable h → (∀ u, h u ∈ Icc δ (1 - δ)) →
        ∫ x, h x ∂gaussianReal 0 1 ∈ Ioo 0 1 := fun h hh hhδ => by
      have hint : Integrable h (gaussianReal 0 1) :=
        Integrable.of_mem_Icc δ (1 - δ) hh.aemeasurable (ae_of_all _ hhδ)
      have h1 : δ ≤ ∫ x, h x ∂gaussianReal 0 1 :=
        (by simp : δ = ∫ _x, δ ∂gaussianReal 0 1).trans_le
          (integral_mono (integrable_const _) hint fun x => (hhδ x).1)
      have h2 : ∫ x, h x ∂gaussianReal 0 1 ≤ 1 - δ :=
        (integral_mono hint (integrable_const _) fun x => (hhδ x).2).trans_eq (by simp)
      exact ⟨by linarith, by linarith⟩
    have hconv : Tendsto H atTop (𝓝 (∫ _p : ℝ × ℝ,
        gaussianQuadrant ρ (∫ x, f x ∂gaussianReal 0 1) (∫ x, g x ∂gaussianReal 0 1)
        ∂correlatedGaussian ρ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
        (Eventually.of_forall fun _ => ae_of_all _ fun _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
          exact gaussianQuadrant_le_one _ _ _)
        (integrable_const 1)
        (ae_of_all _ fun p =>
          (hasFDerivAt_gaussianQuadrant hρ_abs (hmean_in f hf hfδ)
            (hmean_in g hg hgδ)).continuousAt.tendsto.comp
            ((tendsto_ouOp1D_atTop hf hf01 p.1).prodMk_nhds (tendsto_ouOp1D_atTop hg hg01 p.2)))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hcf : Continuous (ouOp1D t f) := (differentiable_ouOp1D ht hf hf01).continuous
      have hcg : Continuous (ouOp1D t g) := (differentiable_ouOp1D ht hg hg01).continuous
      exact ((measurable_gaussianQuadrant hρ_abs.le).comp
        ((hcf.measurable.comp measurable_fst).prodMk
          (hcg.measurable.comp measurable_snd))).aestronglyMeasurable
    simpa using hconv
  -- Step 5: Conclude `lim_{t→0+} H(t) ≤ lim_{t→∞} H(t)`.
  have hle_t : ∀ t > 0,
      ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ ≤ H t := fun t ht =>
    le_of_tendsto hlim_zero (by
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      exact hH_mono hs.1 ht hs.2.le)
  exact ge_of_tendsto hlim_inf (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact hle_t t ht)

/-- **One-dimensional Two-Function Borell Inequality** (`O'Donnell, Exercise 11.29`):
for every `ρ ∈ [0, 1]`, `TwoFunctionBorellInequality ρ (Fin 1)`. -/
theorem twoFunctionBorellInequality_fin_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    TwoFunctionBorellInequality ρ (Fin 1) := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρ0'
  · exact twoFunctionBorellInequality_zero (Fin 1)
  rcases eq_or_lt_of_le hρ1 with rfl | hρ1'
  · exact twoFunctionBorellInequality_one (Fin 1)
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1⟩
  rw [twoFunctionBorellInequality_iff]
  intro f g hf hg hf01 hg01
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)
      (gaussianReal 0 1) := measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)
  have hmpC : MeasurePreserving (e.prodCongr e) (correlatedGaussianPi (Fin 1) ρ)
      (correlatedGaussian ρ) := by
    refine ⟨(e.prodCongr e).measurable, ?_⟩
    rw [correlatedGaussianPi_eq_map_pi, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => (p.1 0, p.2 0)) ∘
        (fun z : Fin 1 → ℝ × ℝ => (fun i => (z i).1, fun i => (z i).2)) =
        MeasurableEquiv.funUnique (Fin 1) (ℝ × ℝ) := rfl
    change Measure.map ((fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => (p.1 0, p.2 0)) ∘
      (fun z : Fin 1 → ℝ × ℝ => (fun i => (z i).1, fun i => (z i).2)))
      (Measure.pi fun _ : Fin 1 => correlatedGaussian ρ) = correlatedGaussian ρ
    rw [hcomp]
    exact (measurePreserving_funUnique (correlatedGaussian ρ) (Fin 1)).map_eq
  let f1 : ℝ → ℝ := f ∘ e.symm
  let g1 : ℝ → ℝ := g ∘ e.symm
  have hf1 : Measurable f1 := hf.comp e.symm.measurable
  have hg1 : Measurable g1 := hg.comp e.symm.measurable
  have hf1_01 : ∀ x, f1 x ∈ Icc 0 1 := fun x => hf01 (e.symm x)
  have hg1_01 : ∀ x, g1 x ∈ Icc 0 1 := fun x => hg01 (e.symm x)
  have h1d : ∫ p, gaussianQuadrant ρ (f1 p.1) (g1 p.2) ∂correlatedGaussian ρ ≤
      gaussianQuadrant ρ (∫ x, f1 x ∂gaussianReal 0 1) (∫ x, g1 x ∂gaussianReal 0 1) := by
    have hδ_le : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∫ p, gaussianQuadrant ρ ((1 - 2 * δ) * f1 p.1 + δ) ((1 - 2 * δ) * g1 p.2 + δ)
          ∂correlatedGaussian ρ ≤
        gaussianQuadrant ρ (∫ x, ((1 - 2 * δ) * f1 x + δ) ∂gaussianReal 0 1)
          (∫ x, ((1 - 2 * δ) * g1 x + δ) ∂gaussianReal 0 1) := fun δ hδ0 hδ1 =>
      twoFunctionBorell_1d_interior hρ0' hρ1' hδ0
        (by fun_prop : Measurable fun x => (1 - 2 * δ) * f1 x + δ)
        (by fun_prop : Measurable fun x => (1 - 2 * δ) * g1 x + δ)
        (fun x => ⟨by nlinarith [(hf1_01 x).1], by nlinarith [(hf1_01 x).2]⟩)
        (fun x => ⟨by nlinarith [(hg1_01 x).1], by nlinarith [(hg1_01 x).2]⟩)
    have hL : Tendsto (fun δ : ℝ =>
        ∫ p, gaussianQuadrant ρ ((1 - 2 * δ) * f1 p.1 + δ) ((1 - 2 * δ) * g1 p.2 + δ)
          ∂correlatedGaussian ρ) (𝓝[>] 0)
        (𝓝 (∫ p, gaussianQuadrant ρ (f1 p.1) (g1 p.2) ∂correlatedGaussian ρ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
        (show 0 < ε / 4 by linarith))] with δ hδ
      rw [Real.dist_eq]
      have hint1 : Integrable (fun p : ℝ × ℝ =>
          gaussianQuadrant ρ ((1 - 2 * δ) * f1 p.1 + δ) ((1 - 2 * δ) * g1 p.2 + δ))
          (correlatedGaussian ρ) :=
        Integrable.of_mem_Icc 0 1
          ((measurable_gaussianQuadrant hρ_abs).comp
            (((by fun_prop : Measurable fun x => (1 - 2 * δ) * f1 x + δ).comp
              measurable_fst).prodMk
              ((by fun_prop : Measurable fun x => (1 - 2 * δ) * g1 x + δ).comp
                measurable_snd))).aemeasurable
          (ae_of_all _ fun _ => ⟨gaussianQuadrant_nonneg _ _ _, gaussianQuadrant_le_one _ _ _⟩)
      have hint2 : Integrable (fun p : ℝ × ℝ => gaussianQuadrant ρ (f1 p.1) (g1 p.2))
          (correlatedGaussian ρ) :=
        Integrable.of_mem_Icc 0 1
          ((measurable_gaussianQuadrant hρ_abs).comp
            ((hf1.comp measurable_fst).prodMk (hg1.comp measurable_snd))).aemeasurable
          (ae_of_all _ fun _ => ⟨gaussianQuadrant_nonneg _ _ _, gaussianQuadrant_le_one _ _ _⟩)
      have hdiff : ∀ p : ℝ × ℝ,
          |gaussianQuadrant ρ ((1 - 2 * δ) * f1 p.1 + δ) ((1 - 2 * δ) * g1 p.2 + δ) -
            gaussianQuadrant ρ (f1 p.1) (g1 p.2)| ≤ 2 * δ := fun p => by
        have h := abs_gaussianQuadrant_sub_le hρ_abs ((1 - 2 * δ) * f1 p.1 + δ)
          ((1 - 2 * δ) * g1 p.2 + δ) (f1 p.1) (g1 p.2)
        have h1 : |(1 - 2 * δ) * f1 p.1 + δ - f1 p.1| ≤ δ := by
          rw [show (1 - 2 * δ) * f1 p.1 + δ - f1 p.1 = δ * (1 - 2 * f1 p.1) by ring,
            abs_mul, abs_of_pos hδ.1]
          have : |1 - 2 * f1 p.1| ≤ 1 := abs_le.mpr
            ⟨by linarith [(hf1_01 p.1).2], by linarith [(hf1_01 p.1).1]⟩
          nlinarith [hδ.1]
        have h2 : |(1 - 2 * δ) * g1 p.2 + δ - g1 p.2| ≤ δ := by
          rw [show (1 - 2 * δ) * g1 p.2 + δ - g1 p.2 = δ * (1 - 2 * g1 p.2) by ring,
            abs_mul, abs_of_pos hδ.1]
          have : |1 - 2 * g1 p.2| ≤ 1 := abs_le.mpr
            ⟨by linarith [(hg1_01 p.2).2], by linarith [(hg1_01 p.2).1]⟩
          nlinarith [hδ.1]
        linarith
      calc |∫ p, gaussianQuadrant ρ ((1 - 2 * δ) * f1 p.1 + δ) ((1 - 2 * δ) * g1 p.2 + δ)
              ∂correlatedGaussian ρ -
            ∫ p, gaussianQuadrant ρ (f1 p.1) (g1 p.2) ∂correlatedGaussian ρ|
          = |∫ p, (gaussianQuadrant ρ ((1 - 2 * δ) * f1 p.1 + δ) ((1 - 2 * δ) * g1 p.2 + δ) -
              gaussianQuadrant ρ (f1 p.1) (g1 p.2)) ∂correlatedGaussian ρ| := by
            rw [← integral_sub hint1 hint2]
        _ ≤ ∫ p, |gaussianQuadrant ρ ((1 - 2 * δ) * f1 p.1 + δ) ((1 - 2 * δ) * g1 p.2 + δ) -
              gaussianQuadrant ρ (f1 p.1) (g1 p.2)| ∂correlatedGaussian ρ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _p, (2 * δ) ∂correlatedGaussian ρ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
              (ae_of_all _ hdiff)
        _ = 2 * δ := by simp
        _ < ε := by linarith [min_le_right (1 / 2 : ℝ) (ε / 4), hδ.2]
    have hR : Tendsto (fun δ : ℝ =>
        gaussianQuadrant ρ (∫ x, ((1 - 2 * δ) * f1 x + δ) ∂gaussianReal 0 1)
          (∫ x, ((1 - 2 * δ) * g1 x + δ) ∂gaussianReal 0 1)) (𝓝[>] 0)
        (𝓝 (gaussianQuadrant ρ (∫ x, f1 x ∂gaussianReal 0 1)
          (∫ x, g1 x ∂gaussianReal 0 1))) := by
      have hif : Integrable f1 (gaussianReal 0 1) :=
        Integrable.of_mem_Icc 0 1 hf1.aemeasurable (ae_of_all _ hf1_01)
      have hig : Integrable g1 (gaussianReal 0 1) :=
        Integrable.of_mem_Icc 0 1 hg1.aemeasurable (ae_of_all _ hg1_01)
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
        (show 0 < ε / 4 by linarith))] with δ hδ
      rw [Real.dist_eq]
      have h1 : (∫ x, ((1 - 2 * δ) * f1 x + δ) ∂gaussianReal 0 1) =
          (1 - 2 * δ) * (∫ x, f1 x ∂gaussianReal 0 1) + δ := by
        rw [integral_add (hif.const_mul _) (integrable_const _), integral_const_mul]; simp
      have h2 : (∫ x, ((1 - 2 * δ) * g1 x + δ) ∂gaussianReal 0 1) =
          (1 - 2 * δ) * (∫ x, g1 x ∂gaussianReal 0 1) + δ := by
        rw [integral_add (hig.const_mul _) (integrable_const _), integral_const_mul]; simp
      rw [h1, h2]
      have hmf01 : (∫ x, f1 x ∂gaussianReal 0 1) ∈ Icc 0 1 :=
        ⟨integral_nonneg fun x => (hf1_01 x).1,
          (integral_mono hif (integrable_const 1) fun x => (hf1_01 x).2).trans_eq (by simp)⟩
      have hmg01 : (∫ x, g1 x ∂gaussianReal 0 1) ∈ Icc 0 1 :=
        ⟨integral_nonneg fun x => (hg1_01 x).1,
          (integral_mono hig (integrable_const 1) fun x => (hg1_01 x).2).trans_eq (by simp)⟩
      have hb := abs_gaussianQuadrant_sub_le hρ_abs
        ((1 - 2 * δ) * (∫ x, f1 x ∂gaussianReal 0 1) + δ)
        ((1 - 2 * δ) * (∫ x, g1 x ∂gaussianReal 0 1) + δ)
        (∫ x, f1 x ∂gaussianReal 0 1) (∫ x, g1 x ∂gaussianReal 0 1)
      have ha1 : |(1 - 2 * δ) * (∫ x, f1 x ∂gaussianReal 0 1) + δ -
          ∫ x, f1 x ∂gaussianReal 0 1| ≤ δ := by
        rw [show (1 - 2 * δ) * (∫ x, f1 x ∂gaussianReal 0 1) + δ -
            ∫ x, f1 x ∂gaussianReal 0 1 = δ * (1 - 2 * ∫ x, f1 x ∂gaussianReal 0 1) by ring,
          abs_mul, abs_of_pos hδ.1]
        have : |1 - 2 * ∫ x, f1 x ∂gaussianReal 0 1| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hmf01.2], by linarith [hmf01.1]⟩
        nlinarith [hδ.1]
      have ha2 : |(1 - 2 * δ) * (∫ x, g1 x ∂gaussianReal 0 1) + δ -
          ∫ x, g1 x ∂gaussianReal 0 1| ≤ δ := by
        rw [show (1 - 2 * δ) * (∫ x, g1 x ∂gaussianReal 0 1) + δ -
            ∫ x, g1 x ∂gaussianReal 0 1 = δ * (1 - 2 * ∫ x, g1 x ∂gaussianReal 0 1) by ring,
          abs_mul, abs_of_pos hδ.1]
        have : |1 - 2 * ∫ x, g1 x ∂gaussianReal 0 1| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hmg01.2], by linarith [hmg01.1]⟩
        nlinarith [hδ.1]
      linarith [min_le_right (1 / 2 : ℝ) (ε / 4), hδ.2]
    exact le_of_tendsto_of_tendsto hL hR (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      exact hδ_le δ hδ.1 hδ.2)
  have hLHS : ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussianPi (Fin 1) ρ =
      ∫ p, gaussianQuadrant ρ (f1 p.1) (g1 p.2) ∂correlatedGaussian ρ := by
    rw [← hmpC.integral_comp']
    exact integral_congr_ae (ae_of_all _ fun p => by
      change gaussianQuadrant ρ (f p.1) (g p.2) =
        gaussianQuadrant ρ (f (e.symm (e p.1))) (g (e.symm (e p.2)))
      simp only [MeasurableEquiv.symm_apply_apply])
  have hRf : ∫ z, f z ∂(Measure.pi fun _ : Fin 1 => gaussianReal 0 1) =
      ∫ x, f1 x ∂gaussianReal 0 1 := by
    rw [← hmp.integral_comp']
    exact integral_congr_ae (ae_of_all _ fun z => by
      simp only [Function.comp_apply, f1, MeasurableEquiv.symm_apply_apply])
  have hRg : ∫ z, g z ∂(Measure.pi fun _ : Fin 1 => gaussianReal 0 1) =
      ∫ x, g1 x ∂gaussianReal 0 1 := by
    rw [← hmp.integral_comp']
    exact integral_congr_ae (ae_of_all _ fun z => by
      simp only [Function.comp_apply, g1, MeasurableEquiv.symm_apply_apply])
  rw [hLHS, hRf, hRg]
  exact h1d

/-- **Borell's Isoperimetric Theorem in every finite dimension**: for all `ρ ∈ [0, 1]` and
measurable `f : (ι → ℝ) → [0, 1]`, `Stab_ρ[f] ≤ Λ_ρ(E f, E f)`. -/
theorem gaussianNoiseStability_le_gaussianQuadrant {ι : Type*} [Fintype ι] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {f : (ι → ℝ) → ℝ} (hf : Measurable f)
    (hf01 : ∀ z, f z ∈ Icc 0 1) :
    gaussianNoiseStability ρ f ≤
      gaussianQuadrant ρ (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
        (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1) :=
  (twoFunctionBorellInequality_fin_one hρ0 hρ1).gaussianNoiseStability_le_of_fin_one hρ0 hρ1 hf hf01

/-! ### Quantitative `√(1 - ρ)` noise-stability gap for `p ∈ (0, 1)` -/

/-- **Quantitative noise-stability gap**: for every `p ∈ (0, 1)`, there exist constants `c > 0`
and `ρ₀ ∈ (0, 1)` such that for every `ρ ∈ [ρ₀, 1)`,
`p - gaussianQuadrant ρ p p ≥ c * √(1 - ρ)`. -/
theorem exists_sub_gaussianQuadrant_ge_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (c ρ₀ : ℝ), 0 < c ∧ 0 < ρ₀ ∧ ρ₀ < 1 ∧
      ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 → c * √(1 - ρ) ≤ p - gaussianQuadrant ρ p p := by
  let t := gaussianQuantile p
  have ht : cdf (gaussianReal 0 1) t = p := cdf_gaussianQuantile ⟨hp0, hp1⟩
  let m_t := (√(2 * π))⁻¹ * rexp (-((|t| + 1) ^ 2) / 2)
  have hm_pos : 0 < m_t := by positivity
  let tail2 := (gaussianReal 0 1).real (Ioi 2)
  have hreal_eq : ∀ s : Set ℝ, MeasurableSet s →
      (gaussianReal 0 1).real s = ∫ x in s, gaussianPDFReal 0 1 x := fun s hs => by
    rw [Measure.real, gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ hs,
      gaussianPDF_def, ← integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ => gaussianPDFReal_nonneg _ _ _)
        (continuous_gaussianPDFReal 0 1).aestronglyMeasurable.restrict]
  have htail2_pos : 0 < tail2 := by
    rw [show tail2 = (gaussianReal 0 1).real (Ioi 2) from rfl, hreal_eq _ measurableSet_Ioi]
    have hsub' : Ioo (2 : ℝ) 3 ⊆ Ioi 2 := fun _ hx => hx.1
    have hint_ioi : IntegrableOn (gaussianPDFReal 0 1) (Ioi 2) :=
      (integrable_gaussianPDFReal 0 1).integrableOn
    have hlb : (√(2 * π))⁻¹ * rexp (-9 / 2) ≤ ∫ x in Ioo (2 : ℝ) 3, gaussianPDFReal 0 1 x := by
      calc (√(2 * π))⁻¹ * rexp (-9 / 2)
          = ∫ _x in Ioo (2 : ℝ) 3, ((√(2 * π))⁻¹ * rexp (-9 / 2)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]; norm_num
        _ ≤ ∫ x in Ioo (2 : ℝ) 3, gaussianPDFReal 0 1 x := by
            refine setIntegral_mono_on (integrableOn_const (by simp)) (hint_ioi.mono_set hsub')
              measurableSet_Ioo fun x hx => ?_
            unfold gaussianPDFReal
            simp only [sub_zero, NNReal.coe_one, mul_one]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have hx2 : x ^ 2 ≤ 9 := by nlinarith [hx.1, hx.2]
            linarith
    have hle : ∫ x in Ioo (2 : ℝ) 3, gaussianPDFReal 0 1 x ≤
        ∫ x in Ioi (2 : ℝ), gaussianPDFReal 0 1 x :=
      setIntegral_mono_set hint_ioi (ae_of_all _ fun _ => gaussianPDFReal_nonneg _ _ _)
        (Eventually.of_forall hsub')
    have hpos : 0 < (√(2 * π))⁻¹ * rexp (-9 / 2) := by positivity
    linarith
  let δ₀ := min (1 / 2 : ℝ) (1 / (4 * (|t| + 1) ^ 2))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le : δ₀ ≤ 1 / 2 := min_le_left _ _
  let ρ₀ := 1 - δ₀
  refine ⟨m_t * tail2, ρ₀, by positivity, by linarith, by linarith, fun ρ hρ₀ hρ1 => ?_⟩
  have h1mρ : 0 < 1 - ρ := by linarith
  have hs_pos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hs_le1 : √(1 - ρ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hs_ge : √(1 - ρ) ≤ √(1 - ρ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hshift : (1 - ρ) * |t| ≤ (1 / 2) * √(1 - ρ ^ 2) := by
    have h1 : 1 - ρ ≤ 1 / (4 * (|t| + 1) ^ 2) :=
      (show 1 - ρ ≤ δ₀ by linarith).trans (min_le_right _ _)
    have hsq : ((1 - ρ) * |t|) ^ 2 ≤ ((1 / 2) * √(1 - ρ ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith)]
      have h2 : (1 - ρ) * |t| ^ 2 ≤ (1 / 4) := by
        have ht2 : |t| ^ 2 ≤ (|t| + 1) ^ 2 := by nlinarith [abs_nonneg t]
        have h3 : (1 - ρ) * (4 * (|t| + 1) ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
        nlinarith
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  let s := √(1 - ρ ^ 2)
  have hmeas_q : MeasurableSet { q : ℝ × ℝ | q.1 ≤ t ∧ t < q.2 } :=
    (measurableSet_Iic.preimage measurable_fst).inter (measurableSet_Ioi.preimage measurable_snd)
  have hprob_eq : p - gaussianQuadrant ρ p p =
      (correlatedGaussian ρ).real { q : ℝ × ℝ | q.1 ≤ t ∧ t < q.2 } := by
    rw [← ht, gaussianQuadrant_cdf_cdf]
    have hdisj : Disjoint { q : ℝ × ℝ | q.1 ≤ t ∧ q.2 ≤ t }
        { q : ℝ × ℝ | q.1 ≤ t ∧ t < q.2 } :=
      Set.disjoint_left.mpr fun q h1 h2 => not_lt_of_ge h1.2 h2.2
    have hunion : { q : ℝ × ℝ | q.1 ≤ t ∧ q.2 ≤ t } ∪ { q : ℝ × ℝ | q.1 ≤ t ∧ t < q.2 } =
        { q : ℝ × ℝ | q.1 ≤ t } := by
      ext q; simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun h => h.elim And.left And.left,
        fun h => (le_or_gt q.2 t).imp (And.intro h) (And.intro h)⟩
    have hfst : (correlatedGaussian ρ).real { q : ℝ × ℝ | q.1 ≤ t } =
        cdf (gaussianReal 0 1) t := by
      rw [cdf_eq_real, Measure.real, Measure.real, ← correlatedGaussian_map_fst ρ,
        Measure.map_apply measurable_fst measurableSet_Iic]
      rfl
    have hadd := measureReal_union hdisj hmeas_q (μ := correlatedGaussian ρ)
    rw [hunion, hfst] at hadd
    linarith
  rw [hprob_eq]
  let φ : ℝ × ℝ → ℝ × ℝ := fun g => (g.1, ρ * g.1 + s * g.2)
  have hrect_sub : Icc (t - s) t ×ˢ Ioi 2 ⊆ φ ⁻¹' { q : ℝ × ℝ | q.1 ≤ t ∧ t < q.2 } := by
    rintro ⟨x, z⟩ ⟨⟨hx1, hx2⟩, hz⟩
    refine ⟨hx2, ?_⟩
    change t < ρ * x + s * z
    have htx : -(1 - ρ) * |t| ≤ -(1 - ρ) * t := by nlinarith [le_abs_self t]
    have hρx : ρ * (t - s) ≤ ρ * x := mul_le_mul_of_nonneg_left hx1 (by linarith)
    have hsz : s * 2 < s * z := mul_lt_mul_of_pos_left hz hs_pos
    nlinarith
  have hlower : (gaussianReal 0 1).real (Icc (t - s) t) * tail2 ≤
      (correlatedGaussian ρ).real { q : ℝ × ℝ | q.1 ≤ t ∧ t < q.2 } := by
    rw [Measure.real, Measure.real, correlatedGaussian_def,
      Measure.map_apply (by fun_prop) hmeas_q]
    have hprod_meas : ((gaussianReal 0 1).prod (gaussianReal 0 1)) (Icc (t - s) t ×ˢ Ioi 2) ≤
        ((gaussianReal 0 1).prod (gaussianReal 0 1))
          (φ ⁻¹' { q : ℝ × ℝ | q.1 ≤ t ∧ t < q.2 }) :=
      measure_mono hrect_sub
    have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) hprod_meas
    rw [Measure.prod_prod, ENNReal.toReal_mul] at htoReal
    exact htoReal
  have hIx : m_t * s ≤ (gaussianReal 0 1).real (Icc (t - s) t) := by
    rw [hreal_eq _ measurableSet_Icc]
    calc m_t * s = ∫ _x in Icc (t - s) t, m_t := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]
          ring
      _ ≤ ∫ x in Icc (t - s) t, gaussianPDFReal 0 1 x := by
          refine setIntegral_mono_on (integrableOn_const (by simp))
            (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc fun x hx => ?_
          unfold m_t gaussianPDFReal
          simp only [sub_zero, NNReal.coe_one, mul_one]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have habs : |x| ≤ |t| + 1 := abs_le.mpr
            ⟨by linarith [hx.1, neg_abs_le t], by linarith [hx.2, le_abs_self t]⟩
          have hx2 : x ^ 2 ≤ (|t| + 1) ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg x) habs 2; rwa [sq_abs] at this
          linarith
  calc m_t * tail2 * √(1 - ρ)
      ≤ m_t * tail2 * s := mul_le_mul_of_nonneg_left hs_ge (by positivity)
    _ = (m_t * s) * tail2 := by ring
    _ ≤ (gaussianReal 0 1).real (Icc (t - s) t) * tail2 :=
        mul_le_mul_of_nonneg_right hIx htail2_pos.le
    _ ≤ (correlatedGaussian ρ).real { q : ℝ × ℝ | q.1 ≤ t ∧ t < q.2 } := hlower

end CslibFrontier.Foundations.Probability.Gaussian

end
