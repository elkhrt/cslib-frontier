module

public import CslibFrontier.Foundations.Probability.Gaussian.BorellHeat
public import CslibFrontier.Foundations.Probability.Gaussian.Quantile
public import Mathlib.Analysis.Convex.Basic
import CslibFrontier.Foundations.Probability.Gaussian.NoiseSemigroup
import CslibFrontier.Foundations.Probability.Gaussian.QuadrantDeriv
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Convex.Deriv

/-!
# Borell's Isoperimetric Theorem and Convexity of the Gaussian Quadrant Function

This module completes the boundary limits of the one-dimensional Mossel–Neeman heat flow from
`CslibFrontier.Foundations.Probability.Gaussian.BorellHeat`, proves the one-dimensional
Two-Function Borell Isoperimetric inequality, tensorizes it to all finite dimensions, derives the
positive- and negative-correlation Gaussian noise stability bounds, and proves convexity of the
diagonal Gaussian quadrant function `μ ↦ gaussianQuadrant ρ μ μ` on `[0, 1]`.

## Main results

* `ProbabilityTheory.twoFunctionBorellInequality_fin_one`: one-dimensional Two-Function Borell
  isoperimetric inequality.
* `ProbabilityTheory.twoFunctionBorellInequality`: general finite-dimensional Two-Function Borell
  isoperimetric inequality.
* `ProbabilityTheory.gaussianNoiseStability_le_gaussianQuadrant`: Borell's Gaussian noise stability
  upper bound for `0 ≤ ρ ≤ 1`.
* `ProbabilityTheory.gaussianQuadrant_le_gaussianNoiseStability`: negative-correlation Gaussian
  noise stability lower bound for `-1 ≤ ρ ≤ 0`.
* `ProbabilityTheory.convexOn_gaussianQuadrant_diag`: convexity of `μ ↦ gaussianQuadrant ρ μ μ` on
  `[0, 1]`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

/-! ### Boundary limits `r → 0⁺` and `r → 1⁻` -/

private theorem tendsto_ou1D_zero {f : ℝ → ℝ} (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1)
    (x : ℝ) :
    Tendsto (fun r => ou1D r f x) (𝓝[>] 0) (𝓝 (∫ y, f y ∂gaussianReal 0 1)) := by
  have hlim : ∫ y, f y ∂gaussianReal 0 1 = ∫ y, f y * φ y := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [toReal_gaussianPDF, smul_eq_mul, mul_comm]
  rw [hlim]
  simp_rw [ou1D_eq]
  set v0 : ℝ := 3 / 4
  have hv0 : 0 < v0 := by norm_num
  set C := (√(2 * π * v0))⁻¹ * rexp (|x| ^ 2 / (2 * v0)) * 16
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun y => C * rexp (-y ^ 2 / 8))
    (.of_forall fun r => (hf.mul (by
      have hK : ouKernel r x = fun y =>
          (√(2 * π * (1 - r ^ 2)))⁻¹ * rexp (-(y - r * x) ^ 2 / (2 * (1 - r ^ 2))) :=
        funext fun y => ouKernel_eq r x y
      rw [hK]; fun_prop)).aestronglyMeasurable)
    ?_ (integrable_exp_neg_div_eight.const_mul C) (ae_of_all _ fun y => ?_)
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
    refine ae_of_all _ fun y => ?_
    have hrv : v0 ≤ 1 - r ^ 2 := by simp only [v0]; nlinarith [hr.1, hr.2]
    have hr1 : |r| ≤ 1 := by rw [abs_of_pos hr.1]; linarith [hr.2]
    have hK0 : 0 ≤ ouKernel r x y := by rw [ouKernel_eq]; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf01 y).1, abs_of_nonneg hK0]
    calc f y * ouKernel r x y ≤ ouKernel r x y := mul_le_of_le_one_left hK0 (hf01 y).2
      _ ≤ (√(2 * π * v0))⁻¹ * rexp (|x| ^ 2 / (2 * v0)) * rexp (-y ^ 2 / 4) :=
          ouKernel_le_exp_neg_div_four hv0 hrv hr1 le_rfl
      _ ≤ (√(2 * π * v0))⁻¹ * rexp (|x| ^ 2 / (2 * v0)) * (16 * rexp (-y ^ 2 / 8)) := by
          gcongr
          have h1 := poly_mul_exp_neg_div_four_le y
          have h2 : (1 : ℝ) ≤ 1 + |y| + y ^ 2 := by linarith [abs_nonneg y, sq_nonneg y]
          calc rexp (-y ^ 2 / 4) = 1 * rexp (-y ^ 2 / 4) := (one_mul _).symm
            _ ≤ (1 + |y| + y ^ 2) * rexp (-y ^ 2 / 4) :=
                mul_le_mul_of_nonneg_right h2 (exp_nonneg _)
            _ ≤ 16 * rexp (-y ^ 2 / 8) := h1
      _ = C * rexp (-y ^ 2 / 8) := by simp only [C]; ring
  · have hcont : ContinuousAt (fun r => f y * ouKernel r x y) 0 := by
      simp_rw [ouKernel_eq]
      refine continuousAt_const.mul (ContinuousAt.mul ?_ ?_)
      · exact (ContinuousAt.inv₀
          (continuous_sqrt.continuousAt.comp (continuousAt_const.mul
            (continuousAt_const.sub (continuousAt_id.pow 2)))) (by norm_num; positivity))
      · exact continuous_exp.continuousAt.comp
          ((((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).pow 2).neg).div
            (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2))) (by norm_num))
    have hval : f y * ouKernel 0 x y = f y * φ y := by
      simp [ouKernel_eq, gaussianPDFReal_def]
    simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds

private theorem tendsto_borellPsi_zero {ρ : ℝ} (hρ : |ρ| ≤ 1) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf01 : ∀ y, f y ∈ Icc 0 1) (hg01 : ∀ y, g y ∈ Icc 0 1) :
    Tendsto (borellPsi ρ f g) (𝓝[>] 0)
      (𝓝 (gaussianQuadrant ρ (∫ y, f y ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1))) := by
  have hconst : gaussianQuadrant ρ (∫ y, f y ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1) =
      ∫ _ : ℝ × ℝ, gaussianQuadrant ρ (∫ y, f y ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1)
        ∂correlatedGaussian ρ := by
    simp
  rw [hconst]
  have hpsi : borellPsi ρ f g =
      fun r => ∫ p, gaussianQuadrant ρ (ou1D r f p.1) (ou1D r g p.2) ∂correlatedGaussian ρ :=
    funext fun r => borellPsi_eq ρ f g r
  rw [hpsi]
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1 : ℝ))
    ?_ (.of_forall fun r => ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
      exact gaussianQuadrant_le_one _ _ _)
    (integrable_const 1) (ae_of_all _ fun p => ?_)
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
    have hrabs : |r| < 1 := abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
    have hu_c : Continuous (ou1D r f) := continuous_ou1D hrabs hf hf01
    have hv_c : Continuous (ou1D r g) := continuous_ou1D hrabs hg hg01
    exact ((continuous_gaussianQuadrant hρ).comp
      ((hu_c.comp continuous_fst).prodMk (hv_c.comp continuous_snd))).aestronglyMeasurable
  · exact ((continuous_gaussianQuadrant hρ).tendsto _).comp
      ((tendsto_ou1D_zero hf hf01 p.1).prodMk_nhds (tendsto_ou1D_zero hg hg01 p.2))

private theorem tendsto_integral_abs_ou1D_sub {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ y, f y ∈ Icc 0 1) :
    Tendsto (fun r => ∫ x, |ou1D r f x - f x| ∂gaussianReal 0 1) (𝓝[<] 1) (𝓝 0) := by
  set F : (Fin 1 → ℝ) → ℝ := fun z => f (z 0)
  have hF_meas : Measurable F := hf.comp (measurable_pi_apply 0)
  have hF_int : Integrable F (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) :=
    Integrable.of_mem_Icc 0 1 hF_meas.aemeasurable (ae_of_all _ fun z => hf01 (z 0))
  have hT := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_eLpNorm_gaussianNoiseOp_sub hF_int)
  rw [ENNReal.toReal_zero] at hT
  refine hT.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have hrabs : |r| < 1 := abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
  have hmp : MeasurePreserving (fun z : Fin 1 → ℝ => z 0)
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval _ 0
  have heq : (fun z : Fin 1 → ℝ => gaussianNoiseOp r F z - F z) =
      fun z => ou1D r f (z 0) - f (z 0) := by
    funext z
    have hfun : z = fun _ => z 0 := funext fun i => by fin_cases i; rfl
    conv_lhs => rw [hfun]
    rw [← ou1D_eq_gaussianNoiseOp hrabs hf (z 0)]
  have hint_sub : Integrable (fun x => |ou1D r f x - f x|) (gaussianReal 0 1) := by
    have hu_c : Continuous (ou1D r f) := continuous_ou1D hrabs hf hf01
    refine Integrable.of_bound
      (continuous_abs.measurable.comp (hu_c.measurable.sub hf)).aestronglyMeasurable 2
      (ae_of_all _ fun x => ?_)
    have h1 := ou1D_mem_Icc hrabs hf hf01 x
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [h1.1, h1.2, (hf01 x).1, (hf01 x).2]
  simp only [Function.comp_apply]
  rw [eLpNorm_one_eq_lintegral_eNorm ((hF_meas.aestronglyMeasurable.gaussianNoiseOp hrabs.le).sub
    hF_meas.aestronglyMeasurable)]
  have heq_pi : (∫⁻ z, ‖(gaussianNoiseOp r F - F) z‖ₑ
      ∂Measure.pi fun _ : Fin 1 => gaussianReal 0 1).toReal =
      ∫ z, |ou1D r f (z 0) - f (z 0)| ∂Measure.pi fun _ : Fin 1 => gaussianReal 0 1 := by
    have hcongr : (fun z : Fin 1 → ℝ => ‖(gaussianNoiseOp r F - F) z‖ₑ) =
        fun z => ENNReal.ofReal |ou1D r f (z 0) - f (z 0)| := by
      funext z
      have hz := congrFun heq z
      simp only [Pi.sub_apply] at hz ⊢
      rw [hz, Real.eNorm_eq_ofReal_abs]
    rw [hcongr, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
      ((hmp.integrable_comp_of_integrable hint_sub).aestronglyMeasurable)]
  rw [heq_pi]
  have hm_map : AEStronglyMeasurable (fun x => |ou1D r f x - f x|)
      (Measure.map (fun z : Fin 1 → ℝ => z 0) (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)) := by
    rw [hmp.map_eq]; exact hint_sub.aestronglyMeasurable
  conv_rhs => rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm_map]

private theorem tendsto_borellPsi_one {ρ : ℝ} (hρ : |ρ| ≤ 1) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf01 : ∀ y, f y ∈ Icc 0 1) (hg01 : ∀ y, g y ∈ Icc 0 1) :
    Tendsto (borellPsi ρ f g) (𝓝[<] 1)
      (𝓝 (∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ)) := by
  have hT := (tendsto_integral_abs_ou1D_sub hf hf01).add (tendsto_integral_abs_ou1D_sub hg hg01)
  rw [add_zero] at hT
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num),
    (Metric.tendsto_nhds.1 hT) ε hε] with r hr hεr
  have hrabs : |r| < 1 := abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
  have hu_c : Continuous (ou1D r f) := continuous_ou1D hrabs hf hf01
  have hv_c : Continuous (ou1D r g) := continuous_ou1D hrabs hg hg01
  have h1 : Integrable (fun p : ℝ × ℝ => gaussianQuadrant ρ (ou1D r f p.1) (ou1D r g p.2))
      (correlatedGaussian ρ) :=
    Integrable.of_bound ((continuous_gaussianQuadrant hρ).comp
      ((hu_c.comp continuous_fst).prodMk (hv_c.comp continuous_snd))).aestronglyMeasurable 1
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
        exact gaussianQuadrant_le_one _ _ _)
  have h2 : Integrable (fun p : ℝ × ℝ => gaussianQuadrant ρ (f p.1) (g p.2))
      (correlatedGaussian ρ) :=
    Integrable.of_bound (Measurable.gaussianQuadrant hρ (hf.comp measurable_fst)
      (hg.comp measurable_snd)).aestronglyMeasurable 1 (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
        exact gaussianQuadrant_le_one _ _ _)
  have hmp1 : MeasurePreserving Prod.fst (correlatedGaussian ρ) (gaussianReal 0 1) :=
    ⟨measurable_fst, correlatedGaussian_map_fst ρ⟩
  have hmp2 : MeasurePreserving Prod.snd (correlatedGaussian ρ) (gaussianReal 0 1) :=
    ⟨measurable_snd, correlatedGaussian_map_snd hρ⟩
  have hi1 : Integrable (fun x => |ou1D r f x - f x|) (gaussianReal 0 1) :=
    Integrable.of_bound
      (continuous_abs.measurable.comp (hu_c.measurable.sub hf)).aestronglyMeasurable 2
      (ae_of_all _ fun x => by
        have h := ou1D_mem_Icc hrabs hf hf01 x
        rw [Real.norm_eq_abs, abs_abs, abs_le]; constructor <;> linarith [h.1, h.2, (hf01 x).1,
          (hf01 x).2])
  have hi2 : Integrable (fun x => |ou1D r g x - g x|) (gaussianReal 0 1) :=
    Integrable.of_bound
      (continuous_abs.measurable.comp (hv_c.measurable.sub hg)).aestronglyMeasurable 2
      (ae_of_all _ fun x => by
        have h := ou1D_mem_Icc hrabs hg hg01 x
        rw [Real.norm_eq_abs, abs_abs, abs_le]; constructor <;> linarith [h.1, h.2, (hg01 x).1,
          (hg01 x).2])
  have hdiff : |borellPsi ρ f g r - ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ| ≤
      (∫ x, |ou1D r f x - f x| ∂gaussianReal 0 1) +
        (∫ x, |ou1D r g x - g x| ∂gaussianReal 0 1) := by
    rw [borellPsi_eq, ← integral_sub h1 h2]
    calc |∫ p, (gaussianQuadrant ρ (ou1D r f p.1) (ou1D r g p.2) -
            gaussianQuadrant ρ (f p.1) (g p.2)) ∂correlatedGaussian ρ|
        ≤ ∫ p, |gaussianQuadrant ρ (ou1D r f p.1) (ou1D r g p.2) -
            gaussianQuadrant ρ (f p.1) (g p.2)| ∂correlatedGaussian ρ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p, (|ou1D r f p.1 - f p.1| + |ou1D r g p.2 - g p.2|) ∂correlatedGaussian ρ := by
          refine integral_mono (h1.sub h2).abs
            ((hmp1.integrable_comp_of_integrable hi1).add (hmp2.integrable_comp_of_integrable hi2))
            fun p => abs_gaussianQuadrant_sub_le hρ _ _ _ _
      _ = (∫ p, |ou1D r f p.1 - f p.1| ∂correlatedGaussian ρ) +
            (∫ p, |ou1D r g p.2 - g p.2| ∂correlatedGaussian ρ) :=
          integral_add (hmp1.integrable_comp_of_integrable hi1)
            (hmp2.integrable_comp_of_integrable hi2)
      _ = _ := by
          have hm1 : AEStronglyMeasurable (fun x => |ou1D r f x - f x|)
              (Measure.map Prod.fst (correlatedGaussian ρ)) := by
            rw [hmp1.map_eq]; exact hi1.aestronglyMeasurable
          have hm2 : AEStronglyMeasurable (fun x => |ou1D r g x - g x|)
              (Measure.map Prod.snd (correlatedGaussian ρ)) := by
            rw [hmp2.map_eq]; exact hi2.aestronglyMeasurable
          congr 1
          · conv_rhs => rw [← hmp1.map_eq, integral_map hmp1.measurable.aemeasurable hm1]
          · conv_rhs => rw [← hmp2.map_eq, integral_map hmp2.measurable.aemeasurable hm2]
  rw [Real.dist_eq] at hεr ⊢
  rw [sub_zero, abs_of_nonneg (add_nonneg (integral_nonneg fun _ => abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _))] at hεr
  exact hdiff.trans_lt hεr

private theorem oneDim_borell_of_Icc {ρ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη0 : 0 < η)
    (hη1 : η < 1 / 2) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfη : ∀ y, f y ∈ Icc η (1 - η)) (hgη : ∀ y, g y ∈ Icc η (1 - η)) :
    ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ ≤
      gaussianQuadrant ρ (∫ y, f y ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1) := by
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1.le⟩
  have hf01 : ∀ y, f y ∈ Icc 0 1 := fun y => ⟨hη0.le.trans (hfη y).1, (hfη y).2.trans (by linarith)⟩
  have hg01 : ∀ y, g y ∈ Icc 0 1 := fun y => ⟨hη0.le.trans (hgη y).1, (hgη y).2.trans (by linarith)⟩
  have hanti := antitoneOn_borellPsi hρ0 hρ1 hη0 hη1 hf hg hfη hgη
  have h1 := tendsto_borellPsi_one hρ hf hg hf01 hg01
  have h0 := tendsto_borellPsi_zero hρ hf hg hf01 hg01
  have hle_r (r₁ : ℝ) (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1) :
      ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ ≤ borellPsi ρ f g r₁ := by
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT hr₁.2] with r₂ hr₂
    exact hanti hr₁ ⟨hr₁.1.trans hr₂.1, hr₂.2⟩ hr₂.1.le
  exact ge_of_tendsto h0 (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hle_r)

private theorem oneDim_borell {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf01 : ∀ y, f y ∈ Icc 0 1) (hg01 : ∀ y, g y ∈ Icc 0 1) :
    ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ ≤
      gaussianQuadrant ρ (∫ y, f y ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1) := by
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1.le⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := min (1 / 4) (ε / 4)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hηε : 4 * η ≤ ε := by linarith [min_le_right (1 / 4) (ε / 4)]
  let fη : ℝ → ℝ := fun x => (1 - 2 * η) * f x + η
  let gη : ℝ → ℝ := fun x => (1 - 2 * η) * g x + η
  have hfη : ∀ y, fη y ∈ Icc η (1 - η) := fun y =>
    ⟨by nlinarith [(hf01 y).1], by nlinarith [(hf01 y).2]⟩
  have hgη : ∀ y, gη y ∈ Icc η (1 - η) := fun y =>
    ⟨by nlinarith [(hg01 y).1], by nlinarith [(hg01 y).2]⟩
  have hstep := oneDim_borell_of_Icc (f := fη) (g := gη) hρ0 hρ1 hη0 hη1
    ((measurable_const.mul hf).add measurable_const)
    ((measurable_const.mul hg).add measurable_const) hfη hgη
  have hf_diff (x : ℝ) : |f x - fη x| ≤ η := by
    have : f x - fη x = η * (2 * f x - 1) := by simp only [fη]; ring
    rw [this, abs_mul, abs_of_pos hη0]
    have h2 : |2 * f x - 1| ≤ 1 := abs_le.2 ⟨by linarith [(hf01 x).1], by linarith [(hf01 x).2]⟩
    exact (mul_le_mul_of_nonneg_left h2 hη0.le).trans_eq (mul_one η)
  have hg_diff (x : ℝ) : |g x - gη x| ≤ η := by
    have : g x - gη x = η * (2 * g x - 1) := by simp only [gη]; ring
    rw [this, abs_mul, abs_of_pos hη0]
    have h2 : |2 * g x - 1| ≤ 1 := abs_le.2 ⟨by linarith [(hg01 x).1], by linarith [(hg01 x).2]⟩
    exact (mul_le_mul_of_nonneg_left h2 hη0.le).trans_eq (mul_one η)
  have hint_fg : Integrable (fun p : ℝ × ℝ => gaussianQuadrant ρ (f p.1) (g p.2))
      (correlatedGaussian ρ) :=
    Integrable.of_bound (Measurable.gaussianQuadrant hρ (hf.comp measurable_fst)
      (hg.comp measurable_snd)).aestronglyMeasurable 1 (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
        exact gaussianQuadrant_le_one _ _ _)
  have hint_fηgη : Integrable (fun p : ℝ × ℝ => gaussianQuadrant ρ (fη p.1) (gη p.2))
      (correlatedGaussian ρ) :=
    Integrable.of_bound (Measurable.gaussianQuadrant hρ
      (((measurable_const.mul hf).add measurable_const).comp measurable_fst)
      (((measurable_const.mul hg).add measurable_const).comp measurable_snd)).aestronglyMeasurable
      1 (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
        exact gaussianQuadrant_le_one _ _ _)
  have hLHS_close :
      ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ ≤
        (∫ p, gaussianQuadrant ρ (fη p.1) (gη p.2) ∂correlatedGaussian ρ) + 2 * η := by
    have hpt (p : ℝ × ℝ) : gaussianQuadrant ρ (f p.1) (g p.2) ≤
        gaussianQuadrant ρ (fη p.1) (gη p.2) + 2 * η := by
      have habs := abs_gaussianQuadrant_sub_le hρ (f p.1) (g p.2) (fη p.1) (gη p.2)
      linarith [(le_abs_self _).trans habs, hf_diff p.1, hg_diff p.2]
    calc _ ≤ ∫ p, (gaussianQuadrant ρ (fη p.1) (gη p.2) + 2 * η) ∂correlatedGaussian ρ :=
          integral_mono hint_fg (hint_fηgη.add (integrable_const _)) hpt
      _ = _ := by rw [integral_add hint_fηgη (integrable_const _), integral_const]; simp
  have hEf_int : Integrable f (gaussianReal 0 1) :=
    Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all _ hf01)
  have hEg_int : Integrable g (gaussianReal 0 1) :=
    Integrable.of_mem_Icc 0 1 hg.aemeasurable (ae_of_all _ hg01)
  have hEf_diff : |(∫ y, fη y ∂gaussianReal 0 1) - (∫ y, f y ∂gaussianReal 0 1)| ≤ η := by
    have hmean : ∫ y, fη y ∂gaussianReal 0 1 = (1 - 2 * η) * (∫ y, f y ∂gaussianReal 0 1) + η := by
      simp only [fη]
      rw [integral_add (hEf_int.const_mul _) (integrable_const _), integral_const_mul,
        integral_const]
      simp
    rw [hmean]
    have h0 : 0 ≤ ∫ y, f y ∂gaussianReal 0 1 := integral_nonneg fun y => (hf01 y).1
    have h1 : ∫ y, f y ∂gaussianReal 0 1 ≤ 1 := by
      calc _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
            integral_mono hEf_int (integrable_const 1) fun y => (hf01 y).2
        _ = 1 := by simp
    rw [abs_le]; constructor <;> nlinarith
  have hEg_diff : |(∫ y, gη y ∂gaussianReal 0 1) - (∫ y, g y ∂gaussianReal 0 1)| ≤ η := by
    have hmean : ∫ y, gη y ∂gaussianReal 0 1 = (1 - 2 * η) * (∫ y, g y ∂gaussianReal 0 1) + η := by
      simp only [gη]
      rw [integral_add (hEg_int.const_mul _) (integrable_const _), integral_const_mul,
        integral_const]
      simp
    rw [hmean]
    have h0 : 0 ≤ ∫ y, g y ∂gaussianReal 0 1 := integral_nonneg fun y => (hg01 y).1
    have h1 : ∫ y, g y ∂gaussianReal 0 1 ≤ 1 := by
      calc _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
            integral_mono hEg_int (integrable_const 1) fun y => (hg01 y).2
        _ = 1 := by simp
    rw [abs_le]; constructor <;> nlinarith
  have hRHS_close :
      gaussianQuadrant ρ (∫ y, fη y ∂gaussianReal 0 1) (∫ y, gη y ∂gaussianReal 0 1) ≤
        gaussianQuadrant ρ (∫ y, f y ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1) + 2 * η := by
    have habs := abs_gaussianQuadrant_sub_le hρ
      (∫ y, fη y ∂gaussianReal 0 1) (∫ y, gη y ∂gaussianReal 0 1)
      (∫ y, f y ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1)
    linarith [(le_abs_self _).trans habs, hEf_diff, hEg_diff]
  linarith

/-! ### Public Borell isoperimetric theorems -/

/-- **One-dimensional Two-Function Borell Isoperimetric Inequality** for `ρ ∈ (0, 1)`. -/
theorem twoFunctionBorellInequality_fin_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    TwoFunctionBorellInequality ρ (Fin 1) := by
  rw [twoFunctionBorellInequality_iff]
  intro F G hF hG hF01 hG01
  let f : ℝ → ℝ := fun x => F (fun _ => x)
  let g : ℝ → ℝ := fun x => G (fun _ => x)
  have hf : Measurable f := hF.comp (Measurable.of_eval fun _ => measurable_id)
  have hg : Measurable g := hG.comp (Measurable.of_eval fun _ => measurable_id)
  have hmp1 : MeasurePreserving (fun z : Fin 1 → ℝ => z 0)
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval _ 0
  have hmp2 : MeasurePreserving (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => (p.1 0, p.2 0))
      (correlatedGaussianPi (Fin 1) ρ) (correlatedGaussian ρ) :=
    ⟨by fun_prop, correlatedGaussianPi_map_eval (Fin 1) ρ 0⟩
  have hF_eq : F = fun z => f (z 0) := funext fun z =>
    congrArg F (funext fun i => by fin_cases i; rfl)
  have hG_eq : G = fun z => g (z 0) := funext fun z =>
    congrArg G (funext fun i => by fin_cases i; rfl)
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1.le⟩
  have hL : ∫ p, gaussianQuadrant ρ (F p.1) (G p.2) ∂correlatedGaussianPi (Fin 1) ρ =
      ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ := by
    rw [hF_eq, hG_eq]
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => gaussianQuadrant ρ (f p.1) (g p.2))
        (Measure.map (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => (p.1 0, p.2 0))
          (correlatedGaussianPi (Fin 1) ρ)) :=
      (Measurable.gaussianQuadrant hρ (hf.comp measurable_fst)
        (hg.comp measurable_snd)).aestronglyMeasurable
    conv_rhs => rw [← hmp2.map_eq, integral_map hmp2.measurable.aemeasurable hm]
  have hEf : ∫ z, F z ∂Measure.pi (fun _ : Fin 1 => gaussianReal 0 1) =
      ∫ y, f y ∂gaussianReal 0 1 := by
    rw [hF_eq]
    conv_rhs =>
      rw [← hmp1.map_eq, integral_map hmp1.measurable.aemeasurable hf.aestronglyMeasurable]
  have hEg : ∫ z, G z ∂Measure.pi (fun _ : Fin 1 => gaussianReal 0 1) =
      ∫ y, g y ∂gaussianReal 0 1 := by
    rw [hG_eq]
    conv_rhs =>
      rw [← hmp1.map_eq, integral_map hmp1.measurable.aemeasurable hg.aestronglyMeasurable]
  rw [hL, hEf, hEg]
  exact oneDim_borell hρ0 hρ1 hf hg (fun x => hF01 _) (fun x => hG01 _)

/-- **Two-Function Borell Isoperimetric Inequality** in every finite dimension for `ρ ∈ [0, 1]`. -/
theorem twoFunctionBorellInequality {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ι : Type*)
    [Fintype ι] :
    TwoFunctionBorellInequality ρ ι := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρ0'
  · exact twoFunctionBorellInequality_zero ι
  rcases eq_or_lt_of_le hρ1 with rfl | hρ1'
  · exact twoFunctionBorellInequality_one ι
  exact (twoFunctionBorellInequality_fin_one hρ0' hρ1').of_fin_one
    (abs_le.2 ⟨by linarith, hρ1⟩) ι

/-- **Borell's Isoperimetric Theorem** for positive correlation `ρ ∈ [0, 1]`:
`Stab_ρ[f] ≤ Λ_ρ(E f, E f)`. -/
theorem gaussianNoiseStability_le_gaussianQuadrant {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hf01 : ∀ z, f z ∈ Icc 0 1) :
    gaussianNoiseStability ρ f ≤
      gaussianQuadrant ρ (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
        (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1) :=
  (twoFunctionBorellInequality hρ0 hρ1 ι).gaussianNoiseStability_le hρ0 hρ1 hf hf01

private theorem pi_gaussianReal_map_neg (ι : Type*) [Fintype ι] :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun z : ι → ℝ => -z) =
      Measure.pi fun _ : ι => gaussianReal 0 1 := by
  have h := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1) (f := fun _ x => -x)
    fun _ => measurable_neg.aemeasurable
  have hfun : (fun z : ι → ℝ => -z) = fun x i => -x i := rfl
  rw [hfun]
  simpa only [gaussianReal_zero_map_neg] using h

private theorem correlatedGaussianPi_map_neg_snd (ι : Type*) [Fintype ι] (ρ : ℝ) :
    (correlatedGaussianPi ι ρ).map (fun p => (p.1, -p.2)) = correlatedGaussianPi ι (-ρ) := by
  have h := Measure.pi_map_pi (μ := fun _ : ι => correlatedGaussian ρ)
    (f := fun _ p => (p.1, -p.2)) fun _ => (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1,
      -p.2)).aemeasurable
  simp only [correlatedGaussian_map_neg_snd] at h
  rw [correlatedGaussianPi_eq_map_pi, correlatedGaussianPi_eq_map_pi,
    Measure.map_map (by fun_prop) (by fun_prop), ← h,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **Borell's Isoperimetric Theorem for negative correlation** `ρ ∈ [-1, 0]`:
for measurable `f : (ι → ℝ) → [0, 1]`, `Λ_ρ(E f, E f) ≤ Stab_ρ[f]`. -/
theorem gaussianQuadrant_le_gaussianNoiseStability {ι : Type*} [Fintype ι] {ρ : ℝ}
    (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 0) {f : (ι → ℝ) → ℝ} (hf : Measurable f)
    (hf01 : ∀ z, f z ∈ Icc 0 1) :
    gaussianQuadrant ρ (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
      (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      gaussianNoiseStability ρ f := by
  set γ := Measure.pi fun _ : ι => gaussianReal 0 1
  set μ := ∫ z, f z ∂γ
  have hρ'0 : 0 ≤ -ρ := by linarith
  have hρ'1 : -ρ ≤ 1 := by linarith
  have hρ'abs : |-ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ'1⟩
  have hf_int : Integrable f γ := Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all _ hf01)
  have hμ0 : 0 ≤ μ := integral_nonneg fun z => (hf01 z).1
  have hμ1 : μ ≤ 1 := by
    calc μ ≤ ∫ _ : ι → ℝ, (1 : ℝ) ∂γ :=
      integral_mono hf_int (integrable_const 1) fun z => (hf01 z).2
      _ = 1 := by simp
  let g : (ι → ℝ) → ℝ := fun z => 1 - f (-z)
  have hg : Measurable g := measurable_const.sub (hf.comp measurable_neg)
  have hg01 : ∀ z, g z ∈ Icc 0 1 := fun z =>
    ⟨sub_nonneg.2 (hf01 _).2, sub_le_self 1 (hf01 _).1⟩
  have hmp_neg : MeasurePreserving (fun z : ι → ℝ => -z) γ γ :=
    ⟨measurable_neg, pi_gaussianReal_map_neg ι⟩
  have hEg : ∫ z, g z ∂γ = 1 - μ := by
    simp only [g]
    have hneg_int : Integrable (fun z : ι → ℝ => f (-z)) γ :=
      hmp_neg.integrable_comp_of_integrable hf_int
    have hneg_eq : ∫ z, f (-z) ∂γ = μ := by
      change ∫ z, f (-z) ∂γ = ∫ z, f z ∂γ
      conv_rhs => rw [← hmp_neg.map_eq, integral_map hmp_neg.measurable.aemeasurable
        hf.aestronglyMeasurable]
    rw [integral_sub (integrable_const 1) hneg_int, integral_const, hneg_eq]
    simp
  have hborell := (twoFunctionBorellInequality_iff.1 (twoFunctionBorellInequality hρ'0 hρ'1 ι))
    f g hf hg hf01 hg01
  rw [hEg] at hborell
  have hmul_le : ∫ p, f p.1 * g p.2 ∂correlatedGaussianPi ι (-ρ) ≤
      ∫ p, gaussianQuadrant (-ρ) (f p.1) (g p.2) ∂correlatedGaussianPi ι (-ρ) := by
    refine integral_mono ?_ ?_ fun p =>
      mul_le_gaussianQuadrant hρ'0 hρ'1 (hf01 _).1 (hf01 _).2 (hg01 _).1 (hg01 _).2
    · exact Integrable.of_mem_Icc 0 1
        ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).aemeasurable
        (ae_of_all _ fun p => ⟨mul_nonneg (hf01 _).1 (hg01 _).1,
          (mul_le_of_le_one_left (hg01 _).1 (hf01 _).2).trans (hg01 _).2⟩)
    · exact Integrable.of_mem_Icc 0 1
        (Measurable.gaussianQuadrant hρ'abs (hf.comp measurable_fst)
          (hg.comp measurable_snd)).aemeasurable
        (ae_of_all _ fun p => ⟨gaussianQuadrant_nonneg _ _ _, gaussianQuadrant_le_one _ _ _⟩)
  have hmp_snd : MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) => (p.1, -p.2))
      (correlatedGaussianPi ι (-ρ)) (correlatedGaussianPi ι ρ) := by
    refine ⟨by fun_prop, ?_⟩
    rw [correlatedGaussianPi_map_neg_snd, neg_neg]
  have hmp_fst : MeasurePreserving Prod.fst (correlatedGaussianPi ι (-ρ)) γ :=
    measurePreserving_fst_correlatedGaussianPi ι (-ρ)
  have hprod_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 * f (-p.2))
      (correlatedGaussianPi ι (-ρ)) :=
    Integrable.of_mem_Icc 0 1
      ((hf.comp measurable_fst).mul (hf.comp (measurable_neg.comp measurable_snd))).aemeasurable
      (ae_of_all _ fun p => ⟨mul_nonneg (hf01 _).1 (hf01 _).1,
        (mul_le_of_le_one_left (hf01 _).1 (hf01 _).2).trans (hf01 _).2⟩)
  have hsplit : ∫ p, f p.1 * g p.2 ∂correlatedGaussianPi ι (-ρ) =
      μ - gaussianNoiseStability ρ f := by
    have hpt : (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 * g p.2) =
        fun p => f p.1 - f p.1 * f (-p.2) := funext fun p => by simp only [g]; ring
    have hfst_eq : ∫ p : (ι → ℝ) × (ι → ℝ), f p.1 ∂correlatedGaussianPi ι (-ρ) = μ := by
      change ∫ p, f p.1 ∂correlatedGaussianPi ι (-ρ) = ∫ z, f z ∂γ
      conv_rhs => rw [← hmp_fst.map_eq, integral_map hmp_fst.measurable.aemeasurable
        hf.aestronglyMeasurable]
    have hsnd_eq : ∫ p : (ι → ℝ) × (ι → ℝ), f p.1 * f (-p.2) ∂correlatedGaussianPi ι (-ρ) =
        gaussianNoiseStability ρ f := by
      rw [gaussianNoiseStability]
      have hprod_meas : AEStronglyMeasurable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 * f p.2)
          (Measure.map (fun p : (ι → ℝ) × (ι → ℝ) => (p.1, -p.2))
            (correlatedGaussianPi ι (-ρ))) :=
        ((hf.comp measurable_fst).mul (hf.comp measurable_snd)).aestronglyMeasurable
      conv_rhs => rw [← hmp_snd.map_eq, integral_map hmp_snd.measurable.aemeasurable hprod_meas]
    have hfst_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1)
        (correlatedGaussianPi ι (-ρ)) := hmp_fst.integrable_comp_of_integrable hf_int
    rw [hpt, integral_sub hfst_int hprod_int, hfst_eq, hsnd_eq]
  have hrefl : gaussianQuadrant ρ μ μ = μ - gaussianQuadrant (-ρ) μ (1 - μ) := by
    conv_lhs => rw [← neg_neg ρ]
    exact gaussianQuadrant_neg hρ'abs hμ0 hμ1 μ
  linarith [hmul_le.trans hborell]

/-- Almost-everywhere form of `gaussianQuadrant_le_gaussianNoiseStability`. -/
theorem gaussianQuadrant_le_gaussianNoiseStability_of_ae {ι : Type*} [Fintype ι] {ρ : ℝ}
    (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 0) {f : (ι → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (Measure.pi fun _ : ι => gaussianReal 0 1))
    (hf01 : ∀ᵐ z ∂(Measure.pi fun _ : ι => gaussianReal 0 1), f z ∈ Icc 0 1) :
    gaussianQuadrant ρ (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
      (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      gaussianNoiseStability ρ f := by
  let g : (ι → ℝ) → ℝ := fun z => max 0 (min 1 (hf.mk f z))
  have hfg : f =ᵐ[Measure.pi fun _ : ι => gaussianReal 0 1] g := by
    filter_upwards [hf.ae_eq_mk, hf01] with z hz h01
    simpa only [g, ← hz, min_eq_right h01.2] using (max_eq_right h01.1).symm
  have hρabs : |ρ| ≤ 1 := abs_le.2 ⟨hρ0, hρ1.trans zero_le_one⟩
  have hstab : gaussianNoiseStability ρ f = gaussianNoiseStability ρ g :=
    integral_congr_ae (((measurePreserving_fst_correlatedGaussianPi ι
      ρ).quasiMeasurePreserving.ae_eq_comp hfg).mul ((measurePreserving_snd_correlatedGaussianPi ι
      hρabs).quasiMeasurePreserving.ae_eq_comp hfg))
  rw [hstab, integral_congr_ae hfg]
  exact gaussianQuadrant_le_gaussianNoiseStability hρ0 hρ1
    (measurable_const.max (measurable_const.min hf.stronglyMeasurable_mk.measurable))
    fun z => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-! ### Convexity of the diagonal Gaussian quadrant function -/

/-- The derivative of the diagonal quadrant function `μ ↦ Λ_ρ(μ, μ)` on `(0, 1)` for `|ρ| < 1`. -/
theorem hasDerivAt_gaussianQuadrant_diag {ρ : ℝ} (hρ : |ρ| < 1) {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    HasDerivAt (fun x => gaussianQuadrant ρ x x)
      (2 * Φ (gaussianQuantile μ * √((1 - ρ) / (1 + ρ)))) μ := by
  have hpair : HasDerivAt (fun x : ℝ => (x, x)) (1, 1) μ :=
    (hasDerivAt_id μ).prodMk (hasDerivAt_id μ)
  have hcomp := (hasFDerivAt_gaussianQuadrant hρ hμ hμ).comp_hasDerivAt
    (f := fun x : ℝ => (x, x)) μ hpair
  refine hcomp.congr_deriv ?_
  have h1m : 0 < 1 - ρ := by linarith [(abs_lt.1 hρ).2]
  have h1p : 0 < 1 + ρ := by linarith [(abs_lt.1 hρ).1]
  have hratio : (gaussianQuantile μ - ρ * gaussianQuantile μ) / √(1 - ρ ^ 2) =
      gaussianQuantile μ * √((1 - ρ) / (1 + ρ)) := by
    have hfac : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
    rw [hfac, Real.sqrt_mul h1m.le, Real.sqrt_div h1m.le]
    have hsq : √(1 - ρ) * √(1 - ρ) = 1 - ρ := mul_self_sqrt h1m.le
    have hs1 : √(1 - ρ) ≠ 0 := (sqrt_pos.2 h1m).ne'
    have hs2 : √(1 + ρ) ≠ 0 := (sqrt_pos.2 h1p).ne'
    field_simp
    linear_combination -gaussianQuantile μ * hsq
  simp [hratio]
  ring

/-- The diagonal Gaussian quadrant function `μ ↦ Λ_ρ(μ, μ)` is convex on `[0, 1]` for every
`ρ ∈ [-1, 1]`. -/
theorem convexOn_gaussianQuadrant_diag {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ConvexOn ℝ (Icc 0 1) (fun μ => gaussianQuadrant ρ μ μ) := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρ0'
  · have heq : Set.EqOn (fun μ => gaussianQuadrant (-1) μ μ) (fun μ => max (2 * μ - 1) 0)
        (Icc 0 1) := fun μ hμ => by
      dsimp only
      rw [gaussianQuadrant_neg_one hμ.1 hμ.2 hμ.2]; ring_nf
    refine ConvexOn.congr ?_ heq.symm
    exact (((convexOn_id (convex_Icc 0 1)).smul (by norm_num : (0 : ℝ) ≤ 2)).sub
      (concaveOn_const 1 (convex_Icc 0 1))).sup (convexOn_const 0 (convex_Icc 0 1))
  rcases eq_or_lt_of_le hρ1 with rfl | hρ1'
  · have heq : Set.EqOn (fun μ => gaussianQuadrant 1 μ μ) id (Icc 0 1) := fun μ hμ => by
      simp [gaussianQuadrant_one hμ.1 hμ.2 hμ.1]
    exact (convexOn_id (convex_Icc 0 1)).congr heq.symm
  have hρ : |ρ| < 1 := abs_lt.2 ⟨hρ0', hρ1'⟩
  have hcont : ContinuousOn (fun μ => gaussianQuadrant ρ μ μ) (Icc 0 1) :=
    ((continuous_gaussianQuadrant hρ.le).comp (continuous_id.prodMk continuous_id)).continuousOn
  have hdiff : DifferentiableOn ℝ (fun μ => gaussianQuadrant ρ μ μ) (interior (Icc 0 1)) := by
    rw [interior_Icc]
    exact fun μ hμ =>
      (hasDerivAt_gaussianQuadrant_diag hρ hμ).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv fun μ => gaussianQuadrant ρ μ μ) (interior (Icc 0 1)) := by
    rw [interior_Icc]
    intro a ha b hb hab
    rw [(hasDerivAt_gaussianQuadrant_diag hρ ha).deriv,
      (hasDerivAt_gaussianQuadrant_diag hρ hb).deriv]
    exact mul_le_mul_of_nonneg_left
      (monotone_cdf _ (mul_le_mul_of_nonneg_right
        (strictMonoOn_gaussianQuantile.monotoneOn ha hb hab) (sqrt_nonneg _)))
      (by norm_num)
  exact hmono.convexOn_of_deriv (convex_Icc 0 1) hcont hdiff

end ProbabilityTheory
