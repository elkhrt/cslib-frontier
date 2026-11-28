module

public import CslibFrontier.Foundations.Probability.Gaussian.Quadrant
public import CslibFrontier.Foundations.Probability.Gaussian.Quantile
import CslibFrontier.Foundations.Probability.Gaussian.QuadrantDeriv
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Small-Volume Asymptotics of the Gaussian Quadrant Probability

This module establishes two-sided Mills ratio bounds for the standard Gaussian distribution and
proves uniform non-asymptotic bounds, a small-volume asymptotic formula, and an explicit power-law
lower bound for the diagonal bivariate Gaussian quadrant probability
`Γ_ρ(μ) = gaussianQuadrant ρ μ μ` at negative correlation `-1 < ρ ≤ 0`.

## Main results

* `ProbabilityTheory.cdf_gaussianReal_lt_div_neg`,
  `ProbabilityTheory.div_sq_add_one_mul_gaussianPDFReal_lt_cdf`: two-sided Mills ratio bounds
  `(x² / (x² + 1)) (φ(x) / (-x)) < Φ(x) < φ(x) / (-x)` for all `x < 0`.
* `ProbabilityTheory.gaussianQuadrant_diag_le_asymp`,
  `ProbabilityTheory.gaussianQuadrant_diag_ge_asymp`: explicit non-asymptotic upper and lower
  bounds for `Γ_ρ(μ)` uniform over `-1 < ρ ≤ 0`.
* `ProbabilityTheory.tendsto_gaussianQuadrant_diag_div`: uniform small-volume asymptotic equivalence
  `Γ_{ρ(μ)}(μ) ~ (1 + ρ(μ)) (φ(t) / (-t)) Φ(t √((1 - ρ(μ)) / (1 + ρ(μ))))` as `μ → 0⁺`.
* `ProbabilityTheory.gaussianQuadrant_diag_ge_of_le_cdf_neg_ten`,
  `ProbabilityTheory.exists_gaussianQuadrant_diag_ge`: explicit power-law lower bound
  `Γ_ρ(μ) ≥ (1 / 2) μ ^ (2 / (1 + ρ)) (1 + ρ) ^ (3 / 2)` for small `μ > 0` and `-1 < ρ ≤ 0`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal

namespace ProbabilityTheory

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

/-! ### Standard Gaussian Mills ratio -/

private theorem hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt φ (-x * φ x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1
    ring
  have h2 := (h1.exp).const_mul (√(2 * π))⁻¹
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp [gaussianPDFReal_def]
  · simp [gaussianPDFReal_def]; ring

private theorem tendsto_gaussianPDFReal_atBot : Tendsto φ atBot (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ => -(x ^ 2) / 2) atBot atBot := by
    have h1 : Tendsto (fun x : ℝ => (-x) ^ 2) atBot atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
    have h2 : Tendsto (fun x : ℝ => x ^ 2 / 2) atBot atTop := by
      simpa only [neg_sq] using h1.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp h2
  have hexp : Tendsto (fun x : ℝ => (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2)) atBot (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp hsq).const_mul (√(2 * π))⁻¹
  refine hexp.congr fun x => ?_
  simp [gaussianPDFReal_def]

/-- Upper Mills ratio bound: `Φ(x) < φ(x) / (-x)` for every `x < 0`. -/
theorem cdf_gaussianReal_lt_div_neg {x : ℝ} (hx : x < 0) :
    Φ x < φ x / (-x) := by
  let g : ℝ → ℝ := fun y => φ y / (-y) - Φ y
  have hg_deriv (y : ℝ) (hy : y < 0) : HasDerivAt g (φ y / y ^ 2) y := by
    have hy0 : y ≠ 0 := hy.ne
    have hny : -y ≠ 0 := by linarith
    have hdiv := (hasDerivAt_gaussianPDFReal_zero_one y).div (hasDerivAt_id y).neg hny
    have hsub := hdiv.sub (hasDerivAt_cdf_gaussianReal 0 one_ne_zero y)
    refine hsub.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]
    field_simp
    ring
  have hg_mono : StrictMonoOn g (Iio 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Iio 0)
      (fun y hy => (hg_deriv y hy).continuousAt.continuousWithinAt) ?_
    rw [interior_Iio]
    intro y hy
    rw [(hg_deriv y hy).deriv]
    exact div_pos (gaussianPDFReal_pos 0 1 y one_ne_zero) (sq_pos_of_ne_zero (ne_of_lt hy))
  have hg_lim : Tendsto g atBot (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => φ y / (-y)) atBot (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun y => φ y) ?_ tendsto_gaussianPDFReal_atBot
      filter_upwards [eventually_le_atBot (-1 : ℝ)] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (gaussianPDFReal_nonneg _ _ _) (by linarith))]
      exact div_le_self (gaussianPDFReal_nonneg _ _ _) (by linarith)
    simpa using h1.sub (tendsto_cdf_atBot (gaussianReal 0 1))
  have hlt : 0 < g x := by
    have hlt1 : g (x - 1) < g x := hg_mono (by simp; linarith) hx (by linarith)
    have hle : 0 ≤ g (x - 1) := by
      refine le_of_tendsto hg_lim ?_
      filter_upwards [eventually_lt_atBot (x - 1)] with y hy
      exact (hg_mono (by simp; linarith) (by simp; linarith) hy).le
    linarith
  dsimp only [g] at hlt
  linarith

/-- Lower Mills ratio bound: `(x² / (x² + 1)) * (φ(x) / (-x)) < Φ(x)` for every `x < 0`. -/
theorem div_sq_add_one_mul_gaussianPDFReal_lt_cdf {x : ℝ} (hx : x < 0) :
    x ^ 2 / (x ^ 2 + 1) * (φ x / (-x)) < Φ x := by
  let g : ℝ → ℝ := fun y => Φ y + y / (y ^ 2 + 1) * φ y
  have hden (y : ℝ) : y ^ 2 + 1 ≠ 0 := by positivity
  have hg_deriv (y : ℝ) : HasDerivAt g (2 * φ y / (y ^ 2 + 1) ^ 2) y := by
    have hrat : HasDerivAt (fun y : ℝ => y / (y ^ 2 + 1)) ((1 - y ^ 2) / (y ^ 2 + 1) ^ 2) y := by
      have hd := (hasDerivAt_id y).div ((hasDerivAt_pow 2 y).add_const 1) (hden y)
      refine hd.congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    have hmul := hrat.mul (hasDerivAt_gaussianPDFReal_zero_one y)
    have hadd := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero y).add hmul
    refine hadd.congr_deriv ?_
    have hne := hden y
    field_simp
    ring
  have hg_mono : StrictMono g :=
    strictMono_of_deriv_pos fun y => by
      rw [(hg_deriv y).deriv]
      exact div_pos (mul_pos two_pos (gaussianPDFReal_pos 0 1 y one_ne_zero)) (by positivity)
  have hg_lim : Tendsto g atBot (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => y / (y ^ 2 + 1) * φ y) atBot (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun y => φ y) ?_ tendsto_gaussianPDFReal_atBot
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : 0 < y ^ 2 + 1),
        abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      have hle : |y| / (y ^ 2 + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg (|y| - 1), sq_abs y]
      exact mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _) hle
    simpa using (tendsto_cdf_atBot (gaussianReal 0 1)).add h1
  have hlt : 0 < g x := by
    have hlt1 : g (x - 1) < g x := hg_mono (by linarith)
    have hle : 0 ≤ g (x - 1) := by
      refine le_of_tendsto hg_lim ?_
      filter_upwards [eventually_lt_atBot (x - 1)] with y hy
      exact (hg_mono hy).le
    linarith
  have halg : x ^ 2 / (x ^ 2 + 1) * (φ x / (-x)) = -(x / (x ^ 2 + 1) * φ x) := by
    have hne : x ≠ 0 := hx.ne
    have hden' := hden x
    field_simp
  dsimp only [g] at hlt
  linarith [hlt, halg]

/-- `gaussianQuantile μ → -∞` as `μ → 0⁺`. -/
theorem tendsto_gaussianQuantile_nhdsGT_zero :
    Tendsto gaussianQuantile (𝓝[>] 0) atBot := by
  rw [tendsto_atBot]
  intro M
  have hΦM : 0 < Φ M := cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) M
  have hΦM1 : Φ M < 1 := cdf_lt_one (gaussianReal_absolutelyContinuous' 0 one_ne_zero) M
  filter_upwards [Ioo_mem_nhdsGT hΦM] with μ hμ
  have hμ1 : μ < 1 := hμ.2.trans hΦM1
  have hle : gaussianQuantile μ ≤ gaussianQuantile (Φ M) :=
    strictMonoOn_gaussianQuantile.monotoneOn ⟨hμ.1, hμ1⟩ ⟨hΦM, hΦM1⟩ hμ.2.le
  simpa only [gaussianQuantile_cdf] using hle

/-! ### Non-asymptotic uniform bounds for `Γ_ρ(μ)` -/

private theorem neg_sub_mul_div_sqrt_le {ρ t x : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ ≤ 0)
    (hx : x ≤ t) :
    (t - ρ * x) / √(1 - ρ ^ 2) ≤ t * √((1 - ρ) / (1 + ρ)) := by
  have h1m : 0 < 1 - ρ := by linarith
  have h1p : 0 < 1 + ρ := by linarith
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  have hnum : t - ρ * x ≤ t - ρ * t := by nlinarith
  calc (t - ρ * x) / √(1 - ρ ^ 2) ≤ (t - ρ * t) / √(1 - ρ ^ 2) :=
        div_le_div_of_nonneg_right hnum hs.le
    _ = t * √((1 - ρ) / (1 + ρ)) := by
        have hfac : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
        rw [hfac, Real.sqrt_mul h1m.le, Real.sqrt_div h1m.le]
        have hsq : √(1 - ρ) * √(1 - ρ) = 1 - ρ := mul_self_sqrt h1m.le
        have hs1 : √(1 - ρ) ≠ 0 := (sqrt_pos.2 h1m).ne'
        have hs2 : √(1 + ρ) ≠ 0 := (sqrt_pos.2 h1p).ne'
        field_simp
        linear_combination -t * hsq

private theorem mul_sqrt_one_sub_sq_eq {ρ t : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ ≤ 0) :
    √(1 - ρ ^ 2) * t = (1 + ρ) * (t * √((1 - ρ) / (1 + ρ))) := by
  have h1m : 0 < 1 - ρ := by linarith
  have h1p : 0 < 1 + ρ := by linarith
  have hfac : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
  rw [hfac, Real.sqrt_mul h1m.le, Real.sqrt_div h1m.le]
  have hs2 : √(1 + ρ) ≠ 0 := (sqrt_pos.2 h1p).ne'
  field_simp
  rw [sq_sqrt h1p.le]

private theorem mul_sqrt_ratio_le_self {ρ t : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ ≤ 0) (ht : t < 0) :
    t * √((1 - ρ) / (1 + ρ)) ≤ t := by
  have h1p : 0 < 1 + ρ := by linarith
  have hge1 : 1 ≤ √((1 - ρ) / (1 + ρ)) := by
    rw [one_le_sqrt, one_le_div h1p]
    linarith
  nlinarith

private theorem setIntegral_Iic_change_var {s a t : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    ∫ x in Iic t, f x = s * ∫ y in Iic ((t - a) / s), f (a + s * y) := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  have hadd : ∫ x : ℝ, (Iic t).indicator f x = ∫ x : ℝ, (Iic t).indicator f (a + x) :=
    (integral_add_left_eq_self (fun x => (Iic t).indicator f x) a).symm
  have hmul := Measure.integral_comp_mul_left (fun x : ℝ => (Iic t).indicator f (a + x)) s
  rw [abs_inv, abs_of_pos hs, smul_eq_mul] at hmul
  have hpre : ∀ y : ℝ, (Iic t).indicator f (a + s * y) =
      (Iic ((t - a) / s)).indicator (fun y => f (a + s * y)) y := fun y => by
    by_cases hy : y ≤ (t - a) / s
    · have h1 : a + s * y ≤ t := by rw [le_div_iff₀ hs] at hy; linarith
      simp [Set.indicator_of_mem, hy, h1]
    · have h1 : ¬(a + s * y ≤ t) := by rw [le_div_iff₀ hs] at hy; linarith
      simp [Set.indicator_of_notMem, hy, h1]
  simp_rw [hpre] at hmul
  have hne : s ≠ 0 := hs.ne'
  have h := congrArg (s * ·) hmul
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h
  exact hadd.trans h.symm

private theorem aux_integral_formula {ρ t : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ ≤ 0) :
    ∫ x in Iic t, φ x * (φ ((t - ρ * x) / √(1 - ρ ^ 2)) / (-((t - ρ * x) / √(1 - ρ ^ 2)))) =
      √(1 - ρ ^ 2) * φ t *
        ∫ y in Iic (t * √((1 - ρ) / (1 + ρ))),
          φ y / (ρ * y - (1 + ρ) * (t * √((1 - ρ) / (1 + ρ)))) := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨hρ0, by linarith⟩
  have h1m : 0 < 1 - ρ := by linarith
  have h1p : 0 < 1 + ρ := by linarith
  set s := √(1 - ρ ^ 2)
  have hs : 0 < s := sqrt_pos.2 (by nlinarith)
  set t' := t * √((1 - ρ) / (1 + ρ))
  have hst' : s * t = (1 + ρ) * t' := mul_sqrt_one_sub_sq_eq hρ0 hρ1
  have hlim : (t - ρ * t) / s = t' := by
    have hfac : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
    simp only [s, t', hfac, Real.sqrt_mul h1m.le, Real.sqrt_div h1m.le]
    have hsq : √(1 - ρ) * √(1 - ρ) = 1 - ρ := mul_self_sqrt h1m.le
    have hs1 : √(1 - ρ) ≠ 0 := (sqrt_pos.2 h1m).ne'
    have hs2 : √(1 + ρ) ≠ 0 := (sqrt_pos.2 h1p).ne'
    field_simp
    linear_combination -t * hsq
  have hrew : (fun x => φ x * (φ ((t - ρ * x) / s) / (-((t - ρ * x) / s)))) =
      fun x => φ t * (φ ((x - ρ * t) / s) / (-((t - ρ * x) / s))) := by
    funext x
    have hsym := gaussianPDFReal_mul_gaussianPDFReal_comm hρ x t
    rw [mul_div_assoc', hsym, mul_div_assoc']
  rw [hrew, integral_const_mul, setIntegral_Iic_change_var (a := ρ * t) hs, hlim,
    ← mul_assoc, mul_comm (φ t) s]
  congr 1
  refine setIntegral_congr_fun measurableSet_Iic fun y _ => ?_
  have h1 : (ρ * t + s * y - ρ * t) / s = y := by
    have hs' := hs.ne'
    field_simp
    ring
  have h2 : -((t - ρ * (ρ * t + s * y)) / s) = ρ * y - (1 + ρ) * t' := by
    have hsq : s ^ 2 = 1 - ρ ^ 2 := sq_sqrt (by nlinarith)
    have hs' := hs.ne'
    rw [← hst']
    field_simp
    linear_combination t * hsq
  rw [h1, h2]

private theorem aux_integrable_Iic {ρ t : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ ≤ 0) (ht : t < 0) :
    IntegrableOn (fun y => φ y / (ρ * y - (1 + ρ) * (t * √((1 - ρ) / (1 + ρ)))))
      (Iic (t * √((1 - ρ) / (1 + ρ)))) := by
  set t' := t * √((1 - ρ) / (1 + ρ))
  have ht' : t' < 0 := (mul_sqrt_ratio_le_self hρ0 hρ1 ht).trans_lt ht
  have hden_ge (y : ℝ) (hy : y ≤ t') : -t' ≤ ρ * y - (1 + ρ) * t' := by nlinarith
  have hmeas : AEStronglyMeasurable (fun y => φ y / (ρ * y - (1 + ρ) * t'))
      (volume.restrict (Iic t')) :=
    ((continuous_gaussianPDFReal 0 1).measurable.div (by fun_prop)).aestronglyMeasurable
  refine ((integrable_gaussianPDFReal 0 1).integrableOn.div_const (-t')).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  have hpos : 0 < ρ * y - (1 + ρ) * t' := lt_of_lt_of_le (by linarith) (hden_ge y hy)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (gaussianPDFReal_nonneg _ _ _) hpos.le)]
  exact div_le_div_of_nonneg_left (gaussianPDFReal_nonneg _ _ _) (by linarith) (hden_ge y hy)

/-- **Uniform upper bound for `Γ_ρ(μ)`**: for all `μ ∈ (0, 1/2)` and
`-1 < ρ ≤ 0`, `Γ_ρ(μ) ≤ (1 + ρ) * (φ(t) / (-t)) * Φ(t')` where `t = Φ⁻¹(μ)` and
`t' = t √((1 - ρ) / (1 + ρ))`. -/
theorem gaussianQuadrant_diag_le_asymp {ρ μ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ ≤ 0)
    (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    gaussianQuadrant ρ μ μ ≤
      (1 + ρ) * (φ (gaussianQuantile μ) / (-gaussianQuantile μ)) *
        Φ (gaussianQuantile μ * √((1 - ρ) / (1 + ρ))) := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨hρ0, by linarith⟩
  have hμIoo : μ ∈ Ioo 0 1 := ⟨hμ0, by linarith⟩
  set t := gaussianQuantile μ
  have ht : t < 0 := by
    have hlt := strictMonoOn_gaussianQuantile hμIoo
      (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) hμ1
    simpa only [t, one_div, gaussianQuantile_half] using hlt
  set s := √(1 - ρ ^ 2)
  have hs : 0 < s := sqrt_pos.2 (by nlinarith)
  set t' := t * √((1 - ρ) / (1 + ρ))
  have ht' : t' < 0 := (mul_sqrt_ratio_le_self hρ0 hρ1 ht).trans_lt ht
  have hquad : gaussianQuadrant ρ μ μ = ∫ x in Iic t, φ x * Φ ((t - ρ * x) / s) := by
    conv_lhs => rw [← cdf_gaussianQuantile hμIoo]
    rw [gaussianQuadrant_cdf_cdf, measureReal_correlatedGaussian_setOf_le_and_le hρ]
  have hint_J : IntegrableOn (fun x => φ x * (φ ((t - ρ * x) / s) / (-((t - ρ * x) / s))))
      (Iic t) := by
    have hmeas : AEStronglyMeasurable
        (fun x => φ x * (φ ((t - ρ * x) / s) / (-((t - ρ * x) / s)))) (volume.restrict (Iic t)) :=
      ((continuous_gaussianPDFReal 0 1).measurable.mul
        (((continuous_gaussianPDFReal 0 1).measurable.comp (by fun_prop)).div
          (by fun_prop))).aestronglyMeasurable
    refine ((integrable_gaussianPDFReal 0 1).integrableOn.mul_const
      ((√(2 * π))⁻¹ / (-t'))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hz : (t - ρ * x) / s ≤ t' := neg_sub_mul_div_sqrt_le hρ0 hρ1 hx
    have hz0 : 0 < -((t - ρ * x) / s) := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (div_nonneg (gaussianPDFReal_nonneg _ _ _) hz0.le))]
    refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg _ _ _)
    have hpdf : φ ((t - ρ * x) / s) ≤ (√(2 * π))⁻¹ := by
      simpa using gaussianPDFReal_le 0 1 ((t - ρ * x) / s)
    exact div_le_div₀ (by positivity) hpdf (by linarith) (by linarith)
  have hint_L : IntegrableOn (fun x => φ x * Φ ((t - ρ * x) / s)) (Iic t) := by
    refine (integrable_gaussianPDFReal 0 1).integrableOn.mono'
      ((continuous_gaussianPDFReal 0 1).measurable.mul
        ((measurable_cdf _).comp (by fun_prop))).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      abs_of_nonneg (cdf_nonneg _ _)]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) (cdf_le_one _ _)
  have hle_J : gaussianQuadrant ρ μ μ ≤
      ∫ x in Iic t, φ x * (φ ((t - ρ * x) / s) / (-((t - ρ * x) / s))) := by
    rw [hquad]
    refine setIntegral_mono_on hint_L hint_J measurableSet_Iic fun x hx => ?_
    have hz : (t - ρ * x) / s < 0 := (neg_sub_mul_div_sqrt_le hρ0 hρ1 hx).trans_lt ht'
    exact mul_le_mul_of_nonneg_left (cdf_gaussianReal_lt_div_neg hz).le
      (gaussianPDFReal_nonneg _ _ _)
  rw [aux_integral_formula hρ0 hρ1] at hle_J
  have hJ_le : ∫ y in Iic t', φ y / (ρ * y - (1 + ρ) * t') ≤ Φ t' / (-t') := by
    rw [cdf_gaussianReal_eq_integral 0 one_ne_zero, ← integral_div]
    refine setIntegral_mono_on (aux_integrable_Iic hρ0 hρ1 ht)
      ((integrable_gaussianPDFReal 0 1).integrableOn.div_const (-t')) measurableSet_Iic
      fun y hy => ?_
    exact div_le_div_of_nonneg_left (gaussianPDFReal_nonneg _ _ _) (by linarith)
      (by nlinarith [mem_Iic.1 hy])
  have hcoeff : s * φ t * (Φ t' / (-t')) = (1 + ρ) * (φ t / (-t)) * Φ t' := by
    have hst' : s * t = (1 + ρ) * t' := mul_sqrt_one_sub_sq_eq hρ0 hρ1
    have ht0 : -t ≠ 0 := by linarith
    have ht'0 : -t' ≠ 0 := by linarith
    rw [← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_div_iff ht'0 ht0]
    linear_combination -φ t * Φ t' * hst'
  calc gaussianQuadrant ρ μ μ
      ≤ s * φ t * ∫ y in Iic t', φ y / (ρ * y - (1 + ρ) * t') := hle_J
    _ ≤ s * φ t * (Φ t' / (-t')) :=
        mul_le_mul_of_nonneg_left hJ_le (mul_nonneg hs.le (gaussianPDFReal_nonneg _ _ _))
    _ = (1 + ρ) * (φ t / (-t)) * Φ t' := hcoeff

/-- **Uniform non-asymptotic lower bound for `Γ_ρ(μ)`**: for all
`μ ∈ (0, Φ(-1)]`, `-1 < ρ ≤ 0`, and `ε > 0`,
`Γ_ρ(μ) ≥ (t² / (t² + 1)) * ((1 - 2 exp(-ε t²)) / (1 + ε)) * (1 + ρ) * (φ(t) / (-t)) * Φ(t')`. -/
theorem gaussianQuadrant_diag_ge_asymp {ρ μ ε : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ ≤ 0)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ Φ (-1)) (hε : 0 < ε) :
    (gaussianQuantile μ ^ 2 / (gaussianQuantile μ ^ 2 + 1)) *
      ((1 - 2 * rexp (-ε * gaussianQuantile μ ^ 2)) / (1 + ε)) *
      ((1 + ρ) * (φ (gaussianQuantile μ) / (-gaussianQuantile μ)) *
        Φ (gaussianQuantile μ * √((1 - ρ) / (1 + ρ)))) ≤
      gaussianQuadrant ρ μ μ := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨hρ0, by linarith⟩
  have hΦm1_lt : Φ (-1) < 1 := cdf_lt_one (gaussianReal_absolutelyContinuous' 0 one_ne_zero) (-1)
  have hΦm1_pos : 0 < Φ (-1) := cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) (-1)
  have hμIoo : μ ∈ Ioo 0 1 := ⟨hμ0, hμ1.trans_lt hΦm1_lt⟩
  set t := gaussianQuantile μ
  have htle : t ≤ -1 := by
    have := strictMonoOn_gaussianQuantile.monotoneOn hμIoo ⟨hΦm1_pos, hΦm1_lt⟩ hμ1
    simpa only [t, gaussianQuantile_cdf] using this
  have ht : t < 0 := by linarith
  set s := √(1 - ρ ^ 2)
  have hs : 0 < s := sqrt_pos.2 (by nlinarith)
  set t' := t * √((1 - ρ) / (1 + ρ))
  have ht'_le_t : t' ≤ t := mul_sqrt_ratio_le_self hρ0 hρ1 ht
  have ht' : t' < 0 := ht'_le_t.trans_lt ht
  have hquad : gaussianQuadrant ρ μ μ = ∫ x in Iic t, φ x * Φ ((t - ρ * x) / s) := by
    conv_lhs => rw [← cdf_gaussianQuantile hμIoo]
    rw [gaussianQuadrant_cdf_cdf, measureReal_correlatedGaussian_setOf_le_and_le hρ]
  have hint_J : IntegrableOn (fun x => φ x * (φ ((t - ρ * x) / s) / (-((t - ρ * x) / s))))
      (Iic t) := by
    have hmeas : AEStronglyMeasurable
        (fun x => φ x * (φ ((t - ρ * x) / s) / (-((t - ρ * x) / s)))) (volume.restrict (Iic t)) :=
      ((continuous_gaussianPDFReal 0 1).measurable.mul
        (((continuous_gaussianPDFReal 0 1).measurable.comp (by fun_prop)).div
          (by fun_prop))).aestronglyMeasurable
    refine ((integrable_gaussianPDFReal 0 1).integrableOn.mul_const
      ((√(2 * π))⁻¹ / (-t'))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hz : (t - ρ * x) / s ≤ t' := neg_sub_mul_div_sqrt_le hρ0 hρ1 hx
    have hz0 : 0 < -((t - ρ * x) / s) := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (div_nonneg (gaussianPDFReal_nonneg _ _ _) hz0.le))]
    refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg _ _ _)
    have hpdf : φ ((t - ρ * x) / s) ≤ (√(2 * π))⁻¹ := by
      simpa using gaussianPDFReal_le 0 1 ((t - ρ * x) / s)
    exact div_le_div₀ (by positivity) hpdf (by linarith) (by linarith)
  have hint_L : IntegrableOn (fun x => φ x * Φ ((t - ρ * x) / s)) (Iic t) := by
    refine (integrable_gaussianPDFReal 0 1).integrableOn.mono'
      ((continuous_gaussianPDFReal 0 1).measurable.mul
        ((measurable_cdf _).comp (by fun_prop))).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      abs_of_nonneg (cdf_nonneg _ _)]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) (cdf_le_one _ _)
  -- Step 1: lower bound `Γ_ρ(μ)` by `(t² / (t² + 1)) * J`.
  have hstep1 : t ^ 2 / (t ^ 2 + 1) *
      (∫ x in Iic t, φ x * (φ ((t - ρ * x) / s) / (-((t - ρ * x) / s)))) ≤
      gaussianQuadrant ρ μ μ := by
    rw [hquad, ← integral_const_mul]
    refine setIntegral_mono_on (hint_J.const_mul _) hint_L measurableSet_Iic fun x hx => ?_
    set z := (t - ρ * x) / s
    have hzt : z ≤ t := (neg_sub_mul_div_sqrt_le hρ0 hρ1 hx).trans ht'_le_t
    have hz : z < 0 := hzt.trans_lt ht
    have hz2 : t ^ 2 ≤ z ^ 2 := by nlinarith
    have hfrac : t ^ 2 / (t ^ 2 + 1) ≤ z ^ 2 / (z ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hmills := (div_sq_add_one_mul_gaussianPDFReal_lt_cdf hz).le
    have hpos : 0 ≤ φ z / (-z) := div_nonneg (gaussianPDFReal_nonneg _ _ _) (by linarith)
    calc t ^ 2 / (t ^ 2 + 1) * (φ x * (φ z / (-z)))
        = φ x * (t ^ 2 / (t ^ 2 + 1) * (φ z / (-z))) := by ring
      _ ≤ φ x * (z ^ 2 / (z ^ 2 + 1) * (φ z / (-z))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfrac hpos)
            (gaussianPDFReal_nonneg _ _ _)
      _ ≤ φ x * Φ z := mul_le_mul_of_nonneg_left hmills (gaussianPDFReal_nonneg _ _ _)
  rw [aux_integral_formula hρ0 hρ1] at hstep1
  -- Step 2: restrict `∫_{y ≤ t'}` to `Ioc ((1 + ε) * t') t'`.
  have hsub : Ioc ((1 + ε) * t') t' ⊆ Iic t' := fun y hy => hy.2
  have hJ_int := aux_integrable_Iic hρ0 hρ1 ht
  have hnonneg : ∀ y ∈ Iic t', 0 ≤ φ y / (ρ * y - (1 + ρ) * t') := fun y hy =>
    div_nonneg (gaussianPDFReal_nonneg _ _ _) (by nlinarith [mem_Iic.1 hy])
  have hstep2 : (Φ t' - Φ ((1 + ε) * t')) / ((1 + ε) * (-t')) ≤
      ∫ y in Iic t', φ y / (ρ * y - (1 + ρ) * t') := by
    have hdiff : Φ t' - Φ ((1 + ε) * t') = ∫ y in Ioc ((1 + ε) * t') t', φ y := by
      rw [cdf_gaussianReal_eq_integral 0 one_ne_zero, cdf_gaussianReal_eq_integral 0 one_ne_zero]
      have hle : (1 + ε) * t' ≤ t' := by nlinarith
      have hunion : Iic ((1 + ε) * t') ∪ Ioc ((1 + ε) * t') t' = Iic t' := Iic_union_Ioc_eq_Iic hle
      rw [← hunion, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (integrable_gaussianPDFReal 0 1).integrableOn (integrable_gaussianPDFReal 0 1).integrableOn]
      ring
    rw [hdiff, ← integral_div]
    calc ∫ y in Ioc ((1 + ε) * t') t', φ y / ((1 + ε) * (-t'))
        ≤ ∫ y in Ioc ((1 + ε) * t') t', φ y / (ρ * y - (1 + ρ) * t') := by
          refine setIntegral_mono_on
            ((integrable_gaussianPDFReal 0 1).integrableOn.div_const _)
            (hJ_int.mono_set hsub) measurableSet_Ioc fun y hy => ?_
          have hpos : 0 < ρ * y - (1 + ρ) * t' := by nlinarith [hy.2]
          have hupp : ρ * y - (1 + ρ) * t' ≤ (1 + ε) * (-t') := by
            have h1 : ρ * y ≤ ρ * ((1 + ε) * t') := mul_le_mul_of_nonpos_left hy.1.le hρ1
            have h2 : 0 ≤ (1 + ρ) * ε * (-t') := mul_nonneg (mul_nonneg (by linarith) hε.le)
              (by linarith)
            linarith
          exact div_le_div_of_nonneg_left (gaussianPDFReal_nonneg _ _ _) hpos hupp
      _ ≤ ∫ y in Iic t', φ y / (ρ * y - (1 + ρ) * t') :=
          setIntegral_mono_set hJ_int (ae_restrict_of_forall_mem measurableSet_Iic hnonneg)
            (Eventually.of_forall hsub)
  -- Step 3: bound the tail ratio `Φ((1 + ε) t') / Φ(t') ≤ 2 * exp(-ε * t²)`.
  have htail : Φ ((1 + ε) * t') ≤ 2 * rexp (-ε * t ^ 2) * Φ t' := by
    have h1 : Φ ((1 + ε) * t') < φ ((1 + ε) * t') / (-((1 + ε) * t')) :=
      cdf_gaussianReal_lt_div_neg (by nlinarith)
    have h2 : t' ^ 2 / (t' ^ 2 + 1) * (φ t' / (-t')) < Φ t' :=
      div_sq_add_one_mul_gaussianPDFReal_lt_cdf ht'
    have ht'2 : 1 ≤ t' ^ 2 := by nlinarith
    have hhalf : (1 / 2 : ℝ) ≤ t' ^ 2 / (t' ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hφ_ratio : φ ((1 + ε) * t') ≤ rexp (-ε * t ^ 2) * φ t' := by
      simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
      rw [mul_left_comm (rexp _), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have hsq : t ^ 2 ≤ t' ^ 2 := by nlinarith
      nlinarith [sq_nonneg (ε * t')]
    have hdiv_le : φ ((1 + ε) * t') / (-((1 + ε) * t')) ≤ rexp (-ε * t ^ 2) * (φ t' / (-t')) := by
      have h1e : 1 ≤ 1 + ε := by linarith
      calc φ ((1 + ε) * t') / (-((1 + ε) * t'))
          ≤ φ ((1 + ε) * t') / (-t') :=
            div_le_div_of_nonneg_left (gaussianPDFReal_nonneg _ _ _) (by linarith) (by nlinarith)
        _ ≤ (rexp (-ε * t ^ 2) * φ t') / (-t') :=
            div_le_div_of_nonneg_right hφ_ratio (by linarith)
        _ = rexp (-ε * t ^ 2) * (φ t' / (-t')) := by ring
    have hΦ_ge : (1 / 2) * (φ t' / (-t')) ≤ Φ t' :=
      (mul_le_mul_of_nonneg_right hhalf (div_nonneg (gaussianPDFReal_nonneg _ _ _)
        (by linarith))).trans h2.le
    calc Φ ((1 + ε) * t') ≤ φ ((1 + ε) * t') / (-((1 + ε) * t')) := h1.le
      _ ≤ rexp (-ε * t ^ 2) * (φ t' / (-t')) := hdiv_le
      _ = 2 * rexp (-ε * t ^ 2) * ((1 / 2) * (φ t' / (-t'))) := by ring
      _ ≤ 2 * rexp (-ε * t ^ 2) * Φ t' :=
          mul_le_mul_of_nonneg_left hΦ_ge (by positivity)
  have hcoeff : s * φ t * (Φ t' / (-t')) = (1 + ρ) * (φ t / (-t)) * Φ t' := by
    have hst' : s * t = (1 + ρ) * t' := mul_sqrt_one_sub_sq_eq hρ0 hρ1
    have ht0 : -t ≠ 0 := by linarith
    have ht'0 : -t' ≠ 0 := by linarith
    rw [← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_div_iff ht'0 ht0]
    linear_combination -φ t * Φ t' * hst'
  have hsub_ge : (1 - 2 * rexp (-ε * t ^ 2)) / (1 + ε) * (Φ t' / (-t')) ≤
      (Φ t' - Φ ((1 + ε) * t')) / ((1 + ε) * (-t')) := by
    have hnum : (1 - 2 * rexp (-ε * t ^ 2)) * Φ t' ≤ Φ t' - Φ ((1 + ε) * t') := by linarith
    calc (1 - 2 * rexp (-ε * t ^ 2)) / (1 + ε) * (Φ t' / (-t'))
        = ((1 - 2 * rexp (-ε * t ^ 2)) * Φ t') / ((1 + ε) * (-t')) := by rw [div_mul_div_comm]
      _ ≤ (Φ t' - Φ ((1 + ε) * t')) / ((1 + ε) * (-t')) :=
          div_le_div_of_nonneg_right hnum (mul_nonneg (by linarith) (by linarith))
  calc t ^ 2 / (t ^ 2 + 1) * ((1 - 2 * rexp (-ε * t ^ 2)) / (1 + ε)) *
        ((1 + ρ) * (φ t / (-t)) * Φ t')
      = t ^ 2 / (t ^ 2 + 1) * (s * φ t *
          ((1 - 2 * rexp (-ε * t ^ 2)) / (1 + ε) * (Φ t' / (-t')))) := by
        rw [← hcoeff]; ring
    _ ≤ t ^ 2 / (t ^ 2 + 1) * (s * φ t *
          ∫ y in Iic t', φ y / (ρ * y - (1 + ρ) * t')) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hsub_ge.trans hstep2)
            (mul_nonneg hs.le (gaussianPDFReal_nonneg _ _ _)))
          (by positivity)
    _ ≤ gaussianQuadrant ρ μ μ := hstep1

/-- Uniform small-volume asymptotic equivalence: for any `ρ : ℝ → ℝ` in `(-1, 0]`,
`Γ_{ρ(μ)}(μ) / ((1 + ρ(μ)) (φ(Φ⁻¹(μ)) / (-Φ⁻¹(μ))) Φ(Φ⁻¹(μ) √((1 - ρ(μ)) / (1 + ρ(μ))))) → 1`
as `μ → 0⁺`. -/
theorem tendsto_gaussianQuadrant_diag_div (ρ : ℝ → ℝ)
    (hρ : ∀ μ, -1 < ρ μ ∧ ρ μ ≤ 0) :
    Tendsto (fun μ => gaussianQuadrant (ρ μ) μ μ /
      ((1 + ρ μ) * (φ (gaussianQuantile μ) / (-gaussianQuantile μ)) *
        Φ (gaussianQuantile μ * √((1 - ρ μ) / (1 + ρ μ))))) (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set ε := min (δ / 4) (1 / 2)
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_le : ε ≤ δ / 4 := min_le_left _ _
  have hΦm1_pos : 0 < Φ (-1) := cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) (-1)
  have hΦm1_half : Φ (-1) < 1 / 2 := by
    rw [one_div, ← cdf_gaussianReal_zero_zero one_ne_zero]
    exact strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  -- Choose threshold so `t² / (t² + 1) * (1 - 2 exp(-ε t²)) / (1 + ε) > 1 - δ`.
  have hlim_lo : Tendsto (fun t : ℝ => t ^ 2 / (t ^ 2 + 1) *
      ((1 - 2 * rexp (-ε * t ^ 2)) / (1 + ε))) atBot (𝓝 (1 / (1 + ε))) := by
    have ht2 : Tendsto (fun t : ℝ => t ^ 2) atBot atTop := by
      have hneg : Tendsto (fun t : ℝ => -t) atBot atTop := tendsto_neg_atBot_atTop
      simpa only [Function.comp_def, neg_sq] using
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hneg
    have h1 : Tendsto (fun t : ℝ => t ^ 2 / (t ^ 2 + 1)) atBot (𝓝 1) := by
      have hinv : Tendsto (fun t : ℝ => (1 + (t ^ 2)⁻¹)⁻¹) atBot (𝓝 1) := by
        have := ((tendsto_inv_atTop_zero.comp ht2).const_add 1).inv₀ (by norm_num)
        simpa using this
      refine hinv.congr' ?_
      filter_upwards [eventually_lt_atBot (-1 : ℝ)] with t ht
      have ht0 : t ≠ 0 := by linarith
      field_simp
    have h2 : Tendsto (fun t : ℝ => (1 - 2 * rexp (-ε * t ^ 2)) / (1 + ε)) atBot
        (𝓝 (1 / (1 + ε))) := by
      have hexp : Tendsto (fun t : ℝ => rexp (-ε * t ^ 2)) atBot (𝓝 0) :=
        tendsto_exp_atBot.comp (by
          simpa only [Function.comp_def, neg_mul] using
            tendsto_neg_atTop_atBot.comp (ht2.const_mul_atTop hε0))
      simpa using ((hexp.const_mul 2).const_sub 1).div_const (1 + ε)
    simpa using h1.mul h2
  have hgt : 1 - δ < 1 / (1 + ε) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have hev_t := (hlim_lo.comp tendsto_gaussianQuantile_nhdsGT_zero).eventually (Ioi_mem_nhds hgt)
  filter_upwards [Ioo_mem_nhdsGT hΦm1_pos, hev_t] with μ hμ hlo
  have hρ0 := (hρ μ).1
  have hρ1 := (hρ μ).2
  set t := gaussianQuantile μ
  have htle : t ≤ -1 := by
    have hΦ1 : Φ (-1) < 1 := cdf_lt_one (gaussianReal_absolutelyContinuous' 0 one_ne_zero) (-1)
    have := strictMonoOn_gaussianQuantile.monotoneOn ⟨hμ.1, hμ.2.trans hΦ1⟩ ⟨hΦm1_pos, hΦ1⟩
      hμ.2.le
    simpa only [t, gaussianQuantile_cdf] using this
  have hden_pos : 0 < (1 + ρ μ) * (φ t / (-t)) * Φ (t * √((1 - ρ μ) / (1 + ρ μ))) :=
    mul_pos (mul_pos (by linarith) (div_pos (gaussianPDFReal_pos 0 1 t one_ne_zero) (by linarith)))
      (cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) _)
  have hupp := gaussianQuadrant_diag_le_asymp hρ0 hρ1 hμ.1 (hμ.2.trans hΦm1_half)
  have hlow := gaussianQuadrant_diag_ge_asymp hρ0 hρ1 hμ.1 hμ.2.le hε0
  have hdiv_le : gaussianQuadrant (ρ μ) μ μ /
      ((1 + ρ μ) * (φ t / (-t)) * Φ (t * √((1 - ρ μ) / (1 + ρ μ)))) ≤ 1 :=
    (div_le_one hden_pos).2 hupp
  have hdiv_ge : 1 - δ < gaussianQuadrant (ρ μ) μ μ /
      ((1 + ρ μ) * (φ t / (-t)) * Φ (t * √((1 - ρ μ) / (1 + ρ μ)))) := by
    rw [lt_div_iff₀ hden_pos]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlo hden_pos) hlow
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Explicit power-law lower bound: for every `μ ∈ (0, Φ(-10)]` and every `-1 < ρ ≤ 0`,
`Γ_ρ(μ) ≥ (1 / 2) * μ ^ (2 / (1 + ρ)) * (1 + ρ) ^ (3 / 2)`. -/
theorem gaussianQuadrant_diag_ge_of_le_cdf_neg_ten {ρ μ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ ≤ 0)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ Φ (-10)) :
    (1 / 2 : ℝ) * μ ^ (2 / (1 + ρ)) * (1 + ρ) ^ ((3 : ℝ) / 2) ≤
      gaussianQuadrant ρ μ μ := by
  have hΦ10_lt : Φ (-10) < 1 := cdf_lt_one (gaussianReal_absolutelyContinuous' 0 one_ne_zero) (-10)
  have hΦ10_pos : 0 < Φ (-10) := cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) (-10)
  have hΦ10_le1 : Φ (-10) ≤ Φ (-1) := monotone_cdf _ (by norm_num)
  have hμIoo : μ ∈ Ioo 0 1 := ⟨hμ0, hμ1.trans_lt hΦ10_lt⟩
  set t := gaussianQuantile μ
  have htle : t ≤ -10 := by
    have := strictMonoOn_gaussianQuantile.monotoneOn hμIoo ⟨hΦ10_pos, hΦ10_lt⟩ hμ1
    simpa only [t, gaussianQuantile_cdf] using this
  have ht : t < 0 := by linarith
  have h1p : 0 < 1 + ρ := by linarith
  have h1m : 0 < 1 - ρ := by linarith
  set t' := t * √((1 - ρ) / (1 + ρ))
  have ht'_le_t : t' ≤ t := mul_sqrt_ratio_le_self hρ0 hρ1 ht
  have ht' : t' < 0 := ht'_le_t.trans_lt ht
  -- Apply the uniform lower bound with `ε = 1 / 10`.
  have hbase := gaussianQuadrant_diag_ge_asymp hρ0 hρ1 hμ0 (hμ1.trans hΦ10_le1)
    (by norm_num : (0 : ℝ) < 1 / 10)
  -- Lower bound `Φ(t')` by `(t'² / (t'² + 1)) * (φ(t') / (-t'))`.
  have hΦt' := (div_sq_add_one_mul_gaussianPDFReal_lt_cdf ht').le
  have ht2 : 100 ≤ t ^ 2 := by nlinarith
  have ht'2 : 100 ≤ t' ^ 2 := by nlinarith
  have hf1 : (100 / 101 : ℝ) ≤ t ^ 2 / (t ^ 2 + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hf2 : (100 / 101 : ℝ) ≤ t' ^ 2 / (t' ^ 2 + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hexp_bound : 2 * rexp (-(1 / 10) * t ^ 2) ≤ 1 / 100 := by
    have h10 : 10 ≤ (1 / 10 : ℝ) * t ^ 2 := by linarith
    have he1 : (2 : ℝ) ≤ rexp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have he10 : (1024 : ℝ) ≤ rexp 10 := by
      have hpow : (2 : ℝ) ^ 10 ≤ rexp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) he1 10
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      exact hpow
    have hexp_ge : (1024 : ℝ) ≤ rexp ((1 / 10) * t ^ 2) := he10.trans (Real.exp_le_exp.2 h10)
    have hneg : rexp (-(1 / 10) * t ^ 2) = (rexp ((1 / 10) * t ^ 2))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [hneg]
    have hinv : (rexp ((1 / 10) * t ^ 2))⁻¹ ≤ (1024 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hexp_ge
    linarith
  have hf3 : (90 / 100 : ℝ) ≤ (1 - 2 * rexp (-(1 / 10) * t ^ 2)) / (1 + 1 / 10) := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hconst_prod : (4 / 5 : ℝ) ≤
      (t ^ 2 / (t ^ 2 + 1)) * ((1 - 2 * rexp (-(1 / 10) * t ^ 2)) / (1 + 1 / 10)) *
        (t' ^ 2 / (t' ^ 2 + 1)) := by
    have hprod1 : (100 / 101 : ℝ) * (90 / 100) ≤
        (t ^ 2 / (t ^ 2 + 1)) * ((1 - 2 * rexp (-(1 / 10) * t ^ 2)) / (1 + 1 / 10)) :=
      mul_le_mul hf1 hf3 (by norm_num) (by positivity)
    have hprod2 : (100 / 101 : ℝ) * (90 / 100) * (100 / 101) ≤
        (t ^ 2 / (t ^ 2 + 1)) * ((1 - 2 * rexp (-(1 / 10) * t ^ 2)) / (1 + 1 / 10)) *
          (t' ^ 2 / (t' ^ 2 + 1)) :=
      mul_le_mul hprod1 hf2 (by norm_num) (by positivity)
    linarith
  -- Key algebraic identity comparing `(1+ρ) (φ(t)/(-t)) (φ(t')/(-t'))` with
  -- `(φ(t)/(-t))^(2/(1+ρ))`.
  have hmain_pos : 0 < φ t / (-t) := div_pos (gaussianPDFReal_pos 0 1 t one_ne_zero) (by linarith)
  have hkey : (1 / √2) * (φ t / (-t)) ^ (2 / (1 + ρ)) * (1 + ρ) ^ ((3 : ℝ) / 2) ≤
      (1 + ρ) * (φ t / (-t)) * (φ t' / (-t')) := by
    have hsqrt2pi_pos : 0 < √(2 * π) := by positivity
    have hA_ge1 : 1 ≤ √(2 * π) * (-t) := by
      have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
      have h1 : (1 : ℝ) ≤ √(2 * π) := by rw [one_le_sqrt]; linarith
      nlinarith
    have h1m_lt2 : 1 - ρ < 2 := by linarith
    have hsqrt_1m : √(1 - ρ) ≤ √2 := sqrt_le_sqrt h1m_lt2.le
    have hexp_eq : φ t * φ t' = (2 * π)⁻¹ * rexp (-(t ^ 2 / (1 + ρ))) := by
      simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
      have hsq2pi : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
        rw [← mul_inv, mul_self_sqrt (by positivity)]
      have ht'sq : t' ^ 2 = t ^ 2 * ((1 - ρ) / (1 + ρ)) := by
        simp only [t', mul_pow, sq_sqrt (div_nonneg h1m.le h1p.le)]
      have harg : -t ^ 2 / 2 + -t' ^ 2 / 2 = -(t ^ 2 / (1 + ρ)) := by
        rw [ht'sq]; field_simp; ring
      calc (√(2 * π))⁻¹ * rexp (-t ^ 2 / 2) * ((√(2 * π))⁻¹ * rexp (-t' ^ 2 / 2))
          = ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) * (rexp (-t ^ 2 / 2) * rexp (-t' ^ 2 / 2)) := by ring
        _ = (2 * π)⁻¹ * rexp (-t ^ 2 / 2 + -t' ^ 2 / 2) := by rw [hsq2pi, ← Real.exp_add]
        _ = (2 * π)⁻¹ * rexp (-(t ^ 2 / (1 + ρ))) := by rw [harg]
    have hrpow_eq : (φ t / (-t)) ^ (2 / (1 + ρ)) =
        (√(2 * π) * (-t)) ^ (-(2 / (1 + ρ))) * rexp (-(t ^ 2 / (1 + ρ))) := by
      have hrew : φ t / (-t) = (√(2 * π) * (-t))⁻¹ * rexp (-t ^ 2 / 2) := by
        simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
        rw [mul_inv]; ring
      rw [hrew, Real.mul_rpow (by positivity) (exp_nonneg _), Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), ← Real.exp_mul]
      congr 2
      field_simp
    have hpow_ge : (√(2 * π) * (-t)) ^ (-(2 / (1 + ρ))) ≤ (√(2 * π) * (-t)) ^ (-2 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le hA_ge1 ?_
      rw [neg_le_neg_iff, le_div_iff₀ h1p]
      linarith
    have hsq_inv : (√(2 * π) * (-t)) ^ (-2 : ℝ) = (2 * π)⁻¹ * ((-t) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast, mul_pow, sq_sqrt (by positivity), mul_inv]
    have h1p32 : (1 + ρ) ^ ((3 : ℝ) / 2) = (1 + ρ) * √(1 + ρ) := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add h1p, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hLHS_le : (1 / √2) * (φ t / (-t)) ^ (2 / (1 + ρ)) * (1 + ρ) ^ ((3 : ℝ) / 2) ≤
        (1 / √(1 - ρ)) * ((2 * π)⁻¹ * ((-t) ^ 2)⁻¹ * rexp (-(t ^ 2 / (1 + ρ)))) *
          ((1 + ρ) * √(1 + ρ)) := by
      rw [hrpow_eq, h1p32]
      have h1 : (1 / √2) ≤ (1 / √(1 - ρ)) :=
        one_div_le_one_div_of_le (sqrt_pos.2 h1m) hsqrt_1m
      have h2 : (√(2 * π) * (-t)) ^ (-(2 / (1 + ρ))) * rexp (-(t ^ 2 / (1 + ρ))) ≤
          (2 * π)⁻¹ * ((-t) ^ 2)⁻¹ * rexp (-(t ^ 2 / (1 + ρ))) := by
        rw [← hsq_inv]
        exact mul_le_mul_of_nonneg_right hpow_ge (exp_nonneg _)
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    refine hLHS_le.trans_eq ?_
    have hRHS_eq : (1 + ρ) * (φ t / (-t)) * (φ t' / (-t')) =
        (1 + ρ) * (φ t * φ t') / ((-t) * (-t')) := by ring
    rw [hRHS_eq, hexp_eq]
    have hnt' : -t' = (-t) * √((1 - ρ) / (1 + ρ)) := by simp only [t']; ring
    rw [hnt', Real.sqrt_div h1m.le]
    have hs1 : √(1 - ρ) ≠ 0 := (sqrt_pos.2 h1m).ne'
    have hs2 : √(1 + ρ) ≠ 0 := (sqrt_pos.2 h1p).ne'
    have hnt : -t ≠ 0 := by linarith
    have h2pi : (2 * π) ≠ 0 := by positivity
    field_simp
  -- Combine: `μ < φ(t) / (-t)` implies `μ ^ (2 / (1 + ρ)) ≤ (φ(t) / (-t)) ^ (2 / (1 + ρ))`.
  have hμ_le : μ ^ (2 / (1 + ρ)) ≤ (φ t / (-t)) ^ (2 / (1 + ρ)) := by
    have hlt : μ < φ t / (-t) := by
      have := cdf_gaussianReal_lt_div_neg ht
      rwa [cdf_gaussianQuantile hμIoo] at this
    exact Real.rpow_le_rpow hμ0.le hlt.le (by positivity)
  have h45 : (1 / 2 : ℝ) ≤ (4 / 5) * (1 / √2) := by
    have hsq : ((1 / 2 : ℝ)) ^ 2 ≤ ((4 / 5) * (1 / √2)) ^ 2 := by
      simp only [mul_pow, div_pow, one_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) two_ne_zero).1 hsq
  calc (1 / 2 : ℝ) * μ ^ (2 / (1 + ρ)) * (1 + ρ) ^ ((3 : ℝ) / 2)
      ≤ (4 / 5) * ((1 / √2) * (φ t / (-t)) ^ (2 / (1 + ρ)) * (1 + ρ) ^ ((3 : ℝ) / 2)) := by
        have h1 : (1 / 2 : ℝ) * μ ^ (2 / (1 + ρ)) ≤
            (4 / 5) * (1 / √2) * (φ t / (-t)) ^ (2 / (1 + ρ)) :=
          mul_le_mul h45 hμ_le (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (1 + ρ) ^ ((3 : ℝ) / 2))
        linarith
    _ ≤ (4 / 5) * ((1 + ρ) * (φ t / (-t)) * (φ t' / (-t'))) :=
        mul_le_mul_of_nonneg_left hkey (by norm_num)
    _ ≤ (t ^ 2 / (t ^ 2 + 1)) * ((1 - 2 * rexp (-(1 / 10) * t ^ 2)) / (1 + 1 / 10)) *
          (t' ^ 2 / (t' ^ 2 + 1)) * ((1 + ρ) * (φ t / (-t)) * (φ t' / (-t'))) :=
        mul_le_mul_of_nonneg_right hconst_prod
          (mul_nonneg (mul_nonneg h1p.le hmain_pos.le)
            (div_nonneg (gaussianPDFReal_nonneg _ _ _) (by linarith)))
    _ = (t ^ 2 / (t ^ 2 + 1)) * ((1 - 2 * rexp (-(1 / 10) * t ^ 2)) / (1 + 1 / 10)) *
          ((1 + ρ) * (φ t / (-t)) * (t' ^ 2 / (t' ^ 2 + 1) * (φ t' / (-t')))) := by ring
    _ ≤ (t ^ 2 / (t ^ 2 + 1)) * ((1 - 2 * rexp (-(1 / 10) * t ^ 2)) / (1 + 1 / 10)) *
          ((1 + ρ) * (φ t / (-t)) * Φ t') := by
        have hfac_nn : 0 ≤ (t ^ 2 / (t ^ 2 + 1)) *
            ((1 - 2 * rexp (-(1 / 10) * t ^ 2)) / (1 + 1 / 10)) := by
          exact mul_nonneg (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hΦt' (mul_nonneg h1p.le hmain_pos.le)) hfac_nn
    _ ≤ gaussianQuadrant ρ μ μ := hbase

/-- Small-volume power-law lower bound: for all sufficiently small `μ > 0` and `-1 < ρ < 0`,
`Γ_ρ(μ) ≥ (1 / 2) * μ ^ (2 / (1 + ρ)) * (1 + ρ) ^ (3 / 2)`. -/
theorem exists_gaussianQuadrant_diag_ge :
    ∃ μ₀ > 0, ∀ μ ∈ Ioo 0 μ₀, ∀ ρ ∈ Ioo (-1 : ℝ) 0,
      (1 / 2 : ℝ) * μ ^ (2 / (1 + ρ)) * (1 + ρ) ^ ((3 : ℝ) / 2) ≤
        gaussianQuadrant ρ μ μ :=
  ⟨Φ (-10), cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) (-10),
    fun _ hμ _ hρ => gaussianQuadrant_diag_ge_of_le_cdf_neg_ten hρ.1 hρ.2.le hμ.1 hμ.2.le⟩

end ProbabilityTheory
