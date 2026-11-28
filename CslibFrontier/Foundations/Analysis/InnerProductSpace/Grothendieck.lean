module

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Krivine's Proof of Grothendieck's Inequality

Proves the real Grothendieck inequality with Krivine's constant `π / (2 ln(1 + √2))` under standard
Lean axioms via the Gaussian sign identity and odd-degree tensor-power embeddings.

## Main definitions

* `CslibFrontier.Foundations.Analysis.krivineConst`: Krivine's constant `π / (2 ln(1 + √2))`.

## Main results

* `CslibFrontier.Foundations.Analysis.krivineConst_lt_two`: `krivineConst < 2`.
* `CslibFrontier.Foundations.Analysis.grothendieck_inequality`: every finite real matrix whose
  `{±1}` bilinear forms are bounded by `C` has Hilbert-space unit-ball bilinear forms bounded in
  magnitude by `krivineConst * C`.
-/

public section

namespace CslibFrontier.Foundations.Analysis

open Finset MeasureTheory ProbabilityTheory Cslib Cslib.BitString

/-! ### 1. Krivine Constant and Numerical Bound -/

/-- Krivine's constant `K_G^{\mathrm{Krivine}} = π / (2 ln(1 + √2))`. -/
noncomputable def krivineConst : ℝ :=
  Real.pi / (2 * Real.log (1 + Real.sqrt 2))

private theorem one_add_sqrt_two_pos : 0 < 1 + Real.sqrt 2 := by positivity

private theorem sinh_log_one_add_sqrt_two : Real.sinh (Real.log (1 + Real.sqrt 2)) = 1 := by
  rw [Real.sinh_log one_add_sqrt_two_pos]
  have hinv : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 := by
    have hmul : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    exact inv_eq_of_mul_eq_one_right hmul
  rw [hinv]
  ring

private theorem log_one_add_sqrt_two_pos : 0 < Real.log (1 + Real.sqrt 2) := by
  apply Real.log_pos
  have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private theorem log_one_add_sqrt_two_lt_pi_div_two :
    Real.log (1 + Real.sqrt 2) < Real.pi / 2 := by
  have h1 : 1 + Real.sqrt 2 < Real.exp 1 := by
    have hsq : Real.sqrt 2 < 1.5 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have he : (2.718 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    linarith
  have hlog : Real.log (1 + Real.sqrt 2) < 1 := by
    rw [Real.log_lt_iff_lt_exp one_add_sqrt_two_pos]; exact h1
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  linarith

/-- Krivine's constant is strictly less than `2`, so `4 * krivineConst < 8`. -/
theorem krivineConst_lt_two : krivineConst < 2 := by
  rw [krivineConst, div_lt_iff₀ (by linarith [log_one_add_sqrt_two_pos])]
  have hpi : Real.pi < 13 / 4 := by
    have := Real.pi_lt_d2; linarith
  have hexp1 : Real.exp 1 < 2.72 := by
    have := Real.exp_one_lt_d9; linarith
  have hexp3 : Real.exp 3 < 20.13 := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith [sq_nonneg (Real.exp 1)]
  have hexp_q : Real.exp (1 / 4) < 1.3 := by
    have h4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    by_contra hge
    push Not at hge
    have hpow : (1.3 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hge 4
    rw [h4] at hpow
    norm_num at hpow
    linarith
  have hexp13 : Real.exp (13 / 4) < (1 + Real.sqrt 2) ^ 4 := by
    have hsplit : Real.exp (13 / 4) = Real.exp 3 * Real.exp (1 / 4) := by
      rw [← Real.exp_add]; norm_num
    rw [hsplit]
    have hprod : Real.exp 3 * Real.exp (1 / 4) < 20.13 * 1.3 :=
      mul_lt_mul'' hexp3 hexp_q (Real.exp_pos _).le (Real.exp_pos _).le
    have hsq2 : (1.4 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hexpand : (1 + Real.sqrt 2) ^ 4 = 17 + 12 * Real.sqrt 2 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (1 + Real.sqrt 2) ^ 4
          = ((1 + Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = (1 + 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = (3 + 2 * Real.sqrt 2) ^ 2 := by rw [hsq]; ring
        _ = 9 + 12 * Real.sqrt 2 + 4 * Real.sqrt 2 ^ 2 := by ring
        _ = 17 + 12 * Real.sqrt 2 := by rw [hsq]; ring
    linarith
  have hlog : (13 / 4 : ℝ) < 4 * Real.log (1 + Real.sqrt 2) := by
    have h1 : (13 / 4 : ℝ) < Real.log ((1 + Real.sqrt 2) ^ 4) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]; exact hexp13
    rwa [Real.log_pow] at h1
  linarith

/-! ### 2. The 2D and `d`-Dimensional Gaussian Sign Identities -/

/-- Binary sign function taking values strictly in `{-1, 1}`. -/
private noncomputable def sgn (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

private theorem sgn_mul_pos {r t : ℝ} (hr : 0 < r) : sgn (r * t) = sgn t := by
  simp only [sgn, mul_nonneg_iff_of_pos_left hr]

private theorem sgn_neg_of_ne_zero {t : ℝ} (ht : t ≠ 0) : sgn (-t) = -sgn t := by
  simp only [sgn]
  by_cases h : 0 ≤ t
  · have hlt : 0 < t := lt_of_le_of_ne h (Ne.symm ht)
    simp [h, not_le.mpr (neg_lt_zero.mpr hlt)]
  · have hlt : t < 0 := not_le.mp h
    simp [h, le_of_lt (neg_pos.mpr hlt)]

private theorem abs_sgn (t : ℝ) : |sgn t| = 1 := by
  simp only [sgn]; split_ifs <;> norm_num

private theorem measurable_sgn : Measurable sgn :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Angular integral `∫_{(-π, π)} sgn(cos θ) * sgn(cos(θ - φ)) dθ = 2 (π - 2 φ)` for
`φ ∈ [0, π]`. -/
private theorem integral_sgn_cos_mul_cos_sub {φ : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ Real.pi) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, sgn (Real.cos θ) * sgn (Real.cos (θ - φ)) =
      2 * (Real.pi - 2 * φ) := by
  set F : ℝ → ℝ := fun θ => sgn (Real.cos θ) * sgn (Real.cos (θ - φ))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hF_meas : Measurable F :=
    (measurable_sgn.comp Real.continuous_cos.measurable).mul
      (measurable_sgn.comp (Real.continuous_cos.measurable.comp (measurable_id.sub_const φ)))
  have hF_bd : ∀ θ, ‖F θ‖ ≤ 1 := fun θ => by
    simp only [F, Real.norm_eq_abs, abs_mul, abs_sgn, mul_one, le_rfl]
  have hF_int : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b =>
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hF_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hF_bd)
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hF_int (-Real.pi) (-(Real.pi / 2))) (hF_int (-(Real.pi / 2)) (Real.pi / 2))).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hF_int (-Real.pi) (Real.pi / 2)) (hF_int (Real.pi / 2) Real.pi)).symm
  rw [hsplit2, hsplit1]
  have hmid : ∫ θ in -(Real.pi / 2)..(Real.pi / 2), F θ = Real.pi - 2 * φ := by
    have hs := (intervalIntegral.integral_add_adjacent_intervals
      (hF_int (-(Real.pi / 2)) (φ - Real.pi / 2)) (hF_int (φ - Real.pi / 2) (Real.pi / 2))).symm
    rw [hs]
    have hleft : ∫ θ in -(Real.pi / 2)..(φ - Real.pi / 2), F θ =
        ∫ _ in -(Real.pi / 2)..(φ - Real.pi / 2), (-1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [Set.uIoc_of_le (by linarith)]
      have hae : ∀ᵐ θ ∂volume.restrict (Set.Ioc (-(Real.pi / 2)) (φ - Real.pi / 2)),
          θ ∈ Set.Ioo (-(Real.pi / 2)) (φ - Real.pi / 2) := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        have hsing : ({φ - Real.pi / 2} : Set ℝ)ᶜ ∈ ae volume := by
          rw [MeasureTheory.mem_ae_iff, compl_compl]; exact measure_singleton _
        filter_upwards [hsing] with θ hne hmem
        exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
      filter_upwards [hae] with θ ⟨hlo, hhi⟩
      have hcos1 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hlo, by linarith⟩
      have hcos2 : Real.cos (θ - φ) < 0 := by
        have hshift : Real.cos (θ - φ) = -Real.cos (θ - φ + Real.pi) := by
          rw [Real.cos_add_pi, neg_neg]
        rw [hshift, neg_lt_zero]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      simp [F, sgn, hcos1.le, not_le.mpr hcos2]
    have hright : ∫ θ in (φ - Real.pi / 2)..(Real.pi / 2), F θ =
        ∫ _ in (φ - Real.pi / 2)..(Real.pi / 2), (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [Set.uIoc_of_le (by linarith)]
      have hae : ∀ᵐ θ ∂volume.restrict (Set.Ioc (φ - Real.pi / 2) (Real.pi / 2)),
          θ ∈ Set.Ioo (φ - Real.pi / 2) (Real.pi / 2) := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        have hsing : ({Real.pi / 2} : Set ℝ)ᶜ ∈ ae volume := by
          rw [MeasureTheory.mem_ae_iff, compl_compl]; exact measure_singleton _
        filter_upwards [hsing] with θ hne hmem
        exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
      filter_upwards [hae] with θ ⟨hlo, hhi⟩
      have hcos1 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩
      have hcos2 : 0 < Real.cos (θ - φ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      simp [F, sgn, hcos1.le, hcos2.le]
    rw [hleft, hright, intervalIntegral.integral_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hpi_shift : ∀ᵐ θ ∂volume, F (θ + Real.pi) = F θ := by
    have hzero1 : ({θ : ℝ | Real.cos θ = 0} : Set ℝ) = ⋃ k : ℤ, {(2 * k + 1) * (Real.pi / 2)} := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff, Real.cos_eq_zero_iff]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k, by linarith⟩
      · rintro ⟨k, hk⟩; exact ⟨k, by linarith⟩
    have hmeas_cos_zero : volume {θ : ℝ | Real.cos θ = 0} = 0 := by
      rw [hzero1]; exact measure_iUnion_null fun k => measure_singleton _
    have hmeas_cos_shift : volume {θ : ℝ | Real.cos (θ - φ) = 0} = 0 := by
      have hpre : {θ : ℝ | Real.cos (θ - φ) = 0} = (fun θ => θ - φ) ⁻¹' {t | Real.cos t = 0} := rfl
      rw [hpre, (measurePreserving_sub_right volume φ).measure_preimage
        (by
          rw [hzero1]
          exact (MeasurableSet.iUnion fun _ => measurableSet_singleton _).nullMeasurableSet)]
      exact hmeas_cos_zero
    have hae1 : ∀ᵐ θ ∂volume, Real.cos θ ≠ 0 := by
      rw [MeasureTheory.ae_iff]; simpa using hmeas_cos_zero
    have hae2 : ∀ᵐ θ ∂volume, Real.cos (θ - φ) ≠ 0 := by
      rw [MeasureTheory.ae_iff]; simpa using hmeas_cos_shift
    filter_upwards [hae1, hae2] with θ h1 h2
    have hsub : θ + Real.pi - φ = θ - φ + Real.pi := by ring
    simp only [F, Real.cos_add_pi, hsub, sgn_neg_of_ne_zero h1, sgn_neg_of_ne_zero h2]
    ring
  have houter1 : ∫ θ in (-Real.pi)..(-(Real.pi / 2)), F θ = ∫ θ in (0 : ℝ)..(Real.pi / 2), F θ := by
    have hsh := intervalIntegral.integral_comp_add_right F Real.pi
      (a := -Real.pi) (b := -(Real.pi / 2))
    have h1 : -Real.pi + Real.pi = 0 := by ring
    have h2 : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
    rw [h1, h2] at hsh
    rw [← hsh]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hpi_shift] with θ hθ _
    exact hθ.symm
  have houter2 : ∫ θ in (Real.pi / 2)..Real.pi, F θ = ∫ θ in (-(Real.pi / 2))..(0 : ℝ), F θ := by
    have hsh := intervalIntegral.integral_comp_add_right F Real.pi
      (a := -(Real.pi / 2)) (b := 0)
    have h1 : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
    have h2 : (0 : ℝ) + Real.pi = Real.pi := by ring
    rw [h1, h2] at hsh
    rw [← hsh]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hpi_shift] with θ hθ _
    exact hθ
  have houter_sum : (∫ θ in (-(Real.pi / 2))..(0 : ℝ), F θ) +
      (∫ θ in (0 : ℝ)..(Real.pi / 2), F θ) = ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), F θ :=
    intervalIntegral.integral_add_adjacent_intervals (hF_int _ _) (hF_int _ _)
  rw [houter1, houter2]
  linarith

/-- Radial integral `∫ r in Ioi 0, r * exp (-r^2 / 2) = 1`. -/
private theorem integral_radial_gaussian :
    ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(r ^ 2 / 2)) = 1 := by
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -Real.exp (-(x ^ 2 / 2))) (r * Real.exp (-(r ^ 2 / 2))) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-r) r := by
      have h0 := ((hasDerivAt_pow 2 r).div_const 2).neg
      have hval : -(((2 : ℕ) : ℝ) * r ^ (2 - 1) / 2) = -r := by norm_num
      rwa [hval] at h0
    have h2 := h1.exp.neg
    have hval : -(Real.exp (-(r ^ 2 / 2)) * -r) = r * Real.exp (-(r ^ 2 / 2)) := by ring
    rwa [hval] at h2
  have htend : Filter.Tendsto (fun x : ℝ => -Real.exp (-(x ^ 2 / 2))) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) Filter.atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      rw [Filter.tendsto_neg_atBot_iff]
      have hsq : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num)
      exact hsq.atTop_div_const (by norm_num)
    simpa using h0.neg
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun r hr => mul_nonneg (le_of_lt hr) (Real.exp_pos _).le) htend
  simpa using hval

/-- 2D standard Gaussian sign identity:
`𝔼_{(g₁, g₂) ~ N(0, I₂)} [sgn(g₁) * sgn(g₁ cos φ + g₂ sin φ)] = 1 - 2 φ / π` for `φ ∈ [0, π]`. -/
private theorem gaussian_sign_2d {φ : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ Real.pi) :
    ∫ p : ℝ × ℝ,
        gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2 *
          (sgn p.1 * sgn (p.1 * Real.cos φ + p.2 * Real.sin φ)) =
      1 - 2 * φ / Real.pi := by
  rw [← integral_comp_polarCoord_symm]
  have hpdf : ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
      p.1 • (gaussianPDFReal 0 1 (polarCoord.symm p).1 *
        gaussianPDFReal 0 1 (polarCoord.symm p).2 *
        (sgn (polarCoord.symm p).1 *
          sgn ((polarCoord.symm p).1 * Real.cos φ + (polarCoord.symm p).2 * Real.sin φ))) =
      ((2 * Real.pi)⁻¹ * (p.1 * Real.exp (-(p.1 ^ 2 / 2)))) *
        (sgn (Real.cos p.2) * sgn (Real.cos (p.2 - φ))) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    simp only [Set.mem_Ioi] at hr
    simp only [polarCoord_symm_apply, smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one,
      sub_zero]
    have hcomb : r * Real.cos θ * Real.cos φ + r * Real.sin θ * Real.sin φ =
        r * Real.cos (θ - φ) := by
      rw [Real.cos_sub]; ring
    rw [hcomb, sgn_mul_pos hr, sgn_mul_pos hr]
    have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ =
        (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hexp : Real.exp (-((r * Real.cos θ) ^ 2) / 2) * Real.exp (-((r * Real.sin θ) ^ 2) / 2) =
        Real.exp (-(r ^ 2 / 2)) := by
      rw [← Real.exp_add]
      congr 1
      have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      nlinarith
    calc r * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((r * Real.cos θ) ^ 2) / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((r * Real.sin θ) ^ 2) / 2)) *
            (sgn (Real.cos θ) * sgn (Real.cos (θ - φ))))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            (r * (Real.exp (-((r * Real.cos θ) ^ 2) / 2) *
              Real.exp (-((r * Real.sin θ) ^ 2) / 2))) *
            (sgn (Real.cos θ) * sgn (Real.cos (θ - φ))) := by ring
      _ = (2 * Real.pi)⁻¹ * (r * Real.exp (-(r ^ 2 / 2))) *
            (sgn (Real.cos θ) * sgn (Real.cos (θ - φ))) := by rw [hsqrt, hexp]
  rw [MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet hpdf]
  rw [polarCoord_target, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul
      (f := fun r => (2 * Real.pi)⁻¹ * (r * Real.exp (-(r ^ 2 / 2))))
      (g := fun θ => sgn (Real.cos θ) * sgn (Real.cos (θ - φ))),
    MeasureTheory.integral_const_mul,
    integral_radial_gaussian, integral_sgn_cos_mul_cos_sub hφ0 hφπ]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- `d`-dimensional standard Gaussian density `(2π)^{-d/2} exp(-‖g‖²/2)` on
`EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def stdGaussDensity (d : ℕ) (g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, gaussianPDFReal 0 1 (g.ofLp i)

private theorem stdGaussDensity_eq_exp (d : ℕ) (g : EuclideanSpace ℝ (Fin d)) :
    stdGaussDensity d g = (Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-(‖g‖ ^ 2 / 2)) := by
  simp only [stdGaussDensity, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq]
  congr 2
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem stdGaussDensity_nonneg (d : ℕ) (g : EuclideanSpace ℝ (Fin d)) :
    0 ≤ stdGaussDensity d g :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg 0 1 _

private theorem integral_stdGaussDensity (d : ℕ) :
    ∫ g : EuclideanSpace ℝ (Fin d), stdGaussDensity d g = 1 := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
  have hcomp := hmp.integral_comp'
    (g := fun x : Fin d → ℝ => ∏ i : Fin d, gaussianPDFReal 0 1 (x i))
  change ∫ g : EuclideanSpace ℝ (Fin d), stdGaussDensity d g =
    ∫ x : Fin d → ℝ, ∏ i : Fin d, gaussianPDFReal 0 1 (x i) at hcomp
  rw [hcomp, MeasureTheory.volume_pi, MeasureTheory.integral_fintype_prod_eq_prod]
  simp [integral_gaussianPDFReal_eq_one]

private theorem integrable_stdGaussDensity (d : ℕ) :
    Integrable (stdGaussDensity d) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
  have hpi : Integrable (fun x : Fin d → ℝ => ∏ i : Fin d, gaussianPDFReal 0 1 (x i))
      (volume : Measure (Fin d → ℝ)) := by
    rw [MeasureTheory.volume_pi]
    exact Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 1
  exact (hmp.integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr hpi

private theorem integrable_stdGaussDensity_mul_bounded {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ g, |f g| ≤ C) :
    Integrable (fun g => stdGaussDensity d g * f g) := by
  have hmeas_d : Measurable (fun g : EuclideanSpace ℝ (Fin d) => stdGaussDensity d g) := by
    simp_rw [stdGaussDensity_eq_exp]
    fun_prop
  refine ((integrable_stdGaussDensity d).const_mul (max C 0)).mono'
    (hmeas_d.mul hf).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussDensity_nonneg d g), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC g).trans (le_max_left _ _)) (stdGaussDensity_nonneg d g)

/-- **Grothendieck–Sheppard Gaussian sign identity** in arbitrary finite dimension `d`:
for any unit vectors `u, v ∈ ℝ^d`,
`𝔼_{g ~ N(0, I_d)} [sgn ⟨g, u⟩ * sgn ⟨g, v⟩] = (2 / π) * arcsin ⟨u, v⟩`. -/
private theorem gaussian_sign_inner {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∫ g : EuclideanSpace ℝ (Fin d),
        stdGaussDensity d g * (sgn (inner ℝ g u) * sgn (inner ℝ g v)) =
      (2 / Real.pi) * Real.arcsin (inner ℝ u v) := by
  set t := inner ℝ u v with ht_def
  have ht_le : |t| ≤ 1 := by
    have := abs_real_inner_le_norm u v
    rwa [hu, hv, mul_one] at this
  have ht1 : -1 ≤ t := (abs_le.mp ht_le).1
  have ht2 : t ≤ 1 := (abs_le.mp ht_le).2
  by_cases h1 : t = 1
  · have huv : u = v := by
      have hsq : ‖u - v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hu, hv, ← ht_def, h1]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    subst huv
    have hones : ∀ g : EuclideanSpace ℝ (Fin d), sgn (inner ℝ g u) * sgn (inner ℝ g u) = 1 := by
      intro g; simp only [sgn]; split_ifs <;> norm_num
    simp_rw [hones, mul_one, integral_stdGaussDensity]
    rw [h1, Real.arcsin_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  · by_cases hm1 : t = -1
    · have huv : v = -u := by
        have hsq : ‖v + u‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, hu, hv, real_inner_comm, ← ht_def, hm1]; ring
        exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      subst huv
      have hnull : volume {g : EuclideanSpace ℝ (Fin d) | inner ℝ g u = 0} = 0 := by
        let H : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
          LinearMap.ker (innerSL ℝ u).toLinearMap
        have hproper : H ≠ ⊤ := by
          intro htop
          have hmem : u ∈ H := htop.symm ▸ Submodule.mem_top
          have h0 : inner ℝ u u = 0 := hmem
          rw [real_inner_self_eq_norm_sq, hu] at h0; norm_num at h0
        have heq : {g : EuclideanSpace ℝ (Fin d) | inner ℝ g u = 0} = (H : Set _) := by
          ext g; simp [H, real_inner_comm]
        rw [heq]
        exact MeasureTheory.Measure.addHaar_submodule volume H hproper
      have hae : ∀ᵐ g ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
          stdGaussDensity d g * (sgn (inner ℝ g u) * sgn (inner ℝ g (-u))) =
            -(stdGaussDensity d g) := by
        have hne : ∀ᵐ g ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), inner ℝ g u ≠ 0 := by
          rw [MeasureTheory.ae_iff]; simpa using hnull
        filter_upwards [hne] with g hg
        rw [inner_neg_right, sgn_neg_of_ne_zero hg]
        have hsq : sgn (inner ℝ g u) * sgn (inner ℝ g u) = 1 := by
          simp only [sgn]; split_ifs <;> norm_num
        calc stdGaussDensity d g * (sgn (inner ℝ g u) * -sgn (inner ℝ g u))
            = -(stdGaussDensity d g * (sgn (inner ℝ g u) * sgn (inner ℝ g u))) := by ring
          _ = -stdGaussDensity d g := by rw [hsq, mul_one]
      rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_neg, integral_stdGaussDensity]
      rw [hm1, Real.arcsin_neg, Real.arcsin_one]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    · have ht_abs_lt : |t| < 1 := lt_of_le_of_ne ht_le fun h => by
        rcases eq_or_eq_neg_of_abs_eq h with hpos | hneg
        · exact h1 hpos
        · exact hm1 hneg
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht_abs_lt]
      set φ := Real.arccos t
      have hφ0 : 0 ≤ φ := Real.arccos_nonneg t
      have hφπ : φ ≤ Real.pi := Real.arccos_le_pi t
      have hcosφ : Real.cos φ = t := Real.cos_arccos ht1 ht2
      have hsinφ : Real.sin φ = Real.sqrt (1 - t ^ 2) := Real.sin_arccos t
      have hsinφ_pos : 0 < Real.sin φ := by rw [hsinφ]; exact Real.sqrt_pos.mpr h1mt2
      let e₁ : EuclideanSpace ℝ (Fin d) := u
      let e₂ : EuclideanSpace ℝ (Fin d) := (Real.sin φ)⁻¹ • (v - t • u)
      have he1_norm : ‖e₁‖ = 1 := hu
      have he12_inner : inner ℝ e₁ e₂ = 0 := by
        simp only [e₁, e₂, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hu,
          ← ht_def]
        ring
      have he2_norm : ‖e₂‖ = 1 := by
        have hsq : ‖e₂‖ ^ 2 = 1 := by
          have hsub : ‖v - t • u‖ ^ 2 = 1 - t ^ 2 := by
            rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, hv, inner_smul_right,
              real_inner_comm, ← ht_def]
            have hsqabs : |t| ^ 2 = t ^ 2 := sq_abs t
            nlinarith
          rw [show ‖e₂‖ ^ 2 = (Real.sin φ)⁻¹ ^ 2 * ‖v - t • u‖ ^ 2 by
            simp only [e₂, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsinφ_pos, mul_pow]]
          rw [hsub, inv_pow, hsinφ, Real.sq_sqrt h1mt2.le]
          exact inv_mul_cancel₀ h1mt2.ne'
        nlinarith [norm_nonneg e₂]
      have hv_eq : v = Real.cos φ • e₁ + Real.sin φ • e₂ := by
        simp only [e₁, e₂, hcosφ, smul_smul, mul_inv_cancel₀ hsinφ_pos.ne', one_smul]
        abel
      have hd2 : 2 ≤ d := by
        have hind : LinearIndependent ℝ ![e₁, e₂] := by
          refine Orthonormal.linearIndependent ?_
          rw [orthonormal_iff_ite]
          intro i j
          fin_cases i <;> fin_cases j <;>
            simp [he1_norm, he2_norm, he12_inner, real_inner_comm]
        have hle := hind.fintype_card_le_finrank
        simpa [finrank_euclideanSpace_fin] using hle
      let i0 : Fin d := ⟨0, by omega⟩
      let i1 : Fin d := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      let s : Set (Fin d) := {i0, i1}
      let vec : Fin d → EuclideanSpace ℝ (Fin d) := fun i => if i = i0 then e₁ else e₂
      have horth : Orthonormal ℝ (s.domRestrict vec) := by
        rw [orthonormal_iff_ite]
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        simp only [Set.domRestrict_apply, s, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp [vec, hi01, hi01.symm, he1_norm, he2_norm, he12_inner, real_inner_comm]
      obtain ⟨B, hB⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
      have hB0 : B i0 = e₁ := by
        have := hB i0 (by simp [s]); simpa [vec] using this
      have hB1 : B i1 = e₂ := by
        have := hB i1 (by simp [s]); simpa [vec, hi01.symm] using this
      let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := B.repr.symm
      rw [← Q.measurePreserving.integral_comp Q.toHomeomorph.measurableEmbedding (fun g =>
        stdGaussDensity d g * (sgn (inner ℝ g u) * sgn (inner ℝ g v)))]
      have hsimp : ∀ y : EuclideanSpace ℝ (Fin d),
          stdGaussDensity d (Q y) * (sgn (inner ℝ (Q y) u) * sgn (inner ℝ (Q y) v)) =
            stdGaussDensity d y *
              (sgn (y.ofLp i0) * sgn (y.ofLp i0 * Real.cos φ + y.ofLp i1 * Real.sin φ)) := by
        intro y
        have hdens : stdGaussDensity d (Q y) = stdGaussDensity d y := by
          rw [stdGaussDensity_eq_exp, stdGaussDensity_eq_exp, Q.norm_map]
        have hu' : inner ℝ (Q y) u = y.ofLp i0 := by
          have : u = Q (EuclideanSpace.single i0 1) := by
            simp [Q, hB0, e₁, OrthonormalBasis.repr_symm_single]
          rw [this, Q.inner_map_map, EuclideanSpace.inner_single_right]
          simp
        have hv' : inner ℝ (Q y) v = y.ofLp i0 * Real.cos φ + y.ofLp i1 * Real.sin φ := by
          have : v = Q (Real.cos φ • EuclideanSpace.single i0 1 +
              Real.sin φ • EuclideanSpace.single i1 1) := by
            rw [hv_eq, map_add, map_smul, map_smul]
            simp [Q, hB0, hB1, OrthonormalBasis.repr_symm_single]
          rw [this, Q.inner_map_map, inner_add_right, inner_smul_right, inner_smul_right,
            EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
          simp [mul_comm]
        rw [hdens, hu', hv']
      simp_rw [hsimp]
      -- Switch from `EuclideanSpace ℝ (Fin d)` to `Fin d → ℝ`
      have hmp_lp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
      have hcomp_lp := hmp_lp.integral_comp'
        (g := fun y : Fin d → ℝ =>
          (∏ i : Fin d, gaussianPDFReal 0 1 (y i)) *
            (sgn (y i0) * sgn (y i0 * Real.cos φ + y i1 * Real.sin φ)))
      change ∫ y : EuclideanSpace ℝ (Fin d),
          stdGaussDensity d y *
            (sgn (y.ofLp i0) * sgn (y.ofLp i0 * Real.cos φ + y.ofLp i1 * Real.sin φ)) =
        ∫ y : Fin d → ℝ,
          (∏ i : Fin d, gaussianPDFReal 0 1 (y i)) *
            (sgn (y i0) * sgn (y i0 * Real.cos φ + y i1 * Real.sin φ)) at hcomp_lp
      rw [hcomp_lp]
      -- Factor `(Fin d → ℝ)` into `(ℝ × ℝ) × ({i // ¬(i = i0 ∨ i = i1)} → ℝ)` without `prodAssoc`
      let p01 : Fin d → Prop := fun i => i = i0 ∨ i = i1
      let e1 : (Fin d → ℝ) ≃ᵐ ({i // p01 i} → ℝ) × ({i // ¬p01 i} → ℝ) :=
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) p01
      let e2 : ({i // p01 i} → ℝ) ≃ᵐ
          ({j : {i // p01 i} // j.1 = i0} → ℝ) × ({j : {i // p01 i} // j.1 ≠ i0} → ℝ) :=
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {i // p01 i} => ℝ) (fun j => j.1 = i0)
      let _ : Unique {j : {i // p01 i} // j.1 = i0} :=
        { default := ⟨⟨i0, Or.inl rfl⟩, rfl⟩
          uniq := fun ⟨⟨j, _⟩, hj⟩ => Subtype.ext (Subtype.ext hj) }
      let _ : Unique {j : {i // p01 i} // j.1 ≠ i0} :=
        { default := ⟨⟨i1, Or.inr rfl⟩, hi01.symm⟩
          uniq := fun ⟨⟨j, hj⟩, hne⟩ => by
            rcases hj with rfl | rfl
            · exact absurd rfl hne
            · rfl }
      let eA : ({j : {i // p01 i} // j.1 = i0} → ℝ) ≃ᵐ ℝ :=
        MeasurableEquiv.funUnique {j : {i // p01 i} // j.1 = i0} ℝ
      let eB : ({j : {i // p01 i} // j.1 ≠ i0} → ℝ) ≃ᵐ ℝ :=
        MeasurableEquiv.funUnique {j : {i // p01 i} // j.1 ≠ i0} ℝ
      let eLeft : ({i // p01 i} → ℝ) ≃ᵐ ℝ × ℝ := e2.trans (eA.prodCongr eB)
      let splitEquiv : (Fin d → ℝ) ≃ᵐ (ℝ × ℝ) × ({i // ¬p01 i} → ℝ) :=
        e1.trans (eLeft.prodCongr (MeasurableEquiv.refl _))
      have hm1 : MeasurePreserving e1 volume volume :=
        MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d => ℝ) p01
      have hm2 : MeasurePreserving e2 volume volume :=
        MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : {i // p01 i} => ℝ)
          (fun j => j.1 = i0)
      have hmA : MeasurePreserving eA volume volume := by
        convert MeasureTheory.volume_preserving_funUnique {j : {i // p01 i} // j.1 = i0} ℝ
      have hmB : MeasurePreserving eB volume volume := by
        convert MeasureTheory.volume_preserving_funUnique {j : {i // p01 i} // j.1 ≠ i0} ℝ
      have hmLeft : MeasurePreserving eLeft volume volume :=
        (hmA.prod hmB).comp hm2
      have hmp : MeasurePreserving splitEquiv volume volume :=
        (hmLeft.prod (MeasurePreserving.id volume)).comp hm1
      rw [← hmp.symm.integral_comp']
      have hsymm_eq : ∀ (a b : ℝ) (r : {i // ¬p01 i} → ℝ),
          splitEquiv.symm ((a, b), r) =
            fun i => if h0 : i = i0 then a else if h1 : i = i1 then b
              else r ⟨i, fun h => h.elim h0 h1⟩ := by
        intro a b r
        rw [MeasurableEquiv.symm_apply_eq]
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · symm
          change (if h0 : i0 = i0 then a else if h1 : i0 = i1 then b
            else r ⟨i0, fun h => h.elim h0 h1⟩) = a
          simp
        · symm
          change (if h0 : i1 = i0 then a else if h1 : i1 = i1 then b
            else r ⟨i1, fun h => h.elim h0 h1⟩) = b
          simp [hi01.symm]
        · funext ⟨j, hj⟩
          symm
          change (if h0 : j = i0 then a else if h1 : j = i1 then b
            else r ⟨j, fun h => h.elim h0 h1⟩) = r ⟨j, hj⟩
          have hj0 : j ≠ i0 := fun h => hj (Or.inl h)
          have hj1 : j ≠ i1 := fun h => hj (Or.inr h)
          simp [hj0, hj1]
      have hsymm_i0 : ∀ (a b : ℝ) (r : {i // ¬p01 i} → ℝ), splitEquiv.symm ((a, b), r) i0 = a := by
        intro a b r; rw [hsymm_eq]; simp
      have hsymm_i1 : ∀ (a b : ℝ) (r : {i // ¬p01 i} → ℝ), splitEquiv.symm ((a, b), r) i1 = b := by
        intro a b r; rw [hsymm_eq]; simp [hi01.symm]
      have hsymm_rest : ∀ (a b : ℝ) (r : {i // ¬p01 i} → ℝ) (j : {i // ¬p01 i}),
          splitEquiv.symm ((a, b), r) j.1 = r j := by
        intro a b r ⟨j, hj⟩
        rw [hsymm_eq]
        have hj0 : j ≠ i0 := fun h => hj (Or.inl h)
        have hj1 : j ≠ i1 := fun h => hj (Or.inr h)
        simp [hj0, hj1]
      have hfactor : ∀ q : (ℝ × ℝ) × ({i // ¬p01 i} → ℝ),
          (∏ i : Fin d, gaussianPDFReal 0 1 (splitEquiv.symm q i)) *
            (sgn (splitEquiv.symm q i0) *
              sgn (splitEquiv.symm q i0 * Real.cos φ + splitEquiv.symm q i1 * Real.sin φ)) =
          (gaussianPDFReal 0 1 q.1.1 * gaussianPDFReal 0 1 q.1.2 *
            (sgn q.1.1 * sgn (q.1.1 * Real.cos φ + q.1.2 * Real.sin φ))) *
          (∏ j : {i // ¬p01 i}, gaussianPDFReal 0 1 (q.2 j)) := by
        rintro ⟨⟨a, b⟩, r⟩
        have hprod : ∏ i : Fin d, gaussianPDFReal 0 1 (splitEquiv.symm ((a, b), r) i) =
            gaussianPDFReal 0 1 a * gaussianPDFReal 0 1 b *
              ∏ j : {i // ¬p01 i}, gaussianPDFReal 0 1 (r j) := by
          rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i0),
            ← Finset.mul_prod_erase (univ.erase i0) _
              (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
          rw [hsymm_i0, hsymm_i1, ← mul_assoc]
          congr 1
          symm
          refine Finset.prod_bij (fun j _ => j.1)
            (fun j _ => Finset.mem_erase.mpr ⟨fun h => j.2 (Or.inr h),
              Finset.mem_erase.mpr ⟨fun h => j.2 (Or.inl h), Finset.mem_univ _⟩⟩)
            (fun j₁ _ j₂ _ h => Subtype.ext h)
            (fun i hi => by
              have h1' := Finset.mem_erase.mp hi
              have h0' := Finset.mem_erase.mp h1'.2
              exact ⟨⟨i, fun h => h.elim h0'.1 h1'.1⟩, Finset.mem_univ _, rfl⟩)
            (fun j _ => by rw [hsymm_rest])
        rw [hprod, hsymm_i0, hsymm_i1]; ring
      simp_rw [hfactor]
      rw [MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.integral_prod_mul
          (f := fun p : ℝ × ℝ => gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2 *
            (sgn p.1 * sgn (p.1 * Real.cos φ + p.2 * Real.sin φ)))
          (g := fun r : {i // ¬p01 i} → ℝ => ∏ j : {i // ¬p01 i}, gaussianPDFReal 0 1 (r j)),
        gaussian_sign_2d hφ0 hφπ, MeasureTheory.volume_pi,
        MeasureTheory.integral_fintype_prod_eq_prod
          (f := fun (_ : {i // ¬p01 i}) (x : ℝ) => gaussianPDFReal 0 1 x)]
      have hgauss1 : ∫ x : ℝ, gaussianPDFReal 0 1 x = 1 :=
        ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (one_ne_zero : (1 : NNReal) ≠ 0)
      simp only [hgauss1, Finset.prod_const_one, mul_one]
      rw [Real.arcsin_eq_pi_div_two_sub_arccos]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      change 1 - 2 * φ / Real.pi = (2 / Real.pi) * (Real.pi / 2 - φ)
      field_simp

/-! ### 3. Krivine's Proof of Grothendieck's Inequality -/

private theorem tendsto_finset_sum_nat {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Grothendieck's inequality** with Krivine's constant `π / (2 ln(1 + √2))`:
for any finite real matrix `A` whose `{±1}` bilinear forms are bounded by `C`, every Hilbert-space
unit-ball bilinear form `∑ x, ∑ y, A x y * ⟨u x, v y⟩` has magnitude at most `krivineConst * C`. -/
theorem grothendieck_inequality {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι]
    (A : Matrix X Y ℝ) (C : ℝ)
    (hcut : ∀ (a : X → Bool) (b : Y → Bool),
      |∑ x, ∑ y, A x y * signVal (a x) * signVal (b y)| ≤ C)
    (u : X → EuclideanSpace ℝ ι) (v : Y → EuclideanSpace ℝ ι)
    (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    |∑ x, ∑ y, A x y * inner ℝ (u x) (v y)| ≤ krivineConst * C := by
  classical
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hcut (fun _ => false) (fun _ => false))
  -- Step 1: Pad `u x, v y` to unit vectors on `ι ⊕ X ⊕ Y` preserving all inner products
  let d := Fintype.card (ι ⊕ X ⊕ Y)
  let eqv : (ι ⊕ X ⊕ Y) ≃ Fin d := Fintype.equivFin _
  let u1 : X → EuclideanSpace ℝ (Fin d) := fun x =>
    WithLp.toLp 2 fun k => match eqv.symm k with
      | .inl i => (u x).ofLp i
      | .inr (.inl x') => if x' = x then Real.sqrt (1 - ‖u x‖ ^ 2) else 0
      | .inr (.inr _) => 0
  let v1 : Y → EuclideanSpace ℝ (Fin d) := fun y =>
    WithLp.toLp 2 fun k => match eqv.symm k with
      | .inl i => (v y).ofLp i
      | .inr (.inl _) => 0
      | .inr (.inr y') => if y' = y then Real.sqrt (1 - ‖v y‖ ^ 2) else 0
  have hu1_norm (x : X) : ‖u1 x‖ = 1 := by
    have hsq : ‖u1 x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp eqv]
      simp only [u1, Equiv.symm_apply_apply, Fintype.sum_sum_type,
        zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
      have hpad : ∑ x' : X, (if x' = x then Real.sqrt (1 - ‖u x‖ ^ 2) else 0) ^ 2 =
          1 - ‖u x‖ ^ 2 := by
        rw [Finset.sum_eq_single x]
        · simp [Real.sq_sqrt (by nlinarith [hu x, norm_nonneg (u x)] : 0 ≤ 1 - ‖u x‖ ^ 2)]
        · intro x' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [hpad, ← EuclideanSpace.real_norm_sq_eq]; ring
    nlinarith [norm_nonneg (u1 x)]
  have hv1_norm (y : Y) : ‖v1 y‖ = 1 := by
    have hsq : ‖v1 y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp eqv]
      simp only [v1, Equiv.symm_apply_apply, Fintype.sum_sum_type,
        zero_pow two_ne_zero, Finset.sum_const_zero, zero_add]
      have hpad : ∑ y' : Y, (if y' = y then Real.sqrt (1 - ‖v y‖ ^ 2) else 0) ^ 2 =
          1 - ‖v y‖ ^ 2 := by
        rw [Finset.sum_eq_single y]
        · simp [Real.sq_sqrt (by nlinarith [hv y, norm_nonneg (v y)] : 0 ≤ 1 - ‖v y‖ ^ 2)]
        · intro y' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ y) h
      rw [hpad, ← EuclideanSpace.real_norm_sq_eq]; ring
    nlinarith [norm_nonneg (v1 y)]
  have hinner_eq (x : X) (y : Y) : inner ℝ (u1 x) (v1 y) = inner ℝ (u x) (v y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, ← Equiv.sum_comp eqv]
    simp [u1, v1, Fintype.sum_sum_type]
  -- Step 2: Krivine's tensor-power construction for each truncation `K : ℕ`
  set c := Real.log (1 + Real.sqrt 2)
  have hc_pos : 0 < c := log_one_add_sqrt_two_pos
  have hsinh_c : Real.sinh c = 1 := sinh_log_one_add_sqrt_two
  have hc_lt : c < Real.pi / 2 := log_one_add_sqrt_two_lt_pi_div_two
  have happrox (K : ℕ) :
      |∑ x, ∑ y, A x y * ((2 / Real.pi) * Real.arcsin
        (∑ k ∈ Finset.range (K + 1),
          (-1 : ℝ) ^ k * (c * inner ℝ (u x) (v y)) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)))|
        ≤ C := by
    let J := (k : Fin (K + 1)) × (Fin (2 * k.1 + 1) → Fin d)
    let U : X → EuclideanSpace ℝ J := fun x =>
      WithLp.toLp 2 fun ⟨k, f⟩ =>
        Real.sqrt (c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ)) *
          ∏ i : Fin (2 * k.1 + 1), (u1 x).ofLp (f i)
    let V : Y → EuclideanSpace ℝ J := fun y =>
      WithLp.toLp 2 fun ⟨k, f⟩ =>
        (-1 : ℝ) ^ k.1 * Real.sqrt (c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ)) *
          ∏ i : Fin (2 * k.1 + 1), (v1 y).ofLp (f i)
    have hU_norm (x : X) : ‖U x‖ ≤ 1 := by
      have hsq : ‖U x‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]
        have hterm (k : Fin (K + 1)) :
            ∑ f : Fin (2 * k.1 + 1) → Fin d,
              ((U x).ofLp ⟨k, f⟩) ^ 2 = c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ) := by
          have h1 : ∀ f : Fin (2 * k.1 + 1) → Fin d,
              ((U x).ofLp ⟨k, f⟩) ^ 2 =
                (c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ)) *
                  ∏ i : Fin (2 * k.1 + 1), ((u1 x).ofLp (f i)) ^ 2 := by
            intro f
            simp only [U, mul_pow,
              Real.sq_sqrt (by positivity : 0 ≤ c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ)),
              Finset.prod_pow]
          simp_rw [h1, ← Finset.mul_sum]
          rw [← Fintype.prod_sum fun (_ : Fin (2 * k.1 + 1)) (i : Fin d) => ((u1 x).ofLp i) ^ 2]
          have hu1_sq : ∑ i : Fin d, ((u1 x).ofLp i) ^ 2 = 1 := by
            rw [← EuclideanSpace.real_norm_sq_eq, hu1_norm x, one_pow]
          simp [hu1_sq]
        simp_rw [hterm,
          Fin.sum_univ_eq_sum_range (fun k => c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))]
        have hsum := Real.hasSum_sinh c
        calc ∑ k ∈ Finset.range (K + 1), c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
            ≤ ∑' k, c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) :=
              hsum.summable.sum_le_tsum (Finset.range (K + 1)) (fun _ _ => by positivity)
          _ = Real.sinh c := hsum.tsum_eq
          _ = 1 := hsinh_c
      nlinarith [norm_nonneg (U x)]
    have hV_norm (y : Y) : ‖V y‖ ≤ 1 := by
      have hsq : ‖V y‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]
        have hterm (k : Fin (K + 1)) :
            ∑ f : Fin (2 * k.1 + 1) → Fin d,
              ((V y).ofLp ⟨k, f⟩) ^ 2 = c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ) := by
          have h1 : ∀ f : Fin (2 * k.1 + 1) → Fin d,
              ((V y).ofLp ⟨k, f⟩) ^ 2 =
                (c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ)) *
                  ∏ i : Fin (2 * k.1 + 1), ((v1 y).ofLp (f i)) ^ 2 := by
            intro f
            have hneg1 : ((-1 : ℝ) ^ k.1) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            simp only [V, mul_pow, hneg1, one_mul,
              Real.sq_sqrt (by positivity : 0 ≤ c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ)),
              Finset.prod_pow]
          simp_rw [h1, ← Finset.mul_sum]
          rw [← Fintype.prod_sum fun (_ : Fin (2 * k.1 + 1)) (i : Fin d) => ((v1 y).ofLp i) ^ 2]
          have hv1_sq : ∑ i : Fin d, ((v1 y).ofLp i) ^ 2 = 1 := by
            rw [← EuclideanSpace.real_norm_sq_eq, hv1_norm y, one_pow]
          simp [hv1_sq]
        simp_rw [hterm,
          Fin.sum_univ_eq_sum_range (fun k => c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))]
        have hsum := Real.hasSum_sinh c
        calc ∑ k ∈ Finset.range (K + 1), c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
            ≤ ∑' k, c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) :=
              hsum.summable.sum_le_tsum (Finset.range (K + 1)) (fun _ _ => by positivity)
          _ = Real.sinh c := hsum.tsum_eq
          _ = 1 := hsinh_c
      nlinarith [norm_nonneg (V y)]
    have hUV_inner (x : X) (y : Y) :
        inner ℝ (U x) (V y) =
          ∑ k ∈ Finset.range (K + 1),
            (-1 : ℝ) ^ k * (c * inner ℝ (u x) (v y)) ^ (2 * k + 1) /
              ((2 * k + 1).factorial : ℝ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial]
      rw [show (∑ j : J, (V y).ofLp j * (U x).ofLp j) =
          ∑ k : Fin (K + 1), ∑ f : Fin (2 * k.1 + 1) → Fin d,
            ((-1 : ℝ) ^ k.1 * Real.sqrt (c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ)) *
              ∏ i : Fin (2 * k.1 + 1), (v1 y).ofLp (f i)) *
            (Real.sqrt (c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ)) *
              ∏ i : Fin (2 * k.1 + 1), (u1 x).ofLp (f i)) from
        Fintype.sum_sigma _]
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        ∑ f : Fin (2 * k + 1) → Fin d,
          ((-1 : ℝ) ^ k * Real.sqrt (c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
            ∏ i : Fin (2 * k + 1), (v1 y).ofLp (f i)) *
          (Real.sqrt (c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
            ∏ i : Fin (2 * k + 1), (u1 x).ofLp (f i)))]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfactor : ∀ f : Fin (2 * k + 1) → Fin d,
          ((-1 : ℝ) ^ k * Real.sqrt (c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
            ∏ i : Fin (2 * k + 1), (v1 y).ofLp (f i)) *
          (Real.sqrt (c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
            ∏ i : Fin (2 * k + 1), (u1 x).ofLp (f i)) =
          ((-1 : ℝ) ^ k * (c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) *
            ∏ i : Fin (2 * k + 1), ((v1 y).ofLp (f i) * (u1 x).ofLp (f i)) := by
        intro f
        have hsq : Real.sqrt (c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
            Real.sqrt (c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) =
            c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        calc ((-1 : ℝ) ^ k * Real.sqrt (c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
                ∏ i : Fin (2 * k + 1), (v1 y).ofLp (f i)) *
              (Real.sqrt (c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
                ∏ i : Fin (2 * k + 1), (u1 x).ofLp (f i))
            = (-1 : ℝ) ^ k * (Real.sqrt (c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
                Real.sqrt (c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) *
                ((∏ i : Fin (2 * k + 1), (v1 y).ofLp (f i)) *
                  ∏ i : Fin (2 * k + 1), (u1 x).ofLp (f i)) := by ring
          _ = ((-1 : ℝ) ^ k * (c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) *
                ∏ i : Fin (2 * k + 1), ((v1 y).ofLp (f i) * (u1 x).ofLp (f i)) := by
              rw [hsq, ← Finset.prod_mul_distrib]
      simp_rw [hfactor, ← Finset.mul_sum]
      rw [← Fintype.prod_sum fun (_ : Fin (2 * k + 1)) (i : Fin d) =>
        (v1 y).ofLp i * (u1 x).ofLp i]
      have hin : ∑ i : Fin d, (v1 y).ofLp i * (u1 x).ofLp i = inner ℝ (u x) (v y) := by
        rw [← hinner_eq x y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp [star_trivial]
      simp only [hin, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
      ring
    -- Pad `U, V` to unit vectors `U', V'` on `Fin m` (`m = |J ⊕ X ⊕ Y|`)
    let m := Fintype.card (J ⊕ X ⊕ Y)
    let eqv2 : (J ⊕ X ⊕ Y) ≃ Fin m := Fintype.equivFin _
    let U' : X → EuclideanSpace ℝ (Fin m) := fun x =>
      WithLp.toLp 2 fun k => match eqv2.symm k with
        | .inl j => (U x).ofLp j
        | .inr (.inl x') => if x' = x then Real.sqrt (1 - ‖U x‖ ^ 2) else 0
        | .inr (.inr _) => 0
    let V' : Y → EuclideanSpace ℝ (Fin m) := fun y =>
      WithLp.toLp 2 fun k => match eqv2.symm k with
        | .inl j => (V y).ofLp j
        | .inr (.inl _) => 0
        | .inr (.inr y') => if y' = y then Real.sqrt (1 - ‖V y‖ ^ 2) else 0
    have hU'_norm (x : X) : ‖U' x‖ = 1 := by
      have hsq : ‖U' x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp eqv2]
        simp only [U', Equiv.symm_apply_apply, Fintype.sum_sum_type,
          zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
        have hpad : ∑ x' : X, (if x' = x then Real.sqrt (1 - ‖U x‖ ^ 2) else 0) ^ 2 =
            1 - ‖U x‖ ^ 2 := by
          rw [Finset.sum_eq_single x]
          · simp [Real.sq_sqrt (by nlinarith [hU_norm x, norm_nonneg (U x)] : 0 ≤ 1 - ‖U x‖ ^ 2)]
          · intro x' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ x) h
        rw [hpad, ← EuclideanSpace.real_norm_sq_eq]; ring
      nlinarith [norm_nonneg (U' x)]
    have hV'_norm (y : Y) : ‖V' y‖ = 1 := by
      have hsq : ‖V' y‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp eqv2]
        simp only [V', Equiv.symm_apply_apply, Fintype.sum_sum_type,
          zero_pow two_ne_zero, Finset.sum_const_zero, zero_add]
        have hpad : ∑ y' : Y, (if y' = y then Real.sqrt (1 - ‖V y‖ ^ 2) else 0) ^ 2 =
            1 - ‖V y‖ ^ 2 := by
          rw [Finset.sum_eq_single y]
          · simp [Real.sq_sqrt (by nlinarith [hV_norm y, norm_nonneg (V y)] : 0 ≤ 1 - ‖V y‖ ^ 2)]
          · intro y' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ y) h
        rw [hpad, ← EuclideanSpace.real_norm_sq_eq]; ring
      nlinarith [norm_nonneg (V' y)]
    have hU'V' (x : X) (y : Y) : inner ℝ (U' x) (V' y) = inner ℝ (U x) (V y) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, ← Equiv.sum_comp eqv2]
      simp [U', V', Fintype.sum_sum_type]
    have hrewrite :
        ∑ x, ∑ y, A x y * ((2 / Real.pi) * Real.arcsin
          (∑ k ∈ Finset.range (K + 1),
            (-1 : ℝ) ^ k * (c * inner ℝ (u x) (v y)) ^ (2 * k + 1) /
              ((2 * k + 1).factorial : ℝ))) =
        ∫ g : EuclideanSpace ℝ (Fin m), stdGaussDensity m g *
          (∑ x, ∑ y, A x y * sgn (inner ℝ g (U' x)) * sgn (inner ℝ g (V' y))) := by
      have hterm (x : X) (y : Y) :
          A x y * ((2 / Real.pi) * Real.arcsin
            (∑ k ∈ Finset.range (K + 1),
              (-1 : ℝ) ^ k * (c * inner ℝ (u x) (v y)) ^ (2 * k + 1) /
                ((2 * k + 1).factorial : ℝ))) =
          ∫ g : EuclideanSpace ℝ (Fin m), stdGaussDensity m g *
            (A x y * sgn (inner ℝ g (U' x)) * sgn (inner ℝ g (V' y))) := by
        rw [← hUV_inner x y, ← hU'V' x y, ← gaussian_sign_inner (hU'_norm x) (hV'_norm y),
          ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        dsimp only
        ring
      simp_rw [hterm]
      have hint (x : X) (y : Y) :
          Integrable (fun g : EuclideanSpace ℝ (Fin m) =>
            stdGaussDensity m g * (A x y * sgn (inner ℝ g (U' x)) * sgn (inner ℝ g (V' y)))) :=
        integrable_stdGaussDensity_mul_bounded
          ((measurable_const.mul (measurable_sgn.comp (continuous_inner.comp
            (continuous_id.prodMk continuous_const)).measurable)).mul
            (measurable_sgn.comp (continuous_inner.comp
              (continuous_id.prodMk continuous_const)).measurable))
          |A x y| (fun g => by simp [abs_mul, abs_sgn])
      have hint_x (x : X) :
          Integrable (fun g : EuclideanSpace ℝ (Fin m) =>
            ∑ y, stdGaussDensity m g * (A x y * sgn (inner ℝ g (U' x)) * sgn (inner ℝ g (V' y)))) :=
        integrable_finsetSum _ fun y _ => hint x y
      simp_rw [← MeasureTheory.integral_finsetSum _ fun y _ => hint _ y]
      rw [← MeasureTheory.integral_finsetSum _ fun x _ => hint_x x]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
    rw [hrewrite]
    have hpt (g : EuclideanSpace ℝ (Fin m)) :
        |∑ x, ∑ y, A x y * sgn (inner ℝ g (U' x)) * sgn (inner ℝ g (V' y))| ≤ C := by
      let a : X → Bool := fun x => decide (inner ℝ g (U' x) < 0)
      let b : Y → Bool := fun y => decide (inner ℝ g (V' y) < 0)
      have ha (x : X) : signVal (a x) = sgn (inner ℝ g (U' x)) := by
        simp only [a, sgn]
        by_cases h : 0 ≤ inner ℝ g (U' x)
        · simp [h, not_lt.mpr h, signVal_false]
        · simp [h, not_le.mp h, signVal_true]
      have hb (y : Y) : signVal (b y) = sgn (inner ℝ g (V' y)) := by
        simp only [b, sgn]
        by_cases h : 0 ≤ inner ℝ g (V' y)
        · simp [h, not_lt.mpr h, signVal_false]
        · simp [h, not_le.mp h, signVal_true]
      simpa only [ha, hb] using hcut a b
    calc |∫ g : EuclideanSpace ℝ (Fin m), stdGaussDensity m g *
            (∑ x, ∑ y, A x y * sgn (inner ℝ g (U' x)) * sgn (inner ℝ g (V' y)))|
        = ‖∫ g : EuclideanSpace ℝ (Fin m), stdGaussDensity m g *
            (∑ x, ∑ y, A x y * sgn (inner ℝ g (U' x)) * sgn (inner ℝ g (V' y)))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ g : EuclideanSpace ℝ (Fin m),
            ‖stdGaussDensity m g *
              (∑ x, ∑ y, A x y * sgn (inner ℝ g (U' x)) * sgn (inner ℝ g (V' y)))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ g : EuclideanSpace ℝ (Fin m), stdGaussDensity m g * C := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            ((integrable_stdGaussDensity m).mul_const C)
            (Filter.Eventually.of_forall fun g => ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussDensity_nonneg m g)]
          exact mul_le_mul_of_nonneg_left (hpt g) (stdGaussDensity_nonneg m g)
      _ = C := by rw [MeasureTheory.integral_mul_const, integral_stdGaussDensity, one_mul]
  -- Step 3: Let `K → ∞`
  have htend : Filter.Tendsto (fun K : ℕ =>
      |∑ x, ∑ y, A x y * ((2 / Real.pi) * Real.arcsin
        (∑ k ∈ Finset.range (K + 1),
          (-1 : ℝ) ^ k * (c * inner ℝ (u x) (v y)) ^ (2 * k + 1) /
            ((2 * k + 1).factorial : ℝ)))|)
      Filter.atTop
      (nhds |(2 * c / Real.pi) * ∑ x, ∑ y, A x y * inner ℝ (u x) (v y)|) := by
    have hlim : Filter.Tendsto (fun K : ℕ =>
        ∑ x, ∑ y, A x y * ((2 / Real.pi) * Real.arcsin
          (∑ k ∈ Finset.range (K + 1),
            (-1 : ℝ) ^ k * (c * inner ℝ (u x) (v y)) ^ (2 * k + 1) /
              ((2 * k + 1).factorial : ℝ))))
        Filter.atTop
        (nhds (∑ x, ∑ y, A x y * ((2 / Real.pi) * (c * inner ℝ (u x) (v y))))) := by
      refine tendsto_finset_sum_nat _ fun x _ => tendsto_finset_sum_nat _ fun y _ => ?_
      refine Filter.Tendsto.const_mul (A x y) (Filter.Tendsto.const_mul (2 / Real.pi) ?_)
      have hsin : Filter.Tendsto (fun K : ℕ =>
          ∑ k ∈ Finset.range (K + 1),
            (-1 : ℝ) ^ k * (c * inner ℝ (u x) (v y)) ^ (2 * k + 1) /
              ((2 * k + 1).factorial : ℝ))
          Filter.atTop (nhds (Real.sin (c * inner ℝ (u x) (v y)))) :=
        ((Real.hasSum_sin (c * inner ℝ (u x) (v y))).tendsto_sum_nat).comp
          (Filter.tendsto_add_atTop_nat 1)
      have harcsin := (Real.continuous_arcsin.tendsto _).comp hsin
      have hbd : |inner ℝ (u x) (v y)| ≤ 1 := by
        have := abs_real_inner_le_norm (u x) (v y)
        exact this.trans (by nlinarith [hu x, hv y, norm_nonneg (u x), norm_nonneg (v y)])
      have hmem1 : -(Real.pi / 2) ≤ c * inner ℝ (u x) (v y) := by
        have := (abs_le.mp hbd).1; nlinarith
      have hmem2 : c * inner ℝ (u x) (v y) ≤ Real.pi / 2 := by
        have := (abs_le.mp hbd).2; nlinarith
      rwa [Real.arcsin_sin hmem1 hmem2] at harcsin
    have hfactor : ∑ x, ∑ y, A x y * ((2 / Real.pi) * (c * inner ℝ (u x) (v y))) =
        (2 * c / Real.pi) * ∑ x, ∑ y, A x y * inner ℝ (u x) (v y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hfactor] at hlim
    exact (continuous_abs.tendsto _).comp hlim
  have hbound : |(2 * c / Real.pi) * ∑ x, ∑ y, A x y * inner ℝ (u x) (v y)| ≤ C :=
    le_of_tendsto htend (Filter.Eventually.of_forall happrox)
  have hpos : 0 < 2 * c / Real.pi := by positivity
  rw [abs_mul, abs_of_pos hpos] at hbound
  calc |∑ x, ∑ y, A x y * inner ℝ (u x) (v y)|
      = krivineConst * ((2 * c / Real.pi) * |∑ x, ∑ y, A x y * inner ℝ (u x) (v y)|) := by
          simp only [krivineConst, c]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hlog : Real.log (1 + Real.sqrt 2) ≠ 0 := hc_pos.ne'
          field_simp [hpi, hlog]
    _ ≤ krivineConst * C := mul_le_mul_of_nonneg_left hbound (by rw [krivineConst]; positivity)

end CslibFrontier.Foundations.Analysis

end
