module

public import CslibFrontier.Foundations.BooleanAnalysis.BiasedBoolean
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.MeasureTheory.MeasurableSpace.Embedding
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.NoiseOperator
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# "Thresholds are Stablest" on the `q`-Biased Hypercube

This module constructs an explicit `C³` smooth distance-to-`[0, 1]` test function, couples
`q`-biased Boolean functions to product measures and Gaussian noise stability, and proves the
Mossel–O'Donnell–Oleszkiewicz "Thresholds are Stablest" theorem (`thresholds_are_stablest`) on the
`q`-biased hypercube `{0, 1}^ι_{(q)}` for negative correlation `ρ ∈ [-q / (1 - q), 0)`.

## Main results

* `Cslib.BitString.thresholds_are_stablest`: every low-influence `[0, 1]`-valued function on the
  `q`-biased hypercube has noise stability at least `Γ_ρ(E_q[f]) - ε`.
-/

public section

open MeasureTheory ProbabilityTheory Cslib.BitString Finset Real Filter
open scoped BigOperators ENNReal NNReal

namespace Cslib.BitString

/-! ### Explicit `C³` smooth distance-to-`[0, 1]` test function -/

private noncomputable def smoothSqCore (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 10 * u ^ 4 - 20 * u ^ 5 + 15 * u ^ 6 - 4 * u ^ 7 else u ^ 2

private noncomputable def smoothSqCoreD1 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 40 * u ^ 3 - 100 * u ^ 4 + 90 * u ^ 5 - 28 * u ^ 6 else 2 * u

private noncomputable def smoothSqCoreD2 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 120 * u ^ 2 - 400 * u ^ 3 + 450 * u ^ 4 - 168 * u ^ 5 else 2

private noncomputable def smoothSqCoreD3 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 240 * u - 1200 * u ^ 2 + 1800 * u ^ 3 - 840 * u ^ 4 else 0

private theorem hasDerivAt_piecewise_three {f g h f' g' h' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hh : ∀ x, HasDerivAt h (h' x) x)
    (hfg0 : f 0 = g 0) (hfg'0 : f' 0 = g' 0) (hgh1 : g 1 = h 1) (hgh'1 : g' 1 = h' 1) (x : ℝ) :
    HasDerivAt (fun u => if u ≤ 0 then f u else if u ≤ 1 then g u else h u)
      (if x ≤ 0 then f' x else if x ≤ 1 then g' x else h' x) x := by
  by_cases hx0 : x < 0
  · refine ((hf x).congr_of_eventuallyEq ?_).congr_deriv (by simp only [hx0.le, ite_true])
    filter_upwards [Iio_mem_nhds hx0] with u hu
    simp only [le_of_lt hu, ite_true]
  · push Not at hx0
    rcases hx0.eq_or_lt with rfl | hx0'
    · simp only [le_rfl, ite_true]
      rw [hasDerivAt_iff_tendsto_slope]
      have hL := (hasDerivAt_iff_tendsto_slope.1 (hf 0)).mono_left
        (nhdsWithin_mono 0 (show Set.Iio (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun _ h => ne_of_lt h))
      have hR := (hasDerivAt_iff_tendsto_slope.1 (hg 0)).mono_left
        (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun _ h => ne_of_gt h))
      rw [← hfg'0] at hR
      rw [← Set.Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
      refine ⟨hL.congr' ?_, hR.congr' ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with u hu
        simp only [slope_def_field, le_of_lt hu, le_rfl, ite_true]
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
        simp only [slope_def_field, not_le.2 hu.1, hu.2.le, le_rfl, ite_false, ite_true, hfg0]
    · by_cases hx1 : x < 1
      · refine ((hg x).congr_of_eventuallyEq ?_).congr_deriv
          (by simp only [not_le.2 hx0', hx1.le, ite_false, ite_true])
        filter_upwards [Ioo_mem_nhds hx0' hx1] with u hu
        simp only [not_le.2 hu.1, hu.2.le, ite_false, ite_true]
      · push Not at hx1
        rcases hx1.eq_or_lt with rfl | hx1'
        · have h10 : ¬ (1 : ℝ) ≤ 0 := by norm_num
          simp only [h10, le_rfl, ite_false, ite_true]
          rw [hasDerivAt_iff_tendsto_slope]
          have hL := (hasDerivAt_iff_tendsto_slope.1 (hg 1)).mono_left
            (nhdsWithin_mono 1 (show Set.Iio (1 : ℝ) ⊆ {(1 : ℝ)}ᶜ from fun _ h => ne_of_lt h))
          have hR := (hasDerivAt_iff_tendsto_slope.1 (hh 1)).mono_left
            (nhdsWithin_mono 1 (show Set.Ioi (1 : ℝ) ⊆ {(1 : ℝ)}ᶜ from fun _ h => ne_of_gt h))
          rw [← hgh'1] at hR
          rw [← Set.Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
          refine ⟨hL.congr' ?_, hR.congr' ?_⟩
          · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
            simp only [slope_def_field, not_le.2 hu.1, hu.2.le, h10, le_rfl, ite_false, ite_true]
          · filter_upwards [self_mem_nhdsWithin] with u hu
            have hu0 : ¬ u ≤ 0 := by linarith [Set.mem_Ioi.1 hu]
            have hu1 : ¬ u ≤ 1 := not_le.2 hu
            simp only [slope_def_field, hu0, hu1, h10, le_rfl, ite_false, ite_true, hgh1]
        · refine ((hh x).congr_of_eventuallyEq ?_).congr_deriv
            (by simp only [not_le.2 hx0', not_le.2 hx1', ite_false])
          filter_upwards [Ioi_mem_nhds hx1'] with u hu
          have hu0 : ¬ u ≤ 0 := by linarith [Set.mem_Ioi.1 hu]
          simp only [hu0, not_le.2 hu, ite_false]

private theorem hasDerivAt_smoothSqCore (u : ℝ) :
    HasDerivAt smoothSqCore (smoothSqCoreD1 u) u := by
  have hg (x : ℝ) :
      HasDerivAt (fun x : ℝ => 10 * x ^ 4 - 20 * x ^ 5 + 15 * x ^ 6 - 4 * x ^ 7)
        (40 * x ^ 3 - 100 * x ^ 4 + 90 * x ^ 5 - 28 * x ^ 6) x := by
    have h4 := (hasDerivAt_pow 4 x).const_mul 10
    have h5 := (hasDerivAt_pow 5 x).const_mul 20
    have h6 := (hasDerivAt_pow 6 x).const_mul 15
    have h7 := (hasDerivAt_pow 7 x).const_mul 4
    convert ((h4.sub h5).add h6).sub h7 using 1
    ring
  have hh (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  exact hasDerivAt_piecewise_three (fun x => hasDerivAt_const x 0) hg hh
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) u

private theorem hasDerivAt_smoothSqCoreD1 (u : ℝ) :
    HasDerivAt smoothSqCoreD1 (smoothSqCoreD2 u) u := by
  have hg (x : ℝ) :
      HasDerivAt (fun x : ℝ => 40 * x ^ 3 - 100 * x ^ 4 + 90 * x ^ 5 - 28 * x ^ 6)
        (120 * x ^ 2 - 400 * x ^ 3 + 450 * x ^ 4 - 168 * x ^ 5) x := by
    have h3 := (hasDerivAt_pow 3 x).const_mul 40
    have h4 := (hasDerivAt_pow 4 x).const_mul 100
    have h5 := (hasDerivAt_pow 5 x).const_mul 90
    have h6 := (hasDerivAt_pow 6 x).const_mul 28
    convert ((h3.sub h4).add h5).sub h6 using 1
    ring
  have hh (x : ℝ) : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  exact hasDerivAt_piecewise_three (fun x => hasDerivAt_const x 0) hg hh
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) u

private theorem hasDerivAt_smoothSqCoreD2 (u : ℝ) :
    HasDerivAt smoothSqCoreD2 (smoothSqCoreD3 u) u := by
  have hg (x : ℝ) :
      HasDerivAt (fun x : ℝ => 120 * x ^ 2 - 400 * x ^ 3 + 450 * x ^ 4 - 168 * x ^ 5)
        (240 * x - 1200 * x ^ 2 + 1800 * x ^ 3 - 840 * x ^ 4) x := by
    have h2 := (hasDerivAt_pow 2 x).const_mul 120
    have h3 := (hasDerivAt_pow 3 x).const_mul 400
    have h4 := (hasDerivAt_pow 4 x).const_mul 450
    have h5 := (hasDerivAt_pow 5 x).const_mul 168
    convert ((h2.sub h3).add h4).sub h5 using 1
    ring
  exact hasDerivAt_piecewise_three (fun x => hasDerivAt_const x 0) hg
    (fun x => hasDerivAt_const x 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) u

private theorem continuous_smoothSqCoreD3 : Continuous smoothSqCoreD3 := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx0 : x < 0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hx0] with u hu
    simp [smoothSqCoreD3, le_of_lt hu]
  · push Not at hx0
    rcases hx0.eq_or_lt with rfl | hx0'
    · rw [continuousAt_iff_continuous_left'_right']
      constructor
      · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
          (by simp [smoothSqCoreD3])
        filter_upwards [self_mem_nhdsWithin] with u hu
        simp [smoothSqCoreD3, le_of_lt hu]
      · have hp : ContinuousAt (fun u : ℝ => 240 * u - 1200 * u ^ 2 + 1800 * u ^ 3 - 840 * u ^ 4)
            0 := by fun_prop
        refine hp.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [smoothSqCoreD3])
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
        simp [smoothSqCoreD3, not_le.2 hu.1, hu.2.le]
    · by_cases hx1 : x < 1
      · have hp : ContinuousAt (fun u : ℝ => 240 * u - 1200 * u ^ 2 + 1800 * u ^ 3 - 840 * u ^ 4)
            x := by fun_prop
        refine hp.congr ?_
        filter_upwards [Ioo_mem_nhds hx0' hx1] with u hu
        simp [smoothSqCoreD3, not_le.2 hu.1, hu.2.le]
      · push Not at hx1
        rcases hx1.eq_or_lt with rfl | hx1'
        · rw [continuousAt_iff_continuous_left'_right']
          constructor
          · have hp : ContinuousAt (fun u : ℝ =>
                240 * u - 1200 * u ^ 2 + 1800 * u ^ 3 - 840 * u ^ 4) 1 := by fun_prop
            refine hp.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [smoothSqCoreD3])
            filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
            simp [smoothSqCoreD3, not_le.2 hu.1, hu.2.le]
          · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
              (by simp [smoothSqCoreD3]; norm_num)
            filter_upwards [self_mem_nhdsWithin] with u hu
            have hu0 : ¬ u ≤ 0 := by linarith [Set.mem_Ioi.1 hu]
            simp [smoothSqCoreD3, hu0, not_le.2 hu]
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [Ioi_mem_nhds hx1'] with u hu
          have hu0 : ¬ u ≤ 0 := by linarith [Set.mem_Ioi.1 hu]
          simp [smoothSqCoreD3, hu0, not_le.2 hu]

private theorem contDiff_smoothSqCore : ContDiff ℝ 3 smoothSqCore := by
  rw [show (3 : WithTop ℕ∞) = ((2 : ℕ) + 1 : WithTop ℕ∞) by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_smoothSqCore x).differentiableAt, by simp, ?_⟩
  have hd1 : deriv smoothSqCore = smoothSqCoreD1 :=
    funext fun x => (hasDerivAt_smoothSqCore x).deriv
  rw [hd1, show ((2 : ℕ) : WithTop ℕ∞) = ((1 : ℕ) + 1 : WithTop ℕ∞) by norm_num,
    contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_smoothSqCoreD1 x).differentiableAt, by simp, ?_⟩
  have hd2 : deriv smoothSqCoreD1 = smoothSqCoreD2 :=
    funext fun x => (hasDerivAt_smoothSqCoreD1 x).deriv
  rw [hd2, show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) + 1 : WithTop ℕ∞) by norm_num,
    contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_smoothSqCoreD2 x).differentiableAt, by simp, ?_⟩
  have hd3 : deriv smoothSqCoreD2 = smoothSqCoreD3 :=
    funext fun x => (hasDerivAt_smoothSqCoreD2 x).deriv
  rw [hd3, Nat.cast_zero, contDiff_zero]
  exact continuous_smoothSqCoreD3

private theorem iteratedDeriv_three_smoothSqCore (u : ℝ) :
    iteratedDeriv 3 smoothSqCore u = smoothSqCoreD3 u := by
  have hd1 : deriv smoothSqCore = smoothSqCoreD1 :=
    funext fun x => (hasDerivAt_smoothSqCore x).deriv
  have hd2 : deriv smoothSqCoreD1 = smoothSqCoreD2 :=
    funext fun x => (hasDerivAt_smoothSqCoreD1 x).deriv
  have hd3 : deriv smoothSqCoreD2 = smoothSqCoreD3 :=
    funext fun x => (hasDerivAt_smoothSqCoreD2 x).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, hd3]

private theorem abs_smoothSqCoreD3_le (u : ℝ) : |smoothSqCoreD3 u| ≤ 4080 := by
  unfold smoothSqCoreD3
  split_ifs with h0 h1
  · norm_num
  · push Not at h0
    have h2 : u ^ 2 ≤ 1 := by nlinarith
    have h3 : u ^ 3 ≤ 1 := by nlinarith
    have h4 : u ^ 4 ≤ 1 := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith [pow_nonneg h0.le 2, pow_nonneg h0.le 3, pow_nonneg h0.le 4]
  · norm_num

private theorem abs_smoothSqCoreD1_le (u : ℝ) : |smoothSqCoreD1 u| ≤ 258 + 2 * |u| := by
  unfold smoothSqCoreD1
  split_ifs with h0 h1
  · rw [abs_zero]; positivity
  · push Not at h0
    have h3 : u ^ 3 ≤ 1 := pow_le_one₀ h0.le h1
    have h4 : u ^ 4 ≤ 1 := pow_le_one₀ h0.le h1
    have h5 : u ^ 5 ≤ 1 := pow_le_one₀ h0.le h1
    have h6 : u ^ 6 ≤ 1 := pow_le_one₀ h0.le h1
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg u, pow_nonneg h0.le 3, pow_nonneg h0.le 4,
      pow_nonneg h0.le 5, pow_nonneg h0.le 6]
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith

private theorem smoothSqCore_nonneg (u : ℝ) : 0 ≤ smoothSqCore u := by
  unfold smoothSqCore
  split_ifs with h0 h1
  · exact le_rfl
  · push Not at h0
    have hfac : 10 * u ^ 4 - 20 * u ^ 5 + 15 * u ^ 6 - 4 * u ^ 7 =
        u ^ 4 * (4 * (1 - u) ^ 3 + 3 * (1 - u) ^ 2 + 2 * (1 - u) + 1) := by ring
    rw [hfac]
    have h1u : 0 ≤ 1 - u := by linarith
    positivity
  · positivity

private theorem sq_le_smoothSqCore_add_one {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 ≤ smoothSqCore u + 1 := by
  unfold smoothSqCore
  split_ifs with h0 h1
  · have : u = 0 := le_antisymm h0 hu
    subst this; norm_num
  · have hfac : u ^ 2 - (10 * u ^ 4 - 20 * u ^ 5 + 15 * u ^ 6 - 4 * u ^ 7) =
        u ^ 2 * (1 - u) ^ 4 * (1 + 4 * u) := by ring
    have hle1 : u ^ 2 * (1 - u) ^ 4 * (1 + 4 * u) ≤ 1 := by
      have h1u : 0 ≤ 1 - u := by linarith
      have hu1u : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
      have hsq : u ^ 2 * (1 - u) ^ 2 ≤ 1 / 16 := by
        have h1' : (u * (1 - u)) ^ 2 ≤ (1 / 4) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hu h1u) hu1u 2
        linarith [show (u * (1 - u)) ^ 2 = u ^ 2 * (1 - u) ^ 2 by ring]
      have h2' : (1 - u) ^ 2 ≤ 1 := by nlinarith
      have h3' : 1 + 4 * u ≤ 5 := by linarith
      have hprod : u ^ 2 * (1 - u) ^ 4 ≤ 1 / 16 := by
        have := mul_le_mul hsq h2' (sq_nonneg (1 - u)) (by norm_num)
        linarith [show u ^ 2 * (1 - u) ^ 4 = u ^ 2 * (1 - u) ^ 2 * (1 - u) ^ 2 by ring]
      nlinarith [mul_nonneg (sq_nonneg u) (pow_nonneg h1u 4)]
    linarith
  · linarith

/-- The `C³` smooth distance-squared-to-`[0, 1]` test function at scale `η > 0`. -/
private noncomputable def smoothDistSq (η x : ℝ) : ℝ :=
  η ^ 2 * smoothSqCore (-x / η) + η ^ 2 * smoothSqCore ((x - 1) / η)

private theorem contDiff_smoothDistSq (η : ℝ) : ContDiff ℝ 3 (smoothDistSq η) := by
  unfold smoothDistSq
  have h1 : ContDiff ℝ 3 (fun x : ℝ => -x / η) := by fun_prop
  have h2 : ContDiff ℝ 3 (fun x : ℝ => (x - 1) / η) := by fun_prop
  exact (contDiff_const.mul (contDiff_smoothSqCore.comp h1)).add
    (contDiff_const.mul (contDiff_smoothSqCore.comp h2))

private theorem smoothDistSq_eq_zero_of_mem_Icc {η x : ℝ} (hη : 0 < η) (hx : x ∈ Set.Icc 0 1) :
    smoothDistSq η x = 0 := by
  unfold smoothDistSq smoothSqCore
  have h1 : -x / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) hη.le
  have h2 : (x - 1) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hη.le
  simp [h1, h2]

private theorem sq_sub_clamp_le_smoothDistSq {η x : ℝ} (hη : 0 < η) :
    (x - max 0 (min 1 x)) ^ 2 ≤ smoothDistSq η x + η ^ 2 := by
  have hnn1 : 0 ≤ η ^ 2 * smoothSqCore (-x / η) :=
    mul_nonneg (sq_nonneg η) (smoothSqCore_nonneg _)
  have hnn2 : 0 ≤ η ^ 2 * smoothSqCore ((x - 1) / η) :=
    mul_nonneg (sq_nonneg η) (smoothSqCore_nonneg _)
  by_cases hx0 : x < 0
  · have hcl : max (0 : ℝ) (min 1 x) = 0 := by
      rw [min_eq_right (by linarith), max_eq_left hx0.le]
    rw [hcl, sub_zero]
    have hcore := sq_le_smoothSqCore_add_one (u := -x / η) (div_nonneg (by linarith) hη.le)
    have hmul := mul_le_mul_of_nonneg_left hcore (sq_nonneg η)
    have hsq : η ^ 2 * (-x / η) ^ 2 = x ^ 2 := by
      have hη' := hη.ne'; field_simp
    unfold smoothDistSq
    linarith
  · push Not at hx0
    by_cases hx1 : x ≤ 1
    · have hcl : max (0 : ℝ) (min 1 x) = x := by rw [min_eq_right hx1, max_eq_right hx0]
      rw [hcl, sub_self, zero_pow two_ne_zero]
      unfold smoothDistSq
      linarith [sq_nonneg η]
    · push Not at hx1
      have hcl : max (0 : ℝ) (min 1 x) = 1 := by
        rw [min_eq_left hx1.le, max_eq_right zero_le_one]
      rw [hcl]
      have hcore := sq_le_smoothSqCore_add_one (u := (x - 1) / η) (div_nonneg (by linarith) hη.le)
      have hmul := mul_le_mul_of_nonneg_left hcore (sq_nonneg η)
      have hsq : η ^ 2 * ((x - 1) / η) ^ 2 = (x - 1) ^ 2 := by
        have hη' := hη.ne'; field_simp
      unfold smoothDistSq
      linarith

private theorem hasDerivAt_smoothDistSq {η : ℝ} (hη : 0 < η) (x : ℝ) :
    HasDerivAt (smoothDistSq η)
      (-η * smoothSqCoreD1 (-x / η) + η * smoothSqCoreD1 ((x - 1) / η)) x := by
  have hη' := hη.ne'
  have h1 : HasDerivAt (fun x : ℝ => smoothSqCore (-x / η))
      (smoothSqCoreD1 (-x / η) * (-η⁻¹)) x := by
    have ha : HasDerivAt (fun x : ℝ => -x / η) (-η⁻¹) x := by
      simpa [div_eq_mul_inv, neg_mul] using (hasDerivAt_id x).neg.div_const η
    exact (hasDerivAt_smoothSqCore (-x / η)).comp x ha
  have h2 : HasDerivAt (fun x : ℝ => smoothSqCore ((x - 1) / η))
      (smoothSqCoreD1 ((x - 1) / η) * η⁻¹) x := by
    have ha : HasDerivAt (fun x : ℝ => (x - 1) / η) η⁻¹ x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const 1).div_const η
    exact (hasDerivAt_smoothSqCore ((x - 1) / η)).comp x ha
  have hsum := (h1.const_mul (η ^ 2)).add (h2.const_mul (η ^ 2))
  refine hsum.congr_deriv ?_
  field_simp

private theorem abs_iteratedDeriv_three_smoothDistSq_le {η : ℝ} (hη : 0 < η) (x : ℝ) :
    |iteratedDeriv 3 (smoothDistSq η) x| ≤ 8160 / η := by
  have hη' := hη.ne'
  have h1 : iteratedDeriv 3 (fun y : ℝ => smoothSqCore (-y / η)) x =
      (-η⁻¹) ^ 3 * smoothSqCoreD3 (-x / η) := by
    have heq : (fun y : ℝ => smoothSqCore (-y / η)) = fun y => smoothSqCore ((-η⁻¹) * y) := by
      funext y; ring_nf
    rw [heq, iteratedDeriv_comp_const_mul contDiff_smoothSqCore]
    dsimp only
    rw [iteratedDeriv_three_smoothSqCore]
    ring_nf
  have h2 : iteratedDeriv 3 (fun y : ℝ => smoothSqCore ((y - 1) / η)) x =
      (η⁻¹) ^ 3 * smoothSqCoreD3 ((x - 1) / η) := by
    have heq : (fun y : ℝ => smoothSqCore ((y - 1) / η)) =
        fun y => (fun u : ℝ => smoothSqCore (η⁻¹ * u)) (y - 1) := by
      funext y; ring_nf
    rw [heq, congrFun (iteratedDeriv_comp_sub_const 3 (fun u : ℝ => smoothSqCore (η⁻¹ * u)) 1) x,
      iteratedDeriv_comp_const_mul contDiff_smoothSqCore]
    dsimp only
    rw [iteratedDeriv_three_smoothSqCore]
    ring_nf
  have hcd1 : ContDiff ℝ 3 (fun y : ℝ => smoothSqCore (-y / η)) :=
    contDiff_smoothSqCore.comp (by fun_prop)
  have hcd2 : ContDiff ℝ 3 (fun y : ℝ => smoothSqCore ((y - 1) / η)) :=
    contDiff_smoothSqCore.comp (by fun_prop)
  have h3 : iteratedDeriv 3 (smoothDistSq η) x =
      η ^ 2 * ((-η⁻¹) ^ 3 * smoothSqCoreD3 (-x / η)) +
        η ^ 2 * ((η⁻¹) ^ 3 * smoothSqCoreD3 ((x - 1) / η)) := by
    change iteratedDeriv 3
      ((fun y : ℝ => η ^ 2 * smoothSqCore (-y / η)) +
        (fun y : ℝ => η ^ 2 * smoothSqCore ((y - 1) / η))) x = _
    rw [iteratedDeriv_add (contDiff_const.mul hcd1).contDiffAt
        (contDiff_const.mul hcd2).contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, h1, h2]
  rw [h3]
  have hsimp : η ^ 2 * ((-η⁻¹) ^ 3 * smoothSqCoreD3 (-x / η)) +
      η ^ 2 * ((η⁻¹) ^ 3 * smoothSqCoreD3 ((x - 1) / η)) =
      (smoothSqCoreD3 ((x - 1) / η) - smoothSqCoreD3 (-x / η)) / η := by
    field_simp; ring
  rw [hsimp, abs_div, abs_of_pos hη]
  have htri : |smoothSqCoreD3 ((x - 1) / η) - smoothSqCoreD3 (-x / η)| ≤ 8160 := by
    have := abs_sub (smoothSqCoreD3 ((x - 1) / η)) (smoothSqCoreD3 (-x / η))
    linarith [abs_smoothSqCoreD3_le ((x - 1) / η), abs_smoothSqCoreD3_le (-x / η)]
  exact div_le_div_of_nonneg_right htri hη.le

private theorem abs_smoothDistSq_sub_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (a b : ℝ) :
    |smoothDistSq η a - smoothDistSq η b| ≤ 600 * (1 + |a| + |b|) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b, add_right_comm 1 |a| |b|]
    exact this b a (le_of_not_ge hab)
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (smoothDistSq η)
    (fun x => -η * smoothSqCoreD1 (-x / η) + η * smoothSqCoreD1 ((x - 1) / η)) hlt
    (fun x _ => (hasDerivAt_smoothDistSq hη0 x).continuousAt.continuousWithinAt)
    (fun x _ => hasDerivAt_smoothDistSq hη0 x)
  have hdiff : smoothDistSq η b - smoothDistSq η a =
      (-η * smoothSqCoreD1 (-c / η) + η * smoothSqCoreD1 ((c - 1) / η)) * (b - a) := by
    have hne : b - a ≠ 0 := by linarith
    rw [eq_div_iff hne] at hslope
    linarith
  have hc_abs : |c| ≤ |a| + |b| := by
    rw [abs_le]
    constructor <;> linarith [hc.1, hc.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  have hderiv_le : |-η * smoothSqCoreD1 (-c / η) + η * smoothSqCoreD1 ((c - 1) / η)| ≤
      600 * (1 + |a| + |b|) := by
    have h1 : |η * smoothSqCoreD1 (-c / η)| ≤ 258 + 2 * |c| := by
      rw [abs_mul, abs_of_pos hη0]
      have hle := abs_smoothSqCoreD1_le (-c / η)
      rw [abs_div, abs_neg, abs_of_pos hη0] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hη0.le
      rw [mul_add, ← mul_assoc, mul_comm η 2, mul_assoc, mul_div_cancel₀ _ hη0.ne'] at hmul
      nlinarith
    have h2 : |η * smoothSqCoreD1 ((c - 1) / η)| ≤ 260 + 2 * |c| := by
      rw [abs_mul, abs_of_pos hη0]
      have hle := abs_smoothSqCoreD1_le ((c - 1) / η)
      rw [abs_div, abs_of_pos hη0] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hη0.le
      rw [mul_add, ← mul_assoc, mul_comm η 2, mul_assoc, mul_div_cancel₀ _ hη0.ne'] at hmul
      have hsub : |c - 1| ≤ |c| + 1 := by
        simpa using abs_sub c 1
      nlinarith
    have htri : |-η * smoothSqCoreD1 (-c / η) + η * smoothSqCoreD1 ((c - 1) / η)| ≤
        |η * smoothSqCoreD1 (-c / η)| + |η * smoothSqCoreD1 ((c - 1) / η)| := by
      simpa only [neg_mul, abs_neg] using
        abs_add_le (-(η * smoothSqCoreD1 (-c / η))) (η * smoothSqCoreD1 ((c - 1) / η))
    linarith [abs_nonneg a, abs_nonneg b]
  rw [abs_sub_comm (smoothDistSq η a), hdiff, abs_mul, abs_of_pos (sub_pos.2 hlt),
    abs_sub_comm a b, abs_of_pos (sub_pos.2 hlt)]
  exact mul_le_mul_of_nonneg_right hderiv_le (sub_pos.2 hlt).le

/-! ### Bridge from `q`-biased cube to `Measure.pi` and Gaussian noise stability -/

private noncomputable def biasedMeasure (q : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (1 - q)) • Measure.dirac (biasedBit q false) +
    (ENNReal.ofReal q) • Measure.dirac (biasedBit q true)

private theorem isProbabilityMeasure_biasedMeasure {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsProbabilityMeasure (biasedMeasure q) := by
  refine ⟨?_⟩
  simp only [biasedMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
    ← ENNReal.ofReal_add (sub_pos.2 hq1).le hq0.le]
  simp

private theorem integral_biasedMeasure {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (g : ℝ → ℝ) :
    ∫ s, g s ∂biasedMeasure q = (1 - q) * g (biasedBit q false) + q * g (biasedBit q true) := by
  have hfin1 : IsFiniteMeasure ((ENNReal.ofReal (1 - q)) • Measure.dirac (biasedBit q false)) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hfin2 : IsFiniteMeasure ((ENNReal.ofReal q) • Measure.dirac (biasedBit q true)) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hint1 : Integrable g ((ENNReal.ofReal (1 - q)) • Measure.dirac (biasedBit q false)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint2 : Integrable g ((ENNReal.ofReal q) • Measure.dirac (biasedBit q true)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [biasedMeasure, integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (sub_pos.2 hq1).le,
    ENNReal.toReal_ofReal hq0.le, smul_eq_mul, smul_eq_mul]

private theorem hasSecondMoments_biasedMeasure {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSecondMoments (max 3 (1 / (q * (1 - q)))) (biasedMeasure q) := by
  have := isProbabilityMeasure_biasedMeasure hq0 hq1
  have hpos : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.2 hq1)
  have hbound : ∀ᵐ s ∂biasedMeasure q, ‖s‖ ≤ max |biasedBit q false| |biasedBit q true| := by
    rw [ae_iff]
    have hmeas : MeasurableSet {a : ℝ | ¬‖a‖ ≤ max |biasedBit q false| |biasedBit q true|} :=
      (measurableSet_le continuous_norm.measurable measurable_const).compl
    rw [biasedMeasure, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hmeas,
      Measure.dirac_apply' _ hmeas]
    simp [Real.norm_eq_abs]
  refine ⟨MemLp.of_bound aestronglyMeasurable_id _ hbound, ?_, ?_, ?_⟩
  · rw [integral_biasedMeasure hq0 hq1]; exact biasedBit_mean q
  · rw [integral_biasedMeasure hq0 hq1]; exact biasedBit_sq_mean hq0 hq1
  · rw [integral_biasedMeasure hq0 hq1]
    have h4 : (1 - q) * biasedBit q false ^ 4 + q * biasedBit q true ^ 4 =
        (1 - 3 * q * (1 - q)) / (q * (1 - q)) := by
      simp only [biasedBit_false, biasedBit_true, div_pow,
        show √(q * (1 - q)) ^ 4 = (q * (1 - q)) ^ 2 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_sqrt hpos.le]]
      have hne : q * (1 - q) ≠ 0 := hpos.ne'
      field_simp
      ring
    rw [h4]
    have hle : (1 - 3 * q * (1 - q)) / (q * (1 - q)) ≤ 1 / (q * (1 - q)) :=
      div_le_div_of_nonneg_right (by nlinarith) hpos.le
    exact hle.trans (le_max_right _ _)

private theorem integral_pi_biasedMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (g : (ι → ℝ) → ℝ) :
    ∫ z, g z ∂Measure.pi (fun _ : ι => biasedMeasure q) =
      bernoulliAverage q (fun x => g (fun i => biasedBit q (x i))) := by
  have := isProbabilityMeasure_biasedMeasure hq0 hq1
  have hinj : Function.Injective (biasedBit q) := by
    intro a b hab
    have hpos : 0 < √(q * (1 - q)) := sqrt_pos.2 (mul_pos hq0 (sub_pos.2 hq1))
    cases a <;> cases b <;> try rfl
    · simp only [biasedBit_false, biasedBit_true, div_left_inj₀ hpos.ne'] at hab
      linarith
    · simp only [biasedBit_false, biasedBit_true, div_left_inj₀ hpos.ne'] at hab
      linarith
  let μBool : Measure Bool :=
    (ENNReal.ofReal (1 - q)) • Measure.dirac false + (ENNReal.ofReal q) • Measure.dirac true
  have : IsProbabilityMeasure μBool := ⟨by
    simp only [μBool, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add (sub_pos.2 hq1).le hq0.le]
    simp⟩
  have hmap1 : μBool.map (biasedBit q) = biasedMeasure q := by
    classical
    ext s hs
    rw [Measure.map_apply (measurable_of_countable _) hs]
    simp [μBool, biasedMeasure, add_apply, smul_apply, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (measurable_of_countable _ hs), Set.indicator_apply]
  have hmap : Measure.pi (fun _ : ι => biasedMeasure q) =
      (Measure.pi fun _ : ι => μBool).map (fun x i => biasedBit q (x i)) := by
    rw [Measure.pi_map_pi fun _ => (measurable_of_countable _).aemeasurable]
    simp only [hmap1]
  have hemb : MeasurableEmbedding (fun (x : ι → Bool) i => biasedBit q (x i)) :=
    .of_countable fun x y h => funext fun i => hinj (congrFun h i)
  rw [hmap, hemb.integral_map, integral_fintype .of_finite, bernoulliAverage]
  refine sum_congr rfl fun x _ => ?_
  rw [← Set.univ_pi_singleton, Measure.real, Measure.pi_pi, ENNReal.toReal_prod, bernoulliWeight]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  cases x i
  · simp [μBool, ENNReal.toReal_ofReal (sub_pos.2 hq1).le]
  · simp [μBool, ENNReal.toReal_ofReal hq0.le]

private theorem multilinearEval_biasedFourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    multilinearEval (biasedFourierCoeff q f) (fun i => biasedBit q (x i)) = f x := by
  rw [multilinearEval_def]
  simp_rw [← biasedChi_eq]
  exact sum_biasedFourierCoeff_mul_biasedChi hq0 hq1 f x

private theorem integral_multilinearEval_mul_gaussianReal {ι : Type*} [Fintype ι]
    (c d : Finset ι → ℝ) :
    ∫ z, multilinearEval c z * multilinearEval d z ∂Measure.pi (fun _ : ι => gaussianReal 0 1) =
      ∑ S, c S * d S := by
  set γ := Measure.pi fun _ : ι => gaussianReal 0 1
  have h4 : ∀ _ : ι, MemLp id 4 (gaussianReal 0 1) := fun _ =>
    by exact_mod_cast memLp_id_gaussianReal (μ := 0) (v := 1) 4
  have hsum (e : Finset ι → ℝ) : ∫ z, multilinearEval e z ^ 2 ∂γ = ∑ S, e S ^ 2 :=
    integral_multilinearEval_sq _ h4 (fun _ => integral_id_gaussianReal)
      (fun _ => integral_sq_gaussianReal) e
  have hadd : multilinearEval (c + d) = fun z => multilinearEval c z + multilinearEval d z := by
    funext z; simp [multilinearEval_def, add_mul, sum_add_distrib]
  have hsub : multilinearEval (c - d) = fun z => multilinearEval c z - multilinearEval d z := by
    funext z; simp [multilinearEval_def, sub_mul, sum_sub_distrib]
  have hpol : (fun z => multilinearEval c z * multilinearEval d z) =
      fun z => (multilinearEval (c + d) z ^ 2 - multilinearEval (c - d) z ^ 2) / 4 := by
    funext z; rw [hadd, hsub]; ring
  have hint1 := integrable_multilinearEval_pow (fun _ : ι => gaussianReal 0 1) h4 (c + d)
    (j := 2) (by norm_num)
  have hint2 := integrable_multilinearEval_pow (fun _ : ι => gaussianReal 0 1) h4 (c - d)
    (j := 2) (by norm_num)
  rw [hpol, integral_div, integral_sub hint1 hint2, hsum (c + d), hsum (c - d), ← sum_sub_distrib,
    sum_div]
  refine sum_congr rfl fun S _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

private theorem gaussianNoiseStability_multilinearEval {ι : Type*} [Fintype ι]
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (c : Finset ι → ℝ) :
    gaussianNoiseStability ρ (multilinearEval c) = ∑ S, ρ ^ #S * c S ^ 2 := by
  have h4 : ∀ _ : ι, MemLp id 4 (gaussianReal 0 1) := fun _ =>
    by exact_mod_cast memLp_id_gaussianReal (μ := 0) (v := 1) 4
  have h2 : MemLp (multilinearEval c) 2 (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    (memLp_multilinearEval _ (p := 4) (by norm_num) (by exact_mod_cast h4) c).mono_exponent
      (by norm_num)
  rw [gaussianNoiseStability_eq_integral_mul_gaussianNoiseOp hρ h2]
  have hop : gaussianNoiseOp ρ (multilinearEval c) =
      multilinearEval (fun S => ρ ^ #S * c S) := by
    funext z
    have h := gaussianNoiseOp_sum_mul_prod ρ univ c id z
    simp only [id_eq] at h
    have heq : (fun x : ι → ℝ => ∑ S : Finset ι, c S * ∏ i ∈ S, x i) = multilinearEval c :=
      funext fun x => (multilinearEval_def c x).symm
    rw [heq] at h
    simpa [multilinearEval_def, mul_comm, mul_left_comm, mul_assoc] using h
  rw [hop, integral_multilinearEval_mul_gaussianReal]
  refine sum_congr rfl fun S _ => ?_
  ring

private theorem abs_integral_smoothDistSq_sub_le {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {B : ℝ}
    (hμ : ∀ i, HasSecondMoments B (μ i)) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (c d : Finset ι → ℝ) (hc2 : ∑ S, c S ^ 2 ≤ 1) (hd2 : ∑ S, d S ^ 2 ≤ 1) :
    |∫ z, smoothDistSq η (multilinearEval c z) ∂Measure.pi μ -
        ∫ z, smoothDistSq η (multilinearEval d z) ∂Measure.pi μ| ≤
      1800 * √(∑ S, (c S - d S) ^ 2) := by
  set P := Measure.pi μ
  have hm4 (i : ι) := (hμ i).memLp_four
  have hint_c : Integrable (fun z => smoothDistSq η (multilinearEval c z)) P :=
    integrable_comp_of_memLp (contDiff_smoothDistSq η)
      (abs_iteratedDeriv_three_smoothDistSq_le hη0)
      ((memLp_multilinearEval μ (p := 4) (by norm_num) (by exact_mod_cast hm4) c).mono_exponent
        (by norm_num))
  have hint_d : Integrable (fun z => smoothDistSq η (multilinearEval d z)) P :=
    integrable_comp_of_memLp (contDiff_smoothDistSq η)
      (abs_iteratedDeriv_three_smoothDistSq_le hη0)
      ((memLp_multilinearEval μ (p := 4) (by norm_num) (by exact_mod_cast hm4) d).mono_exponent
        (by norm_num))
  have hsub_eval : (fun z => multilinearEval c z - multilinearEval d z) =
      multilinearEval (c - d) := by
    funext z; simp [multilinearEval_def, sub_mul, sum_sub_distrib]
  have hsq_eq (e : Finset ι → ℝ) : ∫ z, multilinearEval e z ^ 2 ∂P = ∑ S, e S ^ 2 :=
    integral_multilinearEval_sq μ hm4 (fun i => (hμ i).integral_id) (fun i => (hμ i).integral_sq) e
  have hfc2 : Integrable (fun z => multilinearEval c z ^ 2) P :=
    integrable_multilinearEval_pow μ hm4 c (j := 2) (by norm_num)
  have hfd2 : Integrable (fun z => multilinearEval d z ^ 2) P :=
    integrable_multilinearEval_pow μ hm4 d (j := 2) (by norm_num)
  have hfr2 : Integrable (fun z => multilinearEval (c - d) z ^ 2) P :=
    integrable_multilinearEval_pow μ hm4 (c - d) (j := 2) (by norm_num)
  have hmul_int (f g : (ι → ℝ) → ℝ) (hf : Continuous f) (hg : Continuous g)
      (hf2 : Integrable (fun z => f z ^ 2) P) (hg2 : Integrable (fun z => g z ^ 2) P) :
      Integrable (fun z => |f z| * |g z|) P := by
    refine ((hf2.add hg2).div_const 2).mono' (hf.abs.mul hg.abs).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)), Pi.add_apply]
    nlinarith [sq_nonneg (|f z| - |g z|), sq_abs (f z), sq_abs (g z)]
  have hcs_bound (f : (ι → ℝ) → ℝ) (hf : Continuous f) (hf2 : Integrable (fun z => f z ^ 2) P)
      (hfb : ∫ z, f z ^ 2 ∂P ≤ 1) :
      ∫ z, |f z| * |multilinearEval (c - d) z| ∂P ≤ √(∑ S, (c S - d S) ^ 2) := by
    have hcs := sq_integral_mul_le (P := P) (f := fun z => |f z|)
      (g := fun z => |multilinearEval (c - d) z|)
      (by simpa [sq_abs] using hf2) (by simpa [sq_abs] using hfr2)
      (hmul_int f _ hf (continuous_multilinearEval _) hf2 hfr2)
    simp only [sq_abs, hsq_eq] at hcs
    have hnn : 0 ≤ ∫ z, |f z| * |multilinearEval (c - d) z| ∂P :=
      integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    refine (pow_le_pow_iff_left₀ hnn (sqrt_nonneg _) two_ne_zero).1 ?_
    rw [sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    calc (∫ z, |f z| * |multilinearEval (c - d) z| ∂P) ^ 2
        ≤ (∫ z, f z ^ 2 ∂P) * ∑ S, (c S - d S) ^ 2 := hcs
      _ ≤ 1 * ∑ S, (c S - d S) ^ 2 :=
          mul_le_mul_of_nonneg_right hfb (sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := one_mul _
  have h1 := hcs_bound (fun _ => (1 : ℝ)) continuous_const (by simp) (by simp)
  have h2 := hcs_bound (multilinearEval c) (continuous_multilinearEval c) hfc2
    ((hsq_eq c).trans_le hc2)
  have h3 := hcs_bound (multilinearEval d) (continuous_multilinearEval d) hfd2
    ((hsq_eq d).trans_le hd2)
  have hi1 := hmul_int (fun _ => (1 : ℝ)) _ continuous_const (continuous_multilinearEval _)
    (by simp) hfr2
  have hi2 := hmul_int (multilinearEval c) _ (continuous_multilinearEval c)
    (continuous_multilinearEval _) hfc2 hfr2
  have hi3 := hmul_int (multilinearEval d) _ (continuous_multilinearEval d)
    (continuous_multilinearEval _) hfd2 hfr2
  have hi12 : Integrable (fun z => |(1 : ℝ)| * |multilinearEval (c - d) z| +
      |multilinearEval c z| * |multilinearEval (c - d) z|) P := hi1.add hi2
  rw [← integral_sub hint_c hint_d]
  calc |∫ z, (smoothDistSq η (multilinearEval c z) - smoothDistSq η (multilinearEval d z)) ∂P|
      ≤ ∫ z, |smoothDistSq η (multilinearEval c z) - smoothDistSq η (multilinearEval d z)| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, 600 * (|1| * |multilinearEval (c - d) z| +
          |multilinearEval c z| * |multilinearEval (c - d) z| +
          |multilinearEval d z| * |multilinearEval (c - d) z|) ∂P := by
        refine integral_mono (hint_c.sub hint_d).abs ((hi12.add hi3).const_mul 600)
          fun z => ?_
        have hpt := abs_smoothDistSq_sub_le hη0 hη1 (multilinearEval c z) (multilinearEval d z)
        rw [congrFun hsub_eval z] at hpt
        have : 600 * (1 + |multilinearEval c z| + |multilinearEval d z|) *
            |multilinearEval (c - d) z| =
          600 * (|(1 : ℝ)| * |multilinearEval (c - d) z| +
            |multilinearEval c z| * |multilinearEval (c - d) z| +
            |multilinearEval d z| * |multilinearEval (c - d) z|) := by
          rw [abs_one]; ring
        linarith
    _ = 600 * ((∫ z, |(1 : ℝ)| * |multilinearEval (c - d) z| ∂P) +
          (∫ z, |multilinearEval c z| * |multilinearEval (c - d) z| ∂P) +
          (∫ z, |multilinearEval d z| * |multilinearEval (c - d) z| ∂P)) := by
        rw [integral_const_mul, integral_add hi12 hi3, integral_add hi1 hi2]
    _ ≤ 600 * (√(∑ S, (c S - d S) ^ 2) + √(∑ S, (c S - d S) ^ 2) + √(∑ S, (c S - d S) ^ 2)) := by
        gcongr
    _ = 1800 * √(∑ S, (c S - d S) ^ 2) := by ring

/-! ### "Thresholds are Stablest" on `{0, 1}^ι_{(q)}` -/

/-- **"Thresholds are Stablest" (Mossel–O'Donnell–Oleszkiewicz)**:
for every `q ∈ (0, 1/2)`, `ρ ∈ [-q / (1 - q), 0)`, and `ε > 0`, there exist `τ > 0` and
`δ ∈ (0, 1)` such that for every finite index set `ι` and every `f : (ι → Bool) → [0, 1]` with
`∀ i, Inf_i(T_{1 - δ} f) ≤ τ`, we have `S_ρ(f) ≥ Γ_ρ(E_q[f]) - ε`. -/
theorem thresholds_are_stablest {q ρ ε : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hρ0 : -(q / (1 - q)) ≤ ρ) (hρ1 : ρ < 0) (hε : 0 < ε) :
    ∃ τ > 0, ∃ δ > 0, δ < 1 ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ),
        (∀ x, f x ∈ Set.Icc 0 1) →
        (∀ i, biasedInfluence q i (becknerOp q (1 - δ) f) ≤ τ) →
        gaussianQuadrant ρ (bernoulliAverage q f) (bernoulliAverage q f) - ε ≤
          biasedNoiseStability q ρ f := by
  have hq_lt1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hρ_gt_neg1 : -1 < ρ := by
    have : q / (1 - q) < 1 := (div_lt_one h1q).2 (by linarith)
    linarith
  have hρ_abs_lt1 : |ρ| < 1 := abs_lt.2 ⟨hρ_gt_neg1, by linarith⟩
  -- Step 1: pick `M : ℕ` and `δ ∈ (0, 1/2)` so `|S_ρ(f) - S_ρ(T_{1-δ} f)| ≤ ε / 8`.
  obtain ⟨M, hM⟩ : ∃ M : ℕ, |ρ| ^ M ≤ ε / 8 := by
    have hT := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg ρ) hρ_abs_lt1
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hT) (ε / 8) (by positivity)
    refine ⟨M, ?_⟩
    have := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (abs_nonneg ρ) M)] at this
    exact this.le
  set δ := min (1 / 2) (ε / (16 * (M + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ1 : δ < 1 := hδ_half.trans_lt (by norm_num)
  have h2Mδ : 2 * (M : ℝ) * δ ≤ ε / 8 := by
    have hle : δ ≤ ε / (16 * (M + 1)) := min_le_right _ _
    calc 2 * (M : ℝ) * δ ≤ 2 * (M : ℝ) * (ε / (16 * (M + 1))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 8 * ((M : ℝ) / ((M : ℝ) + 1)) := by field_simp; ring
      _ ≤ ε / 8 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith))
          (by positivity)
      _ = ε / 8 := mul_one _
  -- Step 2: pick smoothing scale `η`, degree cutoff `k`, and influence threshold `τ`.
  set η := min (1 / 2) (ε / 32)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hη_sq : η ^ 2 ≤ (ε / 32) ^ 2 :=
    pow_le_pow_left₀ hη0.le (min_le_right _ _) 2
  set B := max 3 (1 / (q * (1 - q)))
  have hB3 : 3 ≤ B := le_max_left _ _
  have hB1 : 1 ≤ B := by linarith
  set C := max 16 (3 * B)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 3600 * (1 - δ) ^ k ≤ (ε / 32) ^ 2 := by
    have hT := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - δ)
      (by linarith : 1 - δ < 1)).const_mul 3600
    rw [mul_zero] at hT
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 hT) ((ε / 32) ^ 2) (by positivity)
    refine ⟨k, ?_⟩
    have := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this.le
  set K_inv := (8160 / η) / 3 * √B * √C ^ k * k + 1
  have hK_inv : 0 < K_inv := by positivity
  set τ := ((ε / 32) ^ 2 / K_inv) ^ 2
  have hτ0 : 0 < τ := by positivity
  refine ⟨τ, hτ0, δ, hδ0, hδ1, ?_⟩
  intro ι _ _ f hf01 hinf
  set h := becknerOp q (1 - δ) f
  have hh01 : ∀ x, h x ∈ Set.Icc 0 1 :=
    becknerOp_mem_Icc hq0 hq1.le (by linarith [div_pos hq0 h1q]) (by linarith) hf01
  have hμ_eq : bernoulliAverage q h = bernoulliAverage q f :=
    bernoulliAverage_becknerOp hq0 hq_lt1 (1 - δ) f
  -- Part A: `|S_ρ(f) - S_ρ(h)| ≤ ε / 8`.
  have hstab_close : |biasedNoiseStability q ρ f - biasedNoiseStability q ρ h| ≤ ε / 8 := by
    rw [biasedNoiseStability_eq_sum hq0 hq_lt1, biasedNoiseStability_eq_sum hq0 hq_lt1,
      ← sum_sub_distrib]
    have hterm (S : Finset ι) :
        ρ ^ #S * biasedFourierCoeff q f S ^ 2 - ρ ^ #S * biasedFourierCoeff q h S ^ 2 =
          ρ ^ #S * (1 - (1 - δ) ^ (2 * #S)) * biasedFourierCoeff q f S ^ 2 := by
      simp only [h, biasedFourierCoeff_becknerOp hq0 hq_lt1, mul_pow, ← pow_mul, mul_comm (#S) 2]
      ring
    simp_rw [hterm]
    calc |∑ S, ρ ^ #S * (1 - (1 - δ) ^ (2 * #S)) * biasedFourierCoeff q f S ^ 2|
        ≤ ∑ S, |ρ ^ #S * (1 - (1 - δ) ^ (2 * #S)) * biasedFourierCoeff q f S ^ 2| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ S with S ≠ ∅, (ε / 8) * biasedFourierCoeff q f S ^ 2 := by
          rw [sum_filter]
          refine sum_le_sum fun S _ => ?_
          by_cases hS : S = ∅
          · subst hS; simp
          · simp only [ne_eq, hS, not_false_eq_true, ite_true, abs_mul, abs_pow, sq_abs]
            have h1d0 : 0 ≤ 1 - δ := by linarith
            have h1d1 : 1 - δ ≤ 1 := by linarith
            have hsub_nn : 0 ≤ 1 - (1 - δ) ^ (2 * #S) :=
              sub_nonneg.2 (pow_le_one₀ h1d0 h1d1)
            rw [abs_of_nonneg hsub_nn]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rcases le_or_gt #S M with hSM | hSM
            · have hbern : 1 - (2 * #S : ℕ) * δ ≤ (1 - δ) ^ (2 * #S) := by
                have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith) (2 * #S)
                simpa only [sub_eq_add_neg, mul_neg] using this
              have h1 : 1 - (1 - δ) ^ (2 * #S) ≤ ε / 8 := by
                have hSM' : (#S : ℝ) ≤ (M : ℝ) := by exact_mod_cast hSM
                have h2 : ((2 * #S : ℕ) : ℝ) * δ ≤ 2 * (M : ℝ) * δ := by
                  push_cast; nlinarith
                linarith
              exact (mul_le_of_le_one_left hsub_nn (pow_le_one₀ (abs_nonneg ρ) hρ_abs_lt1.le)).trans
                h1
            · have hpow : |ρ| ^ #S ≤ |ρ| ^ M :=
                pow_le_pow_of_le_one (abs_nonneg ρ) hρ_abs_lt1.le hSM.le
              have hsub_le1 : 1 - (1 - δ) ^ (2 * #S) ≤ 1 := by
                linarith [pow_nonneg h1d0 (2 * #S)]
              exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg ρ) _) hsub_le1).trans
                (hpow.trans hM)
      _ = (ε / 8) * biasedVariance q f := by rw [← mul_sum, biasedVariance_eq_sum_sq hq0 hq_lt1]
      _ ≤ (ε / 8) * 1 := mul_le_mul_of_nonneg_left (biasedVariance_le_one hq0 hq_lt1 hf01)
          (by positivity)
      _ = ε / 8 := mul_one _
  -- Part B: compare `h` on `{0, 1}^ι_{(q)}` with `G = multilinearEval (biasedFourierCoeff q h)` on
  -- `γ`.
  set c := biasedFourierCoeff q h
  set c_lo : Finset ι → ℝ := fun S => if #S ≤ k then c S else 0
  set G : (ι → ℝ) → ℝ := multilinearEval c
  set G_clamp : (ι → ℝ) → ℝ := fun z => max 0 (min 1 (G z))
  set γ := Measure.pi fun _ : ι => gaussianReal 0 1
  have := isProbabilityMeasure_biasedMeasure hq0 hq_lt1
  have hc_sum_le1 : ∑ S, c S ^ 2 ≤ 1 := by
    rw [← bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hq0 hq_lt1 h]
    calc bernoulliAverage q (fun x => h x ^ 2)
        ≤ bernoulliAverage q (fun _ => (1 : ℝ)) :=
          bernoulliAverage_mono hq0.le hq_lt1.le fun x => by nlinarith [(hh01 x).1, (hh01 x).2]
      _ = 1 := bernoulliAverage_const q 1
  have hclo_sum_le1 : ∑ S, c_lo S ^ 2 ≤ 1 :=
    (sum_le_sum fun S _ => by
      by_cases hS : #S ≤ k <;> simp [c_lo, hS, sq_nonneg]).trans hc_sum_le1
  have htail_sq : ∑ S, (c S - c_lo S) ^ 2 ≤ ((1 - δ) ^ k) ^ 2 := by
    have heq : ∑ S, (c S - c_lo S) ^ 2 = ∑ S with k < #S, c S ^ 2 := by
      rw [sum_filter]
      refine sum_congr rfl fun S _ => ?_
      by_cases hS : #S ≤ k <;> simp [c_lo, hS, not_lt.2, lt_of_not_ge]
    rw [heq]
    calc ∑ S with k < #S, c S ^ 2
        ≤ ∑ S with S ≠ ∅, ((1 - δ) ^ k) ^ 2 * biasedFourierCoeff q f S ^ 2 := by
          refine (sum_le_sum fun S hS => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => by positivity)
          · simp only [c, h, biasedFourierCoeff_becknerOp hq0 hq_lt1, mul_pow, ← pow_mul]
            refine mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (by linarith) (by linarith) ?_) (sq_nonneg _)
            have := (mem_filter.1 hS).2
            omega
          · simp only [mem_filter, mem_univ, true_and] at hS ⊢
            rintro rfl; simp at hS
      _ = ((1 - δ) ^ k) ^ 2 * biasedVariance q f := by
          rw [← mul_sum, biasedVariance_eq_sum_sq hq0 hq_lt1]
      _ ≤ ((1 - δ) ^ k) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (biasedVariance_le_one hq0 hq_lt1 hf01) (sq_nonneg _)
      _ = ((1 - δ) ^ k) ^ 2 := mul_one _
  have htail_sqrt : √(∑ S, (c S - c_lo S) ^ 2) ≤ (1 - δ) ^ k :=
    (sqrt_le_sqrt htail_sq).trans_eq (sqrt_sq (pow_nonneg (by linarith) k))
  -- Apply `C³` invariance to `c_lo` and `smoothDistSq η`.
  have hinv_lo :
      |∫ z, smoothDistSq η (multilinearEval c_lo z) ∂Measure.pi (fun _ : ι => biasedMeasure q) -
          ∫ z, smoothDistSq η (multilinearEval c_lo z) ∂γ| ≤
        (ε / 32) ^ 2 := by
    have hclo_var : ∑ S with S ≠ ∅, c_lo S ^ 2 ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans
        hclo_sum_le1
    have hclo_inf (t : ι) : multilinearInfluence c_lo t ≤ τ := by
      rw [multilinearInfluence_def]
      calc ∑ S with t ∈ S, c_lo S ^ 2
          ≤ ∑ S with t ∈ S, c S ^ 2 := sum_le_sum fun S _ => by
            by_cases hS : #S ≤ k <;> simp [c_lo, hS, sq_nonneg]
        _ = biasedInfluence q t h := (biasedInfluence_eq_sum_sq hq0 hq_lt1 t h).symm
        _ ≤ τ := hinf t
    have hbase := abs_integral_comp_multilinearEval_sub_le_general
      (fun _ : ι => biasedMeasure q) (fun _ : ι => gaussianReal 0 1) hB1
      (fun _ => hasSecondMoments_biasedMeasure hq0 hq_lt1)
      (fun _ => hasSecondMoments_gaussianReal hB3)
      (k := k) (fun S hS => by simp [c_lo, not_le.2 hS]) hclo_var hclo_inf
      (contDiff_smoothDistSq η) (abs_iteratedDeriv_three_smoothDistSq_le hη0)
    refine hbase.trans ?_
    have hsqrt_τ : √τ = (ε / 32) ^ 2 / K_inv := sqrt_sq (by positivity)
    rw [hsqrt_τ]
    have hK_le : (8160 / η) / 3 * √B * √C ^ k * k ≤ K_inv := by simp only [K_inv]; linarith
    calc (8160 / η) / 3 * √B * √C ^ k * k * ((ε / 32) ^ 2 / K_inv)
        ≤ K_inv * ((ε / 32) ^ 2 / K_inv) := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (ε / 32) ^ 2 := mul_div_cancel₀ _ hK_inv.ne'
  -- Truncation error on both Boolean and Gaussian sides.
  have htr_bool := abs_integral_smoothDistSq_sub_le (fun _ : ι => biasedMeasure q)
    (fun _ => hasSecondMoments_biasedMeasure hq0 hq_lt1) hη0 hη1 c c_lo hc_sum_le1 hclo_sum_le1
  have htr_gauss := abs_integral_smoothDistSq_sub_le (fun _ : ι => gaussianReal 0 1)
    (fun _ => hasSecondMoments_gaussianReal hB3) hη0 hη1 c c_lo hc_sum_le1 hclo_sum_le1
  have hbool_zero : ∫ z, smoothDistSq η (multilinearEval c z)
      ∂Measure.pi (fun _ : ι => biasedMeasure q) = 0 := by
    rw [integral_pi_biasedMeasure hq0 hq_lt1]
    have hpt : (fun x : ι → Bool =>
          smoothDistSq η (multilinearEval c (fun i => biasedBit q (x i)))) =
        fun _ => 0 := funext fun x => by
      rw [multilinearEval_biasedFourierCoeff hq0 hq_lt1]
      exact smoothDistSq_eq_zero_of_mem_Icc hη0 (hh01 x)
    rw [hpt, bernoulliAverage_const]
  have hψG_le : ∫ z, smoothDistSq η (G z) ∂γ ≤ 2 * (ε / 32) ^ 2 := by
    have htri : |∫ z, smoothDistSq η (G z) ∂γ| ≤
        |∫ z, smoothDistSq η (multilinearEval c z) ∂Measure.pi (fun _ : ι => biasedMeasure q) -
          ∫ z, smoothDistSq η (multilinearEval c_lo z) ∂Measure.pi (fun _ : ι => biasedMeasure q)| +
        |∫ z, smoothDistSq η (multilinearEval c_lo z) ∂Measure.pi (fun _ : ι => biasedMeasure q) -
          ∫ z, smoothDistSq η (multilinearEval c_lo z) ∂γ| +
        |∫ z, smoothDistSq η (multilinearEval c z) ∂γ -
          ∫ z, smoothDistSq η (multilinearEval c_lo z) ∂γ| := by
      have hsub := abs_sub_le
        (∫ z, smoothDistSq η (multilinearEval c z) ∂Measure.pi (fun _ : ι => biasedMeasure q))
        (∫ z, smoothDistSq η (multilinearEval c_lo z) ∂Measure.pi (fun _ : ι => biasedMeasure q))
        (∫ z, smoothDistSq η (multilinearEval c z) ∂γ)
      have hsub2 := abs_sub_le
        (∫ z, smoothDistSq η (multilinearEval c_lo z) ∂Measure.pi (fun _ : ι => biasedMeasure q))
        (∫ z, smoothDistSq η (multilinearEval c_lo z) ∂γ)
        (∫ z, smoothDistSq η (multilinearEval c z) ∂γ)
      rw [abs_sub_comm (∫ z, smoothDistSq η (multilinearEval c_lo z) ∂γ)] at hsub2
      have hsub0 : |∫ z, smoothDistSq η (multilinearEval c z) ∂Measure.pi
            (fun _ : ι => biasedMeasure q) -
          ∫ z, smoothDistSq η (multilinearEval c z) ∂γ| = |∫ z, smoothDistSq η (G z) ∂γ| := by
        rw [hbool_zero, zero_sub, abs_neg]
      linarith
    have h1 : 1800 * √(∑ S, (c S - c_lo S) ^ 2) + 1800 * √(∑ S, (c S - c_lo S) ^ 2) ≤
        (ε / 32) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left htail_sqrt (by norm_num : (0 : ℝ) ≤ 3600), hk]
    exact (le_abs_self _).trans (by linarith)
  -- Part C: bound `Δ² = ∫ (G - G_clamp)² dγ ≤ (ε / 16)²`.
  have h4 : ∀ _ : ι, MemLp id 4 (gaussianReal 0 1) := fun _ =>
    by exact_mod_cast memLp_id_gaussianReal (μ := 0) (v := 1) 4
  have hG_int2 : Integrable (fun z => G z ^ 2) γ :=
    integrable_multilinearEval_pow _ h4 c (j := 2) (by norm_num)
  have hGc_cont : Continuous G_clamp :=
    continuous_const.max (continuous_const.min (continuous_multilinearEval c))
  have hGc01 : ∀ z, G_clamp z ∈ Set.Icc 0 1 := fun z =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hGc2_le1 : ∀ z, G_clamp z ^ 2 ≤ 1 := fun z => by
    rw [sq]; exact (mul_le_of_le_one_left (hGc01 z).1 (hGc01 z).2).trans (hGc01 z).2
  have hGc2 : Integrable (fun z => G_clamp z ^ 2) γ :=
    Integrable.of_mem_Icc 0 1 (hGc_cont.pow 2).aemeasurable
      (ae_of_all _ fun z => ⟨sq_nonneg _, hGc2_le1 z⟩)
  have hdiff_int2 : Integrable (fun z => (G z - G_clamp z) ^ 2) γ := by
    refine ((hG_int2.add hGc2).const_mul 2).mono'
      (((continuous_multilinearEval c).sub hGc_cont).pow 2).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (G z + G_clamp z)]
  have hψG_int : Integrable (fun z => smoothDistSq η (G z)) γ :=
    integrable_comp_of_memLp (contDiff_smoothDistSq η)
      (abs_iteratedDeriv_three_smoothDistSq_le hη0)
      ((memLp_multilinearEval _ (p := 4) (by norm_num) (by exact_mod_cast h4) c).mono_exponent
        (by norm_num))
  set Δ := √(∫ z, (G z - G_clamp z) ^ 2 ∂γ)
  have hΔ_sq : ∫ z, (G z - G_clamp z) ^ 2 ∂γ ≤ (ε / 16) ^ 2 := by
    calc ∫ z, (G z - G_clamp z) ^ 2 ∂γ
        ≤ ∫ z, (smoothDistSq η (G z) + η ^ 2) ∂γ :=
          integral_mono hdiff_int2 (hψG_int.add (integrable_const _))
            fun z => sq_sub_clamp_le_smoothDistSq hη0
      _ = (∫ z, smoothDistSq η (G z) ∂γ) + η ^ 2 := by
          rw [integral_add hψG_int (integrable_const _), integral_const]; simp
      _ ≤ 2 * (ε / 32) ^ 2 + (ε / 32) ^ 2 := add_le_add hψG_le hη_sq
      _ ≤ (ε / 16) ^ 2 := by nlinarith
  have hΔ_le : Δ ≤ ε / 16 := (sqrt_le_sqrt hΔ_sq).trans_eq (sqrt_sq (by positivity))
  -- Part D: transfer mean and stability from `G` to `G_clamp` and invoke negative-`ρ` Borell!
  have hG_mean : ∫ z, G z ∂γ = bernoulliAverage q f := by
    have h1 : ∫ z, G z ∂γ = c ∅ := by
      have hmul := integral_multilinearEval_mul_gaussianReal c (fun S => if S = ∅ then 1 else 0)
      have hone : multilinearEval (fun S : Finset ι => if S = ∅ then 1 else 0) = fun _ => 1 := by
        funext z; simp [multilinearEval_def]
      simpa [hone, G] using hmul
    rw [h1, show c ∅ = biasedFourierCoeff q h ∅ from rfl, biasedFourierCoeff_empty, hμ_eq]
  have hG_norm2 : ∫ z, G z ^ 2 ∂γ ≤ 1 := by
    rw [integral_multilinearEval_sq _ h4 (fun _ => integral_id_gaussianReal)
      (fun _ => integral_sq_gaussianReal)]
    exact hc_sum_le1
  have hGc_norm2 : ∫ z, G_clamp z ^ 2 ∂γ ≤ 1 := by
    calc ∫ z, G_clamp z ^ 2 ∂γ ≤ ∫ _ : ι → ℝ, (1 : ℝ) ∂γ :=
          integral_mono hGc2 (integrable_const 1) hGc2_le1
      _ = 1 := by simp
  have hmean_diff : |(∫ z, G z ∂γ) - (∫ z, G_clamp z ∂γ)| ≤ Δ := by
    have hG_int1 := integrable_multilinearEval_pow (fun _ : ι => gaussianReal 0 1) h4 c
      (j := 1) (by norm_num)
    have hG_int1' : Integrable G γ := by simpa only [pow_one] using hG_int1
    have hGc_int1 : Integrable G_clamp γ :=
      Integrable.of_mem_Icc 0 1 hGc_cont.aemeasurable (ae_of_all _ hGc01)
    have hcs := sq_integral_mul_le (P := γ) (f := fun _ => (1 : ℝ))
      (g := fun z => |G z - G_clamp z|) (by simp)
      (by simpa [sq_abs] using hdiff_int2) (by simpa using (hG_int1'.sub hGc_int1).abs)
    simp only [one_pow, one_mul, integral_const, probReal_univ, smul_eq_mul, sq_abs] at hcs
    rw [← integral_sub hG_int1' hGc_int1]
    refine abs_integral_le_integral_abs.trans ?_
    exact (pow_le_pow_iff_left₀ (integral_nonneg fun _ => abs_nonneg _) (sqrt_nonneg _)
      two_ne_zero).1 (by rw [sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]; exact hcs)
  have hstab_diff : |gaussianNoiseStability ρ G - gaussianNoiseStability ρ G_clamp| ≤ 2 * Δ := by
    set Cρ := correlatedGaussianPi ι ρ
    have hmp1 := measurePreserving_fst_correlatedGaussianPi ι ρ
    have hmp2 := measurePreserving_snd_correlatedGaussianPi ι hρ_abs_lt1.le
    have hmp_int (p : (ι → ℝ) × (ι → ℝ) → ι → ℝ) (hmp : MeasurePreserving p Cρ γ)
        (F : (ι → ℝ) → ℝ) (hF : Continuous F) : ∫ x, F (p x) ∂Cρ = ∫ z, F z ∂γ := by
      conv_rhs =>
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF.aestronglyMeasurable]
    have hG_m2 : MemLp G 2 γ :=
      (memLp_multilinearEval _ (p := 4) (by norm_num) (by exact_mod_cast h4) c).mono_exponent
        (by norm_num)
    have hGc_m2 : MemLp G_clamp 2 γ :=
      MemLp.of_bound hGc_cont.aestronglyMeasurable 1 (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hGc01 z).1]; exact (hGc01 z).2)
    have hGG_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => G p.1 * G p.2) Cρ :=
      (hG_m2.comp_measurePreserving hmp1).integrable_mul (hG_m2.comp_measurePreserving hmp2)
    have hcc_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => G_clamp p.1 * G_clamp p.2) Cρ :=
      (hGc_m2.comp_measurePreserving hmp1).integrable_mul (hGc_m2.comp_measurePreserving hmp2)
    have h1_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => |G p.1 - G_clamp p.1| * |G p.2|) Cρ :=
      ((hG_m2.sub hGc_m2).abs.comp_measurePreserving hmp1).integrable_mul
        (hG_m2.abs.comp_measurePreserving hmp2)
    have h2_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
        |G_clamp p.1| * |G p.2 - G_clamp p.2|) Cρ :=
      (hGc_m2.abs.comp_measurePreserving hmp1).integrable_mul
        ((hG_m2.sub hGc_m2).abs.comp_measurePreserving hmp2)
    have hcs1 : ∫ p, |G p.1 - G_clamp p.1| * |G p.2| ∂Cρ ≤ Δ := by
      have ha : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => |G p.1 - G_clamp p.1| ^ 2) Cρ := by
        rw [show (fun p : (ι → ℝ) × (ι → ℝ) => |G p.1 - G_clamp p.1| ^ 2) =
            (fun z => (G z - G_clamp z) ^ 2) ∘ Prod.fst from funext fun _ => sq_abs _]
        exact hmp1.integrable_comp_of_integrable hdiff_int2
      have hb : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => |G p.2| ^ 2) Cρ := by
        rw [show (fun p : (ι → ℝ) × (ι → ℝ) => |G p.2| ^ 2) =
            (fun z => G z ^ 2) ∘ Prod.snd from funext fun _ => sq_abs _]
        exact hmp2.integrable_comp_of_integrable hG_int2
      have hcs := sq_integral_mul_le (P := Cρ) (f := fun p => |G p.1 - G_clamp p.1|)
        (g := fun p => |G p.2|) ha hb h1_int
      simp only [sq_abs] at hcs
      rw [hmp_int Prod.fst hmp1 (fun z => (G z - G_clamp z) ^ 2)
          (((continuous_multilinearEval c).sub hGc_cont).pow 2),
        hmp_int Prod.snd hmp2 (fun z => G z ^ 2) ((continuous_multilinearEval c).pow 2)] at hcs
      refine (pow_le_pow_iff_left₀
        (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (sqrt_nonneg _) two_ne_zero).1 ?_
      rw [sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      calc _ ≤ (∫ z, (G z - G_clamp z) ^ 2 ∂γ) * 1 :=
            hcs.trans (mul_le_mul_of_nonneg_left hG_norm2 (integral_nonneg fun _ => sq_nonneg _))
        _ = _ := mul_one _
    have hcs2 : ∫ p, |G_clamp p.1| * |G p.2 - G_clamp p.2| ∂Cρ ≤ Δ := by
      have ha : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => |G_clamp p.1| ^ 2) Cρ := by
        rw [show (fun p : (ι → ℝ) × (ι → ℝ) => |G_clamp p.1| ^ 2) =
            (fun z => G_clamp z ^ 2) ∘ Prod.fst from funext fun _ => sq_abs _]
        exact hmp1.integrable_comp_of_integrable hGc2
      have hb : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => |G p.2 - G_clamp p.2| ^ 2) Cρ := by
        rw [show (fun p : (ι → ℝ) × (ι → ℝ) => |G p.2 - G_clamp p.2| ^ 2) =
            (fun z => (G z - G_clamp z) ^ 2) ∘ Prod.snd from funext fun _ => sq_abs _]
        exact hmp2.integrable_comp_of_integrable hdiff_int2
      have hcs := sq_integral_mul_le (P := Cρ) (f := fun p => |G_clamp p.1|)
        (g := fun p => |G p.2 - G_clamp p.2|) ha hb h2_int
      simp only [sq_abs] at hcs
      rw [hmp_int Prod.fst hmp1 (fun z => G_clamp z ^ 2) (hGc_cont.pow 2),
        hmp_int Prod.snd hmp2 (fun z => (G z - G_clamp z) ^ 2)
          (((continuous_multilinearEval c).sub hGc_cont).pow 2)] at hcs
      refine (pow_le_pow_iff_left₀
        (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (sqrt_nonneg _) two_ne_zero).1 ?_
      rw [sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      calc _ ≤ 1 * ∫ z, (G z - G_clamp z) ^ 2 ∂γ :=
            hcs.trans (mul_le_mul_of_nonneg_right hGc_norm2 (integral_nonneg fun _ => sq_nonneg _))
        _ = _ := one_mul _
    rw [gaussianNoiseStability, gaussianNoiseStability, ← integral_sub hGG_int hcc_int]
    calc |∫ p, (G p.1 * G p.2 - G_clamp p.1 * G_clamp p.2) ∂Cρ|
        ≤ ∫ p, |G p.1 * G p.2 - G_clamp p.1 * G_clamp p.2| ∂Cρ := abs_integral_le_integral_abs
      _ ≤ ∫ p, (|G p.1 - G_clamp p.1| * |G p.2| + |G_clamp p.1| * |G p.2 - G_clamp p.2|) ∂Cρ := by
          refine integral_mono (hGG_int.sub hcc_int).abs (h1_int.add h2_int) fun p => ?_
          have hsplit : G p.1 * G p.2 - G_clamp p.1 * G_clamp p.2 =
              (G p.1 - G_clamp p.1) * G p.2 + G_clamp p.1 * (G p.2 - G_clamp p.2) := by ring
          rw [hsplit]
          exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ = (∫ p, |G p.1 - G_clamp p.1| * |G p.2| ∂Cρ) +
            (∫ p, |G_clamp p.1| * |G p.2 - G_clamp p.2| ∂Cρ) := integral_add h1_int h2_int
      _ ≤ Δ + Δ := add_le_add hcs1 hcs2
      _ = 2 * Δ := by ring
  have hstab_G_eq : gaussianNoiseStability ρ G = biasedNoiseStability q ρ h := by
    rw [gaussianNoiseStability_multilinearEval hρ_abs_lt1.le,
      biasedNoiseStability_eq_sum hq0 hq_lt1]
  have hborell : gaussianQuadrant ρ (∫ z, G_clamp z ∂γ) (∫ z, G_clamp z ∂γ) ≤
      gaussianNoiseStability ρ G_clamp :=
    gaussianQuadrant_le_gaussianNoiseStability hρ_gt_neg1.le hρ1.le hGc_cont.measurable hGc01
  have hquad_lip := abs_gaussianQuadrant_sub_le hρ_abs_lt1.le
    (∫ z, G z ∂γ) (∫ z, G z ∂γ) (∫ z, G_clamp z ∂γ) (∫ z, G_clamp z ∂γ)
  rw [hG_mean] at hquad_lip hmean_diff
  linarith [(abs_sub_le_iff.1 hquad_lip).1, (abs_sub_le_iff.1 hstab_diff).2,
    (abs_sub_le_iff.1 hstab_close).2]

end Cslib.BitString
