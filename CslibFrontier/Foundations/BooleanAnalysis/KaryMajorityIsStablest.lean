module


public import CslibFrontier.Foundations.Probability.Gaussian.Quadrant
public import CslibFrontier.Foundations.BooleanAnalysis.KaryBonami

import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.Gaussian.NoiseOperator
import CslibFrontier.Foundations.Probability.SmoothTests
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import CslibFrontier.Foundations.Probability.Gaussian.BorellOneDim

/-!
# `k`-ary Lindeberg Invariance Principle and Majority Is Stablest

Proves the third-order `k`-ary Lindeberg Invariance Principle for multilinear polynomials over
vector-valued orthonormal coordinate ensembles (`IsKaryEnsemble`), constructs an explicit `C³`
Hermite spline approximating `dist(t, [0, 1])²`, and combines it with Borell's Isoperimetric
Theorem
(`CslibFrontier.Foundations.Probability.Gaussian.gaussianNoiseStability_le_gaussianQuadrant`) to
prove the
`k`-ary Majority Is Stablest Theorem (`kary_majority_is_stablest`) along with the folded Long
Code convexity, permutation-equivariance, and influence-budget lemmas needed for the Unique Games
Long Code decoding and folded-function analysis.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.clip01`: clamping `t ↦ max 0 (min 1 t)` to `[0, 1]`.

## Main results

* `abs_integral_comp_karyPolyEval_sub_le_of_contDiff_three`: `C³` `k`-ary Lindeberg Invariance
  Principle.
* `CslibFrontier.Foundations.BooleanAnalysis.kary_majority_is_stablest`: `k`-ary Majority Is
  Stablest Theorem:
  for every `k ≥ 2`, `ρ ∈ (0, 1)`, and `η > 0`, there exist `d : ℕ` and `τ > 0` (independent of
  dimension `L`) such that every `f : (Fin L → Fin k) → [0, 1]` with all degree-`≤ d` influences
  at most `τ` satisfies `Stab_ρ[f] ≤ Λ_ρ(E[f], E[f]) + η`.
* `CslibFrontier.Foundations.BooleanAnalysis.karyMean_eq_inv_of_folded`,
  `CslibFrontier.Foundations.BooleanAnalysis.karyLowDegInfluence_avg_le`,
  `CslibFrontier.Foundations.BooleanAnalysis.karyLowDegInfluence_comp_perm`,
  `CslibFrontier.Foundations.BooleanAnalysis.sum_karyLowDegInfluence_le`: Long Code decoding
  toolkit.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open MeasureTheory ProbabilityTheory Finset Real Set Filter Topology
open CslibFrontier.Foundations.Probability.Gaussian
open scoped BigOperators ENNReal NNReal

/-! ### Clamping and explicit `C³` Hermite spline approximating `dist(t, [0, 1])²` -/

/-- Clamping onto `[0, 1]`. -/
def clip01 (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clip01_mem_Icc (t : ℝ) : clip01 t ∈ Set.Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_clip01 : Continuous clip01 :=
  continuous_const.max (continuous_const.min continuous_id)

private noncomputable def splineH2 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then u ^ 4 / 2 - u ^ 5 / 5 else u ^ 2 - u + 3 / 10

private noncomputable def splineH1 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 2 * u ^ 3 - u ^ 4 else 2 * u - 1

private noncomputable def splineH0 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 6 * u ^ 2 - 4 * u ^ 3 else 2

private noncomputable def splineH3 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 12 * u - 12 * u ^ 2 else 0

private theorem hasDerivAt_piecewise_zero_one {F G f1 f2 f3 g1 g2 g3 : ℝ → ℝ}
    (hF : ∀ u, F u = if u ≤ 0 then f1 u else if u ≤ 1 then f2 u else f3 u)
    (hG : ∀ u, G u = if u ≤ 0 then g1 u else if u ≤ 1 then g2 u else g3 u)
    (hf1 : ∀ u, HasDerivAt f1 (g1 u) u) (hf2 : ∀ u, HasDerivAt f2 (g2 u) u)
    (hf3 : ∀ u, HasDerivAt f3 (g3 u) u)
    (h0v : f1 0 = f2 0) (h0d : g1 0 = g2 0)
    (h1v : f2 1 = f3 1) (h1d : g2 1 = g3 1) (u : ℝ) :
    HasDerivAt F (G u) u := by
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · have hEq : F =ᶠ[𝓝 u] f1 := Filter.mem_of_superset (Iio_mem_nhds hu0) fun x hx => by
      have hx0 : x ≤ 0 := le_of_lt hx
      change F x = f1 x
      simp [hF x, hx0]
    have hGu : G u = g1 u := by simp [hG u, hu0.le]
    rw [hGu]
    exact (hf1 u).congr_of_eventuallyEq hEq
  · have hG0 : G 0 = g1 0 := by simp [hG 0]
    rw [hG0]
    have hL : HasDerivWithinAt F (g1 0) (Set.Iic 0) 0 :=
      (hf1 0).hasDerivWithinAt.congr (fun x hx => by simp [hF x, Set.mem_Iic.1 hx])
        (by simp [hF 0])
    have hR : HasDerivWithinAt F (g1 0) (Set.Ici 0) 0 := by
      rw [h0d]
      have hEq : F =ᶠ[𝓝[≥] (0 : ℝ)] f2 := by
        filter_upwards [Ico_mem_nhdsGE zero_lt_one] with x hx
        by_cases hx0 : x ≤ 0
        · have hx' : x = 0 := le_antisymm hx0 hx.1
          subst hx'; simp [hF 0, h0v]
        · simp [hF x, hx0, hx.2.le]
      exact (hf2 0).hasDerivWithinAt.congr_of_eventuallyEq hEq (by simp [hF 0, h0v])
    have hunion := hL.union hR
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hEq : F =ᶠ[𝓝 u] f2 :=
        Filter.mem_of_superset (Ioo_mem_nhds hu0 hu1) fun x hx => by
          change F x = f2 x
          simp [hF x, not_le.2 hx.1, hx.2.le]
      have hGu : G u = g2 u := by simp [hG u, not_le.2 hu0, hu1.le]
      rw [hGu]
      exact (hf2 u).congr_of_eventuallyEq hEq
    · have hG1 : G 1 = g2 1 := by simp [hG 1]
      rw [hG1]
      have hL : HasDerivWithinAt F (g2 1) (Set.Iic 1) 1 := by
        have hEq : F =ᶠ[𝓝[≤] (1 : ℝ)] f2 := by
          filter_upwards [Ioc_mem_nhdsLE zero_lt_one] with x hx
          simp [hF x, not_le.2 hx.1, hx.2]
        exact (hf2 1).hasDerivWithinAt.congr_of_eventuallyEq hEq (by simp [hF 1])
      have hR : HasDerivWithinAt F (g2 1) (Set.Ici 1) 1 := by
        rw [h1d]
        refine (hf3 1).hasDerivWithinAt.congr (fun x hx => ?_) (by simp [hF 1, h1v])
        have hx1 : 1 ≤ x := Set.mem_Ici.1 hx
        by_cases hle : x ≤ 1
        · have hx' : x = 1 := le_antisymm hle hx1
          subst hx'; simp [hF 1, h1v]
        · simp [hF x, show ¬ x ≤ 0 by linarith, hle]
      have hunion := hL.union hR
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      exact hunion
    · have hEq : F =ᶠ[𝓝 u] f3 := Filter.mem_of_superset (Ioi_mem_nhds hu1) fun x hx => by
        have hx1 : 1 < x := hx
        change F x = f3 x
        simp [hF x, show ¬ x ≤ 0 by linarith, not_le.2 hx1]
      have hGu : G u = g3 u := by simp [hG u, show ¬ u ≤ 0 by linarith, not_le.2 hu1]
      rw [hGu]
      exact (hf3 u).congr_of_eventuallyEq hEq

private theorem hasDerivAt_splineH2 (u : ℝ) : HasDerivAt splineH2 (splineH1 u) u := by
  refine hasDerivAt_piecewise_zero_one
    (f1 := fun _ => 0) (f2 := fun t => t ^ 4 / 2 - t ^ 5 / 5) (f3 := fun t => t ^ 2 - t + 3 / 10)
    (g1 := fun _ => 0) (g2 := fun t => 2 * t ^ 3 - t ^ 4) (g3 := fun t => 2 * t - 1)
    (fun _ => rfl) (fun _ => rfl) (fun x => hasDerivAt_const x 0)
    (fun x => by
      have h4 : HasDerivAt (fun t : ℝ => t ^ 4 / 2) (2 * x ^ 3) x := by
        convert ((hasDerivAt_pow 4 x).div_const 2) using 1; ring
      have h5 : HasDerivAt (fun t : ℝ => t ^ 5 / 5) (x ^ 4) x := by
        convert ((hasDerivAt_pow 5 x).div_const 5) using 1; ring
      exact h4.fun_sub h5)
    (fun x => by
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      simpa using (h2.fun_sub (hasDerivAt_id x)).add_const (3 / 10 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) u

private theorem hasDerivAt_splineH1 (u : ℝ) : HasDerivAt splineH1 (splineH0 u) u := by
  refine hasDerivAt_piecewise_zero_one
    (f1 := fun _ => 0) (f2 := fun t => 2 * t ^ 3 - t ^ 4) (f3 := fun t => 2 * t - 1)
    (g1 := fun _ => 0) (g2 := fun t => 6 * t ^ 2 - 4 * t ^ 3) (g3 := fun _ => 2)
    (fun _ => rfl) (fun _ => rfl) (fun x => hasDerivAt_const x 0)
    (fun x => by
      have h3 : HasDerivAt (fun t : ℝ => 2 * t ^ 3) (6 * x ^ 2) x := by
        convert ((hasDerivAt_pow 3 x).const_mul 2) using 1; ring
      have h4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
      exact h3.fun_sub h4)
    (fun x => by simpa using ((hasDerivAt_id x).const_mul 2).sub_const 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) u

private theorem hasDerivAt_splineH0 (u : ℝ) : HasDerivAt splineH0 (splineH3 u) u := by
  refine hasDerivAt_piecewise_zero_one
    (f1 := fun _ => 0) (f2 := fun t => 6 * t ^ 2 - 4 * t ^ 3) (f3 := fun _ => 2)
    (g1 := fun _ => 0) (g2 := fun t => 12 * t - 12 * t ^ 2) (g3 := fun _ => 0)
    (fun _ => rfl) (fun _ => rfl) (fun x => hasDerivAt_const x 0)
    (fun x => by
      have h2 : HasDerivAt (fun t : ℝ => 6 * t ^ 2) (12 * x) x := by
        convert ((hasDerivAt_pow 2 x).const_mul 6) using 1; ring
      have h3 : HasDerivAt (fun t : ℝ => 4 * t ^ 3) (12 * x ^ 2) x := by
        convert ((hasDerivAt_pow 3 x).const_mul 4) using 1; ring
      exact h2.fun_sub h3)
    (fun x => hasDerivAt_const x 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) u

private theorem continuous_splineH3 : Continuous splineH3 := by
  have hEq : splineH3 = fun u => 12 * clip01 u - 12 * clip01 u ^ 2 := by
    funext u
    unfold splineH3 clip01
    by_cases h0 : u ≤ 0
    · have hmin : min 1 u = u := min_eq_right (by linarith)
      simp [h0, hmin]
    · by_cases h1 : u ≤ 1
      · have hmax : max 0 u = u := max_eq_right (by linarith)
        simp [h0, h1, hmax]
      · have hmin : min 1 u = 1 := min_eq_left (by linarith)
        simp [h0, h1, hmin]
  rw [hEq]
  exact (continuous_const.mul continuous_clip01).sub
    (continuous_const.mul (continuous_clip01.pow 2))

private theorem abs_splineH3_le (u : ℝ) : |splineH3 u| ≤ 3 := by
  unfold splineH3
  split_ifs with h0 h1
  · norm_num
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (2 * u - 1)]
  · norm_num

private theorem contDiff_three_splineH2 : ContDiff ℝ 3 splineH2 := by
  have h1 : deriv splineH2 = splineH1 := funext fun u => (hasDerivAt_splineH2 u).deriv
  have h2 : deriv splineH1 = splineH0 := funext fun u => (hasDerivAt_splineH1 u).deriv
  have h3 : deriv splineH0 = splineH3 := funext fun u => (hasDerivAt_splineH0 u).deriv
  have hc0 : ContDiff ℝ (0 : WithTop ℕ∞) splineH3 := contDiff_zero.2 continuous_splineH3
  have hc1 : ContDiff ℝ (1 : WithTop ℕ∞) splineH0 := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨fun u => (hasDerivAt_splineH0 u).differentiableAt, fun h => by simp at h, h3 ▸ hc0⟩
  have hc2 : ContDiff ℝ (2 : WithTop ℕ∞) splineH1 := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨fun u => (hasDerivAt_splineH1 u).differentiableAt, fun h => by simp at h, h2 ▸ hc1⟩
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun u => (hasDerivAt_splineH2 u).differentiableAt, fun h => by simp at h, h1 ▸ hc2⟩

private theorem splineH2_bounds (u : ℝ) :
    0 ≤ splineH2 u ∧ (0 ≤ u → splineH2 u ≤ u ^ 2) ∧ (0 ≤ u → u ^ 2 - splineH2 u ≤ u) := by
  unfold splineH2
  split_ifs with h0 h1
  · refine ⟨le_rfl, fun hu => by nlinarith, fun hu => by nlinarith⟩
  · have hu0 : 0 ≤ u := by linarith
    have hu4 : 0 ≤ u ^ 4 := pow_nonneg hu0 4
    have hu5 : u ^ 5 ≤ u ^ 4 := by nlinarith [pow_nonneg hu0 4]
    have hu42 : u ^ 4 ≤ u ^ 2 := by
      calc u ^ 4 = u ^ 2 * u ^ 2 := by ring
        _ ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg u)
        _ = u ^ 2 := mul_one _
    refine ⟨by linarith, fun _ => by nlinarith, fun _ => by nlinarith⟩
  · refine ⟨by nlinarith, fun _ => by nlinarith, fun _ => by nlinarith⟩

/-- Smooth `C³` approximation of `dist(t, [0, 1])²` at scale `δ > 0`. -/
private noncomputable def smoothDistSq (δ t : ℝ) : ℝ :=
  δ ^ 2 * splineH2 (-t / δ) + δ ^ 2 * splineH2 ((t - 1) / δ)

private theorem contDiff_three_smoothDistSq (δ : ℝ) : ContDiff ℝ 3 (smoothDistSq δ) := by
  unfold smoothDistSq
  have hL : ContDiff ℝ 3 (fun t : ℝ => -t / δ) := (contDiff_id.neg).div_const δ
  have hR : ContDiff ℝ 3 (fun t : ℝ => (t - 1) / δ) := (contDiff_id.sub contDiff_const).div_const δ
  exact (contDiff_const.mul (contDiff_three_splineH2.comp hL)).add
    (contDiff_const.mul (contDiff_three_splineH2.comp hR))

private theorem abs_iteratedDeriv_three_smoothDistSq_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |iteratedDeriv 3 (smoothDistSq δ) t| ≤ 6 / δ := by
  have hdL : ∀ x : ℝ, HasDerivAt (fun s : ℝ => -s / δ) (-(δ⁻¹)) x := fun x => by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).neg.div_const δ
  have hdR : ∀ x : ℝ, HasDerivAt (fun s : ℝ => (s - 1) / δ) (δ⁻¹) x := fun x => by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const 1).div_const δ
  have h1 : deriv (smoothDistSq δ) =
      fun x => -(δ * splineH1 (-x / δ)) + δ * splineH1 ((x - 1) / δ) := by
    funext x
    have hL1 : HasDerivAt (fun s => δ ^ 2 * splineH2 (-s / δ)) (-(δ * splineH1 (-x / δ))) x := by
      have h := ((hasDerivAt_splineH2 (-x / δ)).comp x (hdL x)).const_mul (δ ^ 2)
      refine h.congr_deriv ?_
      field_simp [hδ.ne']
    have hR1 : HasDerivAt (fun s => δ ^ 2 * splineH2 ((s - 1) / δ))
        (δ * splineH1 ((x - 1) / δ)) x := by
      have h := ((hasDerivAt_splineH2 ((x - 1) / δ)).comp x (hdR x)).const_mul (δ ^ 2)
      refine h.congr_deriv ?_
      field_simp [hδ.ne']
    exact (hL1.add hR1).deriv
  have h2 : deriv (deriv (smoothDistSq δ)) =
      fun x => splineH0 (-x / δ) + splineH0 ((x - 1) / δ) := by
    rw [h1]; funext x
    have hL2 : HasDerivAt (fun s => -(δ * splineH1 (-s / δ))) (splineH0 (-x / δ)) x := by
      have h := (((hasDerivAt_splineH1 (-x / δ)).comp x (hdL x)).const_mul δ).neg
      refine h.congr_deriv ?_
      field_simp [hδ.ne']
    have hR2 : HasDerivAt (fun s => δ * splineH1 ((s - 1) / δ)) (splineH0 ((x - 1) / δ)) x := by
      have h := ((hasDerivAt_splineH1 ((x - 1) / δ)).comp x (hdR x)).const_mul δ
      refine h.congr_deriv ?_
      field_simp [hδ.ne']
    exact (hL2.add hR2).deriv
  have h3 : iteratedDeriv 3 (smoothDistSq δ) t =
      -(δ⁻¹) * splineH3 (-t / δ) + δ⁻¹ * splineH3 ((t - 1) / δ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h2]
    have hL3 : HasDerivAt (fun s => splineH0 (-s / δ)) (-(δ⁻¹) * splineH3 (-t / δ)) t := by
      have h := (hasDerivAt_splineH0 (-t / δ)).comp t (hdL t)
      exact h.congr_deriv (by ring)
    have hR3 : HasDerivAt (fun s => splineH0 ((s - 1) / δ)) (δ⁻¹ * splineH3 ((t - 1) / δ)) t := by
      have h := (hasDerivAt_splineH0 ((t - 1) / δ)).comp t (hdR t)
      exact h.congr_deriv (by ring)
    exact (hL3.add hR3).deriv
  rw [h3]
  calc |-(δ⁻¹) * splineH3 (-t / δ) + δ⁻¹ * splineH3 ((t - 1) / δ)|
      ≤ |-(δ⁻¹) * splineH3 (-t / δ)| + |δ⁻¹ * splineH3 ((t - 1) / δ)| := abs_add_le _ _
    _ = δ⁻¹ * |splineH3 (-t / δ)| + δ⁻¹ * |splineH3 ((t - 1) / δ)| := by
        rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 hδ), abs_mul, abs_of_pos (inv_pos.2 hδ)]
    _ ≤ δ⁻¹ * 3 + δ⁻¹ * 3 := add_le_add
        (mul_le_mul_of_nonneg_left (abs_splineH3_le _) (inv_pos.2 hδ).le)
        (mul_le_mul_of_nonneg_left (abs_splineH3_le _) (inv_pos.2 hδ).le)
    _ = 6 / δ := by ring

private theorem smoothDistSq_bounds {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 ≤ smoothDistSq δ t ∧
    smoothDistSq δ t ≤ (t - clip01 t) ^ 2 ∧
    (t - clip01 t) ^ 2 ≤ smoothDistSq δ t + δ * |t| := by
  unfold smoothDistSq clip01
  by_cases ht0 : t ≤ 0
  · have hclip : max 0 (min 1 t) = 0 := by rw [min_eq_right (by linarith), max_eq_left ht0]
    have hR0 : splineH2 ((t - 1) / δ) = 0 := by
      simp [splineH2, div_nonpos_of_nonpos_of_nonneg (by linarith : t - 1 ≤ 0) hδ.le]
    have hu : 0 ≤ -t / δ := div_nonneg (by linarith) hδ.le
    obtain ⟨hb0, hb1, hb2⟩ := splineH2_bounds (-t / δ)
    rw [hclip, sub_zero, hR0, mul_zero, add_zero, abs_of_nonpos ht0]
    refine ⟨mul_nonneg (sq_nonneg _) hb0, ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left (hb1 hu) (sq_nonneg δ)
      have hsq : δ ^ 2 * (-t / δ) ^ 2 = t ^ 2 := by field_simp [hδ.ne']
      linarith
    · have h2 := mul_le_mul_of_nonneg_left (hb2 hu) (sq_nonneg δ)
      have hsq : δ ^ 2 * (-t / δ) ^ 2 = t ^ 2 := by field_simp [hδ.ne']
      have hlin : δ ^ 2 * (-t / δ) = δ * -t := by field_simp [hδ.ne']
      linarith
  · by_cases ht1 : t ≤ 1
    · have hclip : max 0 (min 1 t) = t := by
        rw [min_eq_right ht1, max_eq_right (by linarith)]
      have hL0 : splineH2 (-t / δ) = 0 := by
        simp [splineH2, div_nonpos_of_nonpos_of_nonneg (by linarith : -t ≤ 0) hδ.le]
      have hR0 : splineH2 ((t - 1) / δ) = 0 := by
        simp [splineH2, div_nonpos_of_nonpos_of_nonneg (by linarith : t - 1 ≤ 0) hδ.le]
      rw [hclip, sub_self, zero_pow two_ne_zero, hL0, hR0]
      refine ⟨by norm_num, by norm_num, by positivity⟩
    · have hclip : max 0 (min 1 t) = 1 := by
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      have hL0 : splineH2 (-t / δ) = 0 := by
        simp [splineH2, div_nonpos_of_nonpos_of_nonneg (by linarith : -t ≤ 0) hδ.le]
      have hu : 0 ≤ (t - 1) / δ := div_nonneg (by linarith) hδ.le
      obtain ⟨hb0, hb1, hb2⟩ := splineH2_bounds ((t - 1) / δ)
      rw [hclip, hL0, mul_zero, zero_add, abs_of_pos (by linarith : 0 < t)]
      refine ⟨mul_nonneg (sq_nonneg _) hb0, ?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left (hb1 hu) (sq_nonneg δ)
        have hsq : δ ^ 2 * ((t - 1) / δ) ^ 2 = (t - 1) ^ 2 := by field_simp [hδ.ne']
        linarith
      · have h2 := mul_le_mul_of_nonneg_left (hb2 hu) (sq_nonneg δ)
        have hsq : δ ^ 2 * ((t - 1) / δ) ^ 2 = (t - 1) ^ 2 := by field_simp [hδ.ne']
        have hlin : δ ^ 2 * ((t - 1) / δ) = δ * (t - 1) := by field_simp [hδ.ne']
        nlinarith

/-! ### `C³` `k`-ary Lindeberg Invariance Principle -/

/-- One-coordinate `C³` replacement step for `IsKaryEnsemble m C`. -/
private theorem abs_integral_lin_sub_le_of_contDiff_three {m : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    {μ ν : Measure (Fin m → ℝ)} (hμ : IsKaryEnsemble m C μ) (hν : IsKaryEnsemble m C ν)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) {M : ℝ} (hM : ∀ y, |iteratedDeriv 3 ψ y| ≤ M)
    (a : ℝ) (w : Fin m → ℝ) :
    |∫ v, ψ (a + ∑ r : Fin m, w r * v r) ∂ν - ∫ v, ψ (a + ∑ r : Fin m, w r * v r) ∂μ| ≤
      M * √C / 3 * (∑ r : Fin m, w r ^ 2) ^ ((3 : ℝ) / 2) := by
  have := hμ.isProb
  have := hν.isProb
  let S : (Fin m → ℝ) → ℝ := fun v => ∑ r : Fin m, w r * v r
  have hS_cont : Continuous S := by
    unfold S
    suffices ∀ s : Finset (Fin m), Continuous (fun v : Fin m → ℝ => ∑ r ∈ s, w r * v r) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert r s hr ih =>
      have hEq : (fun v : Fin m → ℝ => ∑ r' ∈ insert r s, w r' * v r') =
          fun v => w r * v r + ∑ r' ∈ s, w r' * v r' := by
        funext v; exact Finset.sum_insert hr
      rw [hEq]
      exact (continuous_const.mul (continuous_apply r)).add ih
  have hS_meas : Measurable S := hS_cont.measurable
  let μS := μ.map S
  let νS := ν.map S
  have : IsProbabilityMeasure μS := isProbabilityMeasure_map_of_aemeasurable hS_meas.aemeasurable
  have : IsProbabilityMeasure νS := isProbabilityMeasure_map_of_aemeasurable hS_meas.aemeasurable
  have hmem_map : ∀ {P : Measure (Fin m → ℝ)}, IsKaryEnsemble m C P →
      MemLp id 4 (P.map S) ∧
      (∫ s, s ∂P.map S = 0) ∧
      (∫ s, s ^ 2 ∂P.map S = ∑ r, w r ^ 2) ∧
      (∫ s, |s| ^ 3 ∂P.map S ≤ √C * (∑ r, w r ^ 2) ^ ((3 : ℝ) / 2)) := by
    intro P hP
    have := hP.isProb
    have : IsProbabilityMeasure (P.map S) :=
      isProbabilityMeasure_map_of_aemeasurable hS_meas.aemeasurable
    have hmem4 : MemLp id 4 (P.map S) :=
      (memLp_map_measure_iff (continuous_id.aestronglyMeasurable) hS_meas.aemeasurable).2
        (hP.memLp_lin w)
    have h1 : ∫ s, s ∂P.map S = 0 := by
      have h : ∫ s : ℝ, s ∂P.map S = ∫ v, S v ∂P :=
        integral_map hS_meas.aemeasurable continuous_id.aestronglyMeasurable
      rw [h]; exact hP.integral_lin w
    have h2 : ∫ s, s ^ 2 ∂P.map S = ∑ r, w r ^ 2 := by
      have h : ∫ s : ℝ, s ^ 2 ∂P.map S = ∫ v, S v ^ 2 ∂P :=
        integral_map hS_meas.aemeasurable (continuous_pow 2).aestronglyMeasurable
      rw [h]; exact hP.integral_lin_sq w
    have h4 : ∫ s, s ^ 4 ∂P.map S ≤ C * (∑ r, w r ^ 2) ^ 2 := by
      have h : ∫ s : ℝ, s ^ 4 ∂P.map S = ∫ v, S v ^ 4 ∂P :=
        integral_map hS_meas.aemeasurable (continuous_pow 4).aestronglyMeasurable
      rw [h]; exact hP.integral_lin_pow_four_le w
    have h3 : ∫ s, |s| ^ 3 ∂P.map S ≤ √C * (∑ r, w r ^ 2) ^ ((3 : ℝ) / 2) := by
      have hcs := sq_integral_abs_pow_three_le hmem4
      rw [h2] at hcs
      have hW0 : 0 ≤ ∑ r : Fin m, w r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h3_nn : 0 ≤ ∫ s, |s| ^ 3 ∂P.map S := integral_nonneg fun _ => by positivity
      have hR_nn : 0 ≤ √C * (∑ r : Fin m, w r ^ 2) ^ ((3 : ℝ) / 2) := by positivity
      refine (pow_le_pow_iff_left₀ h3_nn hR_nn two_ne_zero).1 ?_
      have hRsq : (√C * (∑ r : Fin m, w r ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 =
          C * (∑ r : Fin m, w r ^ 2) ^ 3 := by
        rw [mul_pow, Real.sq_sqrt hC0, ← Real.rpow_natCast, ← Real.rpow_mul hW0]
        norm_num
      rw [hRsq]
      calc (∫ s, |s| ^ 3 ∂P.map S) ^ 2
          ≤ (∑ r, w r ^ 2) * ∫ s, s ^ 4 ∂P.map S := hcs
        _ ≤ (∑ r, w r ^ 2) * (C * (∑ r, w r ^ 2) ^ 2) := mul_le_mul_of_nonneg_left h4 hW0
        _ = C * (∑ r, w r ^ 2) ^ 3 := by ring
    exact ⟨hmem4, h1, h2, h3⟩
  obtain ⟨hμ4, hμ1, hμ2, hμ3⟩ := hmem_map hμ
  obtain ⟨hν4, hν1, hν2, hν3⟩ := hmem_map hν
  have hstep := abs_integral_sub_integral_le_of_moments (μ := νS) (ν := μS) (n := 2)
    (by exact_mod_cast hν4.mono_exponent (show (3 : ℝ≥0∞) ≤ 4 by norm_num))
    (by exact_mod_cast hμ4.mono_exponent (show (3 : ℝ≥0∞) ≤ 4 by norm_num))
    (fun j hj => by
      interval_cases j
      · simp
      · simpa using hν1.trans hμ1.symm
      · rw [hν2, hμ2])
    hψ hM a 1
  have hcont_ψa : Continuous (fun s : ℝ => ψ (a + s)) :=
    hψ.continuous.comp (continuous_const.add continuous_id)
  have hrew_ν : ∫ s, ψ (a + s * 1) ∂νS = ∫ v, ψ (a + S v) ∂ν := by
    simp only [mul_one]
    exact integral_map hS_meas.aemeasurable hcont_ψa.aestronglyMeasurable
  have hrew_μ : ∫ s, ψ (a + s * 1) ∂μS = ∫ v, ψ (a + S v) ∂μ := by
    simp only [mul_one]
    exact integral_map hS_meas.aemeasurable hcont_ψa.aestronglyMeasurable
  rw [hrew_ν, hrew_μ] at hstep
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hfac : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac, abs_one, one_pow, mul_one] at hstep
  calc |∫ v, ψ (a + S v) ∂ν - ∫ v, ψ (a + S v) ∂μ|
      ≤ M / 6 * ((∫ s, |s| ^ 3 ∂νS) + ∫ s, |s| ^ 3 ∂μS) := hstep
    _ ≤ M / 6 * (√C * (∑ r, w r ^ 2) ^ ((3 : ℝ) / 2) +
          √C * (∑ r, w r ^ 2) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hν3 hμ3) (by positivity)
    _ = M * √C / 3 * (∑ r, w r ^ 2) ^ ((3 : ℝ) / 2) := by ring

/-- **`C³` `k`-ary Lindeberg Invariance Principle**: if `μ, ν` are products of `C`-hypercontractive
orthonormal ensembles (`IsKaryEnsemble m C`) and `Q` has degree at most `d`, then for every `C³`
test function `ψ` with `|ψ'''| ≤ M`,
`|E_μ[ψ(Q)] - E_ν[ψ(Q)]| ≤ M √C / 3 · √(max(16, 3C)^(d-1)) · ∑_t Inf_t[Q]^(3/2)`. -/
theorem abs_integral_comp_karyPolyEval_sub_le_of_contDiff_three {L m : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (μ ν : Fin L → Measure (Fin m → ℝ))
    (hμ : ∀ i, IsKaryEnsemble m C (μ i)) (hν : ∀ i, IsKaryEnsemble m C (ν i))
    {d : ℕ} {c : (Fin L → Option (Fin m)) → ℝ} (hc : ∀ α, d < karyDeg α → c α = 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) {M : ℝ} (hM : ∀ y, |iteratedDeriv 3 ψ y| ≤ M) :
    |∫ z, ψ (karyPolyEval c z) ∂Measure.pi μ - ∫ z, ψ (karyPolyEval c z) ∂Measure.pi ν| ≤
      M * √C / 3 * √((max 16 (3 * C)) ^ (d - 1)) *
        ∑ t : Fin L, karyInfluence c t ^ ((3 : ℝ) / 2) := by
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).isProb
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => (hν i).isProb
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hpw : ∀ (s : Finset (Fin L)) (i : Fin L), IsKaryEnsemble m C (s.piecewise ν μ i) :=
    fun s i => by
      by_cases hi : i ∈ s
      · rw [Finset.piecewise_eq_of_mem _ _ _ hi]; exact hν i
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]; exact hμ i
  have hint : ∀ s : Finset (Fin L),
      Integrable (fun z => ψ (karyPolyEval c z)) (Measure.pi (s.piecewise ν μ)) := fun s => by
    have := isProbabilityMeasure_piecewise μ ν s
    exact integrable_comp_of_memLp (n := 2) hψ hM
      ((memLp_karyPolyEval _ (hpw s) c).mono_exponent (by norm_num))
  rw [Finset.mul_sum]
  refine abs_integral_pi_sub_le_sum μ ν _ fun s t ht => ?_
  have := isProbabilityMeasure_piecewise μ ν s
  rw [integral_pi_piecewise_insert_sub μ ν ht hint]
  let P := Measure.pi (s.piecewise ν μ)
  let W : (Fin L → Fin m → ℝ) → ℝ := fun z =>
    ∑ r : Fin m, karyPolyEval (karyDerivCoeff c t r) z ^ 2
  have hW_nn : ∀ z, 0 ≤ W z := fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW_cont : Continuous W := by
    unfold W
    suffices ∀ u : Finset (Fin m),
        Continuous (fun z => ∑ r ∈ u, karyPolyEval (karyDerivCoeff c t r) z ^ 2) from
      this Finset.univ
    intro u
    induction u using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert r u hr ih =>
      have hEq : (fun z => ∑ r' ∈ insert r u, karyPolyEval (karyDerivCoeff c t r') z ^ 2) =
          fun z => karyPolyEval (karyDerivCoeff c t r) z ^ 2 +
            ∑ r' ∈ u, karyPolyEval (karyDerivCoeff c t r') z ^ 2 := by
        funext z; exact Finset.sum_insert hr
      rw [hEq]; exact ((continuous_karyPolyEval _).pow 2).add ih
  have hW1 : Integrable W P :=
    integrable_finsetSum _ fun r _ => integrable_karyPolyEval_pow _ (hpw s) _ (j := 2) (by norm_num)
  have hW2 : Integrable (fun z => W z ^ 2) P := by
    have hD4 : ∀ r, Integrable (fun z => karyPolyEval (karyDerivCoeff c t r) z ^ 4) P :=
      fun r => integrable_karyPolyEval_pow _ (hpw s) _ le_rfl
    have hpair : ∀ r₁ r₂ : Fin m, Integrable (fun z =>
        karyPolyEval (karyDerivCoeff c t r₁) z ^ 2 *
          karyPolyEval (karyDerivCoeff c t r₂) z ^ 2) P := fun r₁ r₂ =>
      (((hD4 r₁).add (hD4 r₂)).div_const 2).mono'
        ((((continuous_karyPolyEval _).pow 2).mul
          ((continuous_karyPolyEval _).pow 2)).aestronglyMeasurable)
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
          nlinarith [sq_nonneg (karyPolyEval (karyDerivCoeff c t r₁) z ^ 2 -
            karyPolyEval (karyDerivCoeff c t r₂) z ^ 2)])
    have hexp : (fun z => W z ^ 2) = fun z => ∑ r₁ : Fin m, ∑ r₂ : Fin m,
        karyPolyEval (karyDerivCoeff c t r₁) z ^ 2 *
          karyPolyEval (karyDerivCoeff c t r₂) z ^ 2 := by
      funext z; simp only [W, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    rw [hexp]
    exact integrable_finsetSum _ fun r₁ _ => integrable_finsetSum _ fun r₂ _ => hpair r₁ r₂
  have hW32 : Integrable (fun z => W z ^ ((3 : ℝ) / 2)) P := by
    refine ((hW1.add hW2).div_const 2).mono'
      ((hW_cont.rpow_const (fun _ => Or.inr (by norm_num))).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    have hw : 0 ≤ W z := hW_nn z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hw _), Pi.add_apply]
    have hrew : W z ^ ((3 : ℝ) / 2) = √(W z) * W z := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' hw (by norm_num)]; norm_num
    rw [hrew]
    nlinarith [sq_nonneg (√(W z) - W z), Real.sq_sqrt hw]
  have hpt : ∀ z : Fin L → Fin m → ℝ,
      |∫ v, ψ (karyPolyEval c (Function.update z t v)) ∂ν t -
        ∫ v, ψ (karyPolyEval c (Function.update z t v)) ∂μ t| ≤
      M * √C / 3 * W z ^ ((3 : ℝ) / 2) := fun z => by
    have hrew : ∀ v : Fin m → ℝ, karyPolyEval c (Function.update z t v) =
        karyPolyEval (karyExpectCoeff c t) z +
          ∑ r : Fin m, karyPolyEval (karyDerivCoeff c t r) z * v r := fun v => by
      rw [karyPolyEval_update c t z v]
      congr 1; exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    simp_rw [hrew]
    exact abs_integral_lin_sub_le_of_contDiff_three hC0 (hμ t) (hν t) hψ hM _ _
  have hEW : ∫ z, W z ∂P = karyInfluence c t := by
    rw [integral_finsetSum _ fun r _ =>
        integrable_karyPolyEval_pow _ (hpw s) _ (j := 2) (by norm_num),
      karyInfluence_eq_sum_deriv]
    exact Finset.sum_congr rfl fun r _ => integral_karyPolyEval_sq _ (hpw s) _
  have hEW2 := integral_sum_karyDeriv_sq_sq_le _ hC0 (hpw s) hc t
  have hEW32 : ∫ z, W z ^ ((3 : ℝ) / 2) ∂P ≤
      √((max 16 (3 * C)) ^ (d - 1)) * karyInfluence c t ^ ((3 : ℝ) / 2) := by
    have hI0 : 0 ≤ karyInfluence c t := karyInfluence_nonneg c t
    have hL0 : 0 ≤ ∫ z, W z ^ ((3 : ℝ) / 2) ∂P :=
      integral_nonneg fun z => Real.rpow_nonneg (hW_nn z) _
    have hR0 : 0 ≤ √((max 16 (3 * C)) ^ (d - 1)) * karyInfluence c t ^ ((3 : ℝ) / 2) := by
      positivity
    refine (pow_le_pow_iff_left₀ hL0 hR0 two_ne_zero).1 ?_
    have hcs := sq_integral_mul_le (P := P) (f := fun z => √(W z)) (g := W)
      (hW1.congr (ae_of_all _ fun z => (Real.sq_sqrt (hW_nn z)).symm)) hW2
      (hW32.congr (ae_of_all _ fun z => by
        dsimp only
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' (hW_nn z) (by norm_num)]; norm_num))
    have hmul : ∫ z, √(W z) * W z ∂P = ∫ z, W z ^ ((3 : ℝ) / 2) ∂P :=
      integral_congr_ae (ae_of_all _ fun z => by
        dsimp only
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' (hW_nn z) (by norm_num)]; norm_num)
    have hsq_eq : ∫ z, √(W z) ^ 2 ∂P = ∫ z, W z ∂P :=
      integral_congr_ae (ae_of_all _ fun z => Real.sq_sqrt (hW_nn z))
    rw [hmul, hsq_eq, hEW] at hcs
    have hRsq : (√((max 16 (3 * C)) ^ (d - 1)) * karyInfluence c t ^ ((3 : ℝ) / 2)) ^ 2 =
        (max 16 (3 * C)) ^ (d - 1) * karyInfluence c t ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast (karyInfluence c t ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hI0]
      norm_num
    rw [hRsq]
    calc (∫ z, W z ^ ((3 : ℝ) / 2) ∂P) ^ 2
        ≤ karyInfluence c t * ∫ z, W z ^ 2 ∂P := hcs
      _ ≤ karyInfluence c t * ((max 16 (3 * C)) ^ (d - 1) * karyInfluence c t ^ 2) :=
          mul_le_mul_of_nonneg_left hEW2 hI0
      _ = (max 16 (3 * C)) ^ (d - 1) * karyInfluence c t ^ 3 := by ring
  calc |∫ z, (∫ v, ψ (karyPolyEval c (Function.update z t v)) ∂ν t -
          ∫ v, ψ (karyPolyEval c (Function.update z t v)) ∂μ t) ∂P|
      ≤ ∫ z, |∫ v, ψ (karyPolyEval c (Function.update z t v)) ∂ν t -
          ∫ v, ψ (karyPolyEval c (Function.update z t v)) ∂μ t| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ z, (M * √C / 3 * W z ^ ((3 : ℝ) / 2)) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (hW32.const_mul _) (ae_of_all _ hpt)
    _ = M * √C / 3 * ∫ z, W z ^ ((3 : ℝ) / 2) ∂P := integral_const_mul _ _
    _ ≤ M * √C / 3 * (√((max 16 (3 * C)) ^ (d - 1)) * karyInfluence c t ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hEW32 (by positivity)
    _ = _ := by ring

/-! ### Flattening `Fin L → Fin m → ℝ` to `Fin L × Fin m → ℝ` and Gaussian noise stability -/

private def eFlat (L m : ℕ) : (Fin L → Fin m → ℝ) ≃ᵐ (Fin L × Fin m → ℝ) where
  toFun z p := z p.1 p.2
  invFun w i r := w (i, r)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    (continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)).measurable
  measurable_invFun :=
    (continuous_pi fun i => continuous_pi fun r => continuous_apply (i, r)).measurable

private theorem measurePreserving_eFlat (L m : ℕ) :
    MeasurePreserving (eFlat L m)
      (Measure.pi fun _ : Fin L => gaussCoordMeasure m)
      (Measure.pi fun _ : Fin L × Fin m => gaussianReal 0 1) where
  measurable := (eFlat L m).measurable
  map_eq := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (eFlat L m).measurable (MeasurableSet.univ_pi hs)]
    have hpre : (eFlat L m) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : Fin L => Set.univ.pi (fun r : Fin m => s (i, r))) := by
      ext z; simp [eFlat]
    rw [hpre, Measure.pi_pi]
    have hinner : ∀ i : Fin L, gaussCoordMeasure m (Set.univ.pi fun r : Fin m => s (i, r)) =
        ∏ r : Fin m, gaussianReal 0 1 (s (i, r)) := fun i => by
      rw [gaussCoordMeasure_eq_pi]
      exact Measure.pi_pi _ _
    simp_rw [hinner]
    exact (Fintype.prod_prod_type (fun p : Fin L × Fin m => gaussianReal 0 1 (s p))).symm

private def karyFlatSupp {L m : ℕ} (α : Fin L → Option (Fin m)) : Finset (Fin L × Fin m) :=
  Finset.univ.filter fun p => α p.1 = some p.2

private theorem card_karyFlatSupp {L m : ℕ} (α : Fin L → Option (Fin m)) :
    (karyFlatSupp α).card = karyDeg α := by
  rw [karyDeg_eq_card, karySupp_eq_filter]
  unfold karyFlatSupp
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    have h := (Finset.mem_filter.1 hp).2
    simp [h]
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_filter.1 hp₁).2
    have h2 := (Finset.mem_filter.1 hp₂).2
    ext
    · exact congrArg Fin.val heq
    · rw [heq] at h1; rw [h1] at h2; exact congrArg Fin.val (Option.some.inj h2)
  · intro i hi
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hi).2
    exact ⟨(i, r), Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, rfl⟩

private theorem karyPolyEval_eq_flat {L m : ℕ} (c : (Fin L → Option (Fin m)) → ℝ)
    (w : Fin L × Fin m → ℝ) :
    karyPolyEval c ((eFlat L m).symm w) =
      ∑ α : Fin L → Option (Fin m), c α * ∏ p ∈ karyFlatSupp α, w p := by
  rw [karyPolyEval_eq_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  change (∏ i : Fin L, match α i with | none => (1 : ℝ) | some r => w (i, r)) = _
  have hsupp : (∏ i : Fin L, match α i with | none => (1 : ℝ) | some r => w (i, r)) =
      ∏ i ∈ karySupp α, match α i with | none => (1 : ℝ) | some r => w (i, r) := by
    rw [← Finset.prod_subset (Finset.subset_univ (karySupp α))]
    intro i _ hi
    have hnone : α i = none := by
      cases h : α i with
      | none => rfl
      | some r => exfalso; exact hi (by simp [mem_karySupp, h])
    simp [hnone]
  rw [hsupp]
  refine (Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_).symm
  · intro p hp; simp [mem_karySupp, (Finset.mem_filter.1 hp).2]
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_filter.1 hp₁).2
    have h2 := (Finset.mem_filter.1 hp₂).2
    ext
    · exact congrArg Fin.val heq
    · rw [heq] at h1; rw [h1] at h2; exact congrArg Fin.val (Option.some.inj h2)
  · intro i hi
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hi).2
    exact ⟨(i, r), Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, rfl⟩
  · intro p hp
    have h := (Finset.mem_filter.1 hp).2
    simp [h]

private theorem gaussianNoiseStability_karyPolyEval {L m : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (c : (Fin L → Option (Fin m)) → ℝ) :
    gaussianNoiseStability ρ (karyPolyEval c ∘ (eFlat L m).symm) =
      ∑ α : Fin L → Option (Fin m), ρ ^ karyDeg α * c α ^ 2 := by
  let γ := Measure.pi fun _ : Fin L × Fin m => gaussianReal 0 1
  let gG := Measure.pi fun _ : Fin L => gaussCoordMeasure m
  have hmp := measurePreserving_eFlat L m
  have hmem2 : MemLp (karyPolyEval c ∘ (eFlat L m).symm) 2 γ := by
    have hmemG : MemLp (karyPolyEval c) 2 gG :=
      (memLp_karyPolyEval _ (fun _ => gaussCoordMeasure_isKaryEnsemble m) c).mono_exponent
        (by norm_num)
    exact hmemG.comp_measurePreserving hmp.symm
  rw [gaussianNoiseStability_eq_integral_mul_gaussianNoiseOp hρ hmem2]
  have hU : ∀ w : Fin L × Fin m → ℝ,
      gaussianNoiseOp ρ (karyPolyEval c ∘ (eFlat L m).symm) w =
        karyPolyEval (fun α => ρ ^ karyDeg α * c α) ((eFlat L m).symm w) := fun w => by
    have hfun : karyPolyEval c ∘ (eFlat L m).symm =
        fun u => ∑ α : Fin L → Option (Fin m), c α * ∏ p ∈ karyFlatSupp α, u p :=
      funext (karyPolyEval_eq_flat c)
    rw [hfun, gaussianNoiseOp_sum_mul_prod, karyPolyEval_eq_flat]
    refine Finset.sum_congr rfl fun α _ => by rw [card_karyFlatSupp]; ring
  simp_rw [hU]
  rw [← hmp.integral_comp']
  change ∫ z, karyPolyEval c z * karyPolyEval (fun α => ρ ^ karyDeg α * c α) z ∂gG = _
  -- Polarization from Parseval `integral_karyPolyEval_sq`!
  have hpol : ∀ c₁ c₂ : (Fin L → Option (Fin m)) → ℝ,
      ∫ z, karyPolyEval c₁ z * karyPolyEval c₂ z ∂gG =
        ∑ α : Fin L → Option (Fin m), c₁ α * c₂ α := fun c₁ c₂ => by
    have hens := fun _ : Fin L => gaussCoordMeasure_isKaryEnsemble m
    have hadd : ∀ z, karyPolyEval (fun α => c₁ α + c₂ α) z =
        karyPolyEval c₁ z + karyPolyEval c₂ z := fun z => by
      simp only [karyPolyEval_eq_sum]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by ring
    have hsub : ∀ z, karyPolyEval (fun α => c₁ α - c₂ α) z =
        karyPolyEval c₁ z - karyPolyEval c₂ z := fun z => by
      simp only [karyPolyEval_eq_sum]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun α _ => by ring
    have h1 := integral_karyPolyEval_sq _ hens (fun α => c₁ α + c₂ α)
    have h2 := integral_karyPolyEval_sq _ hens (fun α => c₁ α - c₂ α)
    have hint1 : Integrable (fun z => karyPolyEval (fun α => c₁ α + c₂ α) z ^ 2) gG :=
      integrable_karyPolyEval_pow _ hens _ (j := 2) (by norm_num)
    have hint2 : Integrable (fun z => karyPolyEval (fun α => c₁ α - c₂ α) z ^ 2) gG :=
      integrable_karyPolyEval_pow _ hens _ (j := 2) (by norm_num)
    have hdiff := congrArg (fun x => x / 4) (congrArg₂ (· - ·) h1 h2)
    rw [← integral_sub hint1 hint2, ← integral_div] at hdiff
    have hpt_l : ∀ z, (karyPolyEval (fun α => c₁ α + c₂ α) z ^ 2 -
        karyPolyEval (fun α => c₁ α - c₂ α) z ^ 2) / 4 =
        karyPolyEval c₁ z * karyPolyEval c₂ z := fun z => by rw [hadd, hsub]; ring
    have hpt_r : (∑ α, (c₁ α + c₂ α) ^ 2 - ∑ α, (c₁ α - c₂ α) ^ 2) / 4 =
        ∑ α, c₁ α * c₂ α := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [integral_congr_ae (ae_of_all _ hpt_l), hpt_r] at hdiff
    exact hdiff
  rw [hpol]
  exact Finset.sum_congr rfl fun α _ => by ring

/-! ### `k`-ary Majority Is Stablest Theorem -/

private theorem abs_sub_clip01_le {t y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    |t - clip01 t| ≤ |t - y| := by
  unfold clip01
  rcases le_total t 0 with h0 | h0
  · rw [min_eq_right (by linarith), max_eq_left h0, sub_zero, abs_of_nonpos h0,
      abs_of_nonpos (by linarith [hy.1])]; linarith [hy.1]
  · rcases le_total t 1 with h1 | h1
    · rw [min_eq_right h1, max_eq_right h0, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left h1, max_eq_right zero_le_one, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith [hy.2])]; linarith [hy.2]

private theorem kary_majority_disc_smoothDistSq_le {L k d : ℕ} [NeZero k] {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hd_γ : γ ^ (2 * (d + 1)) ≤ δ)
    (f : (Fin L → Fin k) → ℝ) (hf01 : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_l2 : ∑ α : Fin L → Option (Fin (k - 1)), karyFourierCoeff f α ^ 2 ≤ 1)
    (cP : (Fin L → Option (Fin (k - 1))) → ℝ)
    (hcP_eq : ∀ α, cP α = if karyDeg α ≤ d then γ ^ karyDeg α * karyFourierCoeff f α else 0) :
    ∫ z, smoothDistSq δ (karyPolyEval cP z)
      ∂Measure.pi (fun _ : Fin L => karyCoordMeasure k) ≤ δ := by
  have hmeas_s : Measurable (fun z : Fin L → Fin (k - 1) → ℝ =>
      smoothDistSq δ (karyPolyEval cP z)) :=
    ((contDiff_three_smoothDistSq δ).continuous.comp (continuous_karyPolyEval cP)).measurable
  rw [integral_karyCoordMeasure_pi hmeas_s]
  have hpt : ∀ x : Fin L → Fin k,
      smoothDistSq δ (karyPolyEval cP (fun i => karyVec k (x i))) ≤
        (karyPolyEval cP (fun i => karyVec k (x i)) - karyNoiseOp γ f x) ^ 2 := fun x => by
    have h1 := (smoothDistSq_bounds hδ0 (karyPolyEval cP (fun i => karyVec k (x i)))).2.1
    have hT := karyNoiseOp_mem_Icc hγ0.le hγ1.le hf01 x
    have hsq := pow_le_pow_left₀ (abs_nonneg _)
      (abs_sub_clip01_le (t := karyPolyEval cP (fun i => karyVec k (x i))) hT) 2
    simp only [sq_abs] at hsq
    exact h1.trans hsq
  let cDiff : (Fin L → Option (Fin (k - 1))) → ℝ := fun α =>
    if karyDeg α ≤ d then 0 else -(γ ^ karyDeg α * karyFourierCoeff f α)
  have hdiff_eval : ∀ x : Fin L → Fin k,
      karyPolyEval cP (fun i => karyVec k (x i)) - karyNoiseOp γ f x =
        karyPolyEval cDiff (fun i => karyVec k (x i)) := fun x => by
    rw [karyNoiseOp_eq_spectral, karyPolyEval_karyVec, karyPolyEval_karyVec,
      karyPolyEval_karyVec, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hcP_eq α]; dsimp only [cDiff]; split_ifs <;> ring
  have hdiff_sq : ((k : ℝ)⁻¹ ^ L) * ∑ x : Fin L → Fin k,
        (karyPolyEval cP (fun i => karyVec k (x i)) - karyNoiseOp γ f x) ^ 2 =
      ∑ α : Fin L → Option (Fin (k - 1)), cDiff α ^ 2 := by
    have hsq_congr : ∑ x : Fin L → Fin k,
          (karyPolyEval cP (fun i => karyVec k (x i)) - karyNoiseOp γ f x) ^ 2 =
        ∑ x : Fin L → Fin k, karyPolyEval cDiff (fun i => karyVec k (x i)) ^ 2 :=
      Finset.sum_congr rfl fun x _ => by rw [hdiff_eval x]
    rw [hsq_congr]
    have hmeas_d : Measurable (fun z : Fin L → Fin (k - 1) → ℝ => karyPolyEval cDiff z ^ 2) :=
      ((continuous_karyPolyEval cDiff).pow 2).measurable
    rw [← integral_karyCoordMeasure_pi hmeas_d]
    exact integral_karyPolyEval_sq (fun _ : Fin L => karyCoordMeasure k)
      (fun _ => karyCoordMeasure_isKaryEnsemble k) cDiff
  have htail : ∑ α : Fin L → Option (Fin (k - 1)), cDiff α ^ 2 ≤ γ ^ (2 * (d + 1)) := by
    have hle1 : ∑ α : Fin L → Option (Fin (k - 1)), cDiff α ^ 2 ≤
        ∑ α : Fin L → Option (Fin (k - 1)), γ ^ (2 * (d + 1)) * karyFourierCoeff f α ^ 2 := by
      refine Finset.sum_le_sum fun α _ => ?_
      dsimp only [cDiff]
      split_ifs with hα
      · simp only [zero_pow two_ne_zero]
        exact mul_nonneg (pow_nonneg hγ0.le _) (sq_nonneg _)
      · have hdeg : d + 1 ≤ karyDeg α := by omega
        have hpow : (γ ^ karyDeg α) ^ 2 ≤ γ ^ (2 * (d + 1)) := by
          rw [← pow_mul, mul_comm (karyDeg α) 2]
          exact pow_le_pow_of_le_one hγ0.le hγ1.le (by omega)
        rw [neg_sq, mul_pow]
        exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    rw [← Finset.mul_sum] at hle1
    exact hle1.trans (by nlinarith [pow_nonneg hγ0.le (2 * (d + 1))])
  have hinv_nn : (0 : ℝ) ≤ (k : ℝ)⁻¹ ^ L := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg k)) L
  have hstep1 : ((k : ℝ)⁻¹ ^ L) *
      ∑ x : Fin L → Fin k, smoothDistSq δ (karyPolyEval cP (fun i => karyVec k (x i))) ≤
      ((k : ℝ)⁻¹ ^ L) * ∑ x : Fin L → Fin k,
        (karyPolyEval cP (fun i => karyVec k (x i)) - karyNoiseOp γ f x) ^ 2 :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) hinv_nn
  linarith

private theorem kary_majority_stab_transfer {L m : ℕ} {ρ δ meanF : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ0 : 0 < δ)
    (cP : (Fin L → Option (Fin m)) → ℝ)
    (hcP_l2 : ∑ α : Fin L → Option (Fin m), cP α ^ 2 ≤ 1)
    (hmean_cP : cP (fun _ => none) = meanF)
    (hG_s_le : ∫ z, smoothDistSq δ (karyPolyEval cP z)
      ∂Measure.pi (fun _ : Fin L => gaussCoordMeasure m) ≤ 2 * δ) :
    gaussianNoiseStability ρ (karyPolyEval cP ∘ (eFlat L m).symm) ≤
      gaussianQuadrant ρ meanF meanF + 4 * √(3 * δ) := by
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1.le⟩
  let μG := fun _ : Fin L => gaussCoordMeasure m
  have hμG : ∀ i : Fin L, IsKaryEnsemble m 9 (μG i) := fun _ => gaussCoordMeasure_isKaryEnsemble m
  let P_g : (Fin L × Fin m → ℝ) → ℝ := karyPolyEval cP ∘ (eFlat L m).symm
  let H_g : (Fin L × Fin m → ℝ) → ℝ := clip01 ∘ P_g
  let γN := Measure.pi fun _ : Fin L × Fin m => gaussianReal 0 1
  have hmpF := measurePreserving_eFlat L m
  have hP_cont : Continuous P_g := (continuous_karyPolyEval cP).comp
    (by
      change Continuous fun w : Fin L × Fin m → ℝ => fun i r => w (i, r)
      exact continuous_pi fun i => continuous_pi fun r => continuous_apply (i, r))
  have hH_cont : Continuous H_g := continuous_clip01.comp hP_cont
  have hP_mem2 : MemLp P_g 2 γN :=
    ((memLp_karyPolyEval μG hμG cP).mono_exponent (by norm_num)).comp_measurePreserving hmpF.symm
  have hH_mem2 : MemLp H_g 2 γN :=
    MemLp.of_bound hH_cont.aestronglyMeasurable 1 (ae_of_all _ fun w => by
      have h := clip01_mem_Icc (P_g w)
      change ‖clip01 (P_g w)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
  have hP_sq_le1 : ∫ w, P_g w ^ 2 ∂γN ≤ 1 := by
    rw [← hmpF.integral_comp']
    have hEq : ∀ z, (fun w => P_g w ^ 2) (eFlat L m z) = karyPolyEval cP z ^ 2 := fun z => by
      simp [P_g]
    change ∫ z, (fun w => P_g w ^ 2) (eFlat L m z) ∂Measure.pi μG ≤ 1
    simp_rw [hEq]
    rw [integral_karyPolyEval_sq μG hμG cP]
    exact hcP_l2
  have hH_sq_le1 : ∫ w, H_g w ^ 2 ∂γN ≤ 1 := by
    calc ∫ w, H_g w ^ 2 ∂γN ≤ ∫ _w, (1 : ℝ) ∂γN :=
          integral_mono hH_mem2.integrable_sq (integrable_const 1) fun w => by
            have h := clip01_mem_Icc (P_g w)
            change clip01 (P_g w) ^ 2 ≤ 1
            nlinarith [h.1, h.2]
      _ = 1 := by simp
  have hP_abs_le1 : ∫ z, |karyPolyEval cP z| ∂Measure.pi μG ≤ 1 := by
    have hcs := sq_integral_mul_le (P := Measure.pi μG) (f := fun z => |karyPolyEval cP z|)
      (g := fun _ => (1 : ℝ))
      (by simpa [sq_abs] using integrable_karyPolyEval_pow μG hμG cP (j := 2) (by norm_num))
      (integrable_const _)
      (by simpa using integrable_abs_karyPolyEval_pow μG hμG cP (j := 1) (by norm_num))
    simp only [mul_one, sq_abs, one_pow, integral_const, probReal_univ, one_smul] at hcs
    rw [integral_karyPolyEval_sq μG hμG cP] at hcs
    have hnn : 0 ≤ ∫ z, |karyPolyEval cP z| ∂Measure.pi μG := integral_nonneg fun _ => abs_nonneg _
    nlinarith
  have hL2_clip : ∫ w, (P_g w - H_g w) ^ 2 ∂γN ≤ 3 * δ := by
    rw [← hmpF.integral_comp']
    have hEq : ∀ z, (fun w => (P_g w - H_g w) ^ 2) (eFlat L m z) =
        (karyPolyEval cP z - clip01 (karyPolyEval cP z)) ^ 2 := fun z => by simp [P_g, H_g]
    change ∫ z, (fun w => (P_g w - H_g w) ^ 2) (eFlat L m z) ∂Measure.pi μG ≤ 3 * δ
    simp_rw [hEq]
    have hint_diff : Integrable (fun z => (karyPolyEval cP z - clip01 (karyPolyEval cP z)) ^ 2)
        (Measure.pi μG) := by
      have hm : MemLp (fun z => karyPolyEval cP z - clip01 (karyPolyEval cP z)) 2
          (Measure.pi μG) :=
        ((memLp_karyPolyEval μG hμG cP).mono_exponent (by norm_num)).sub
          (MemLp.of_bound (continuous_clip01.comp (continuous_karyPolyEval cP)).aestronglyMeasurable
            1 (ae_of_all _ fun z => by
              have h := clip01_mem_Icc (karyPolyEval cP z)
              rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2))
      exact hm.integrable_sq
    have hint_sG : Integrable (fun z => smoothDistSq δ (karyPolyEval cP z)) (Measure.pi μG) :=
      integrable_comp_of_memLp (n := 2) (contDiff_three_smoothDistSq δ)
        (abs_iteratedDeriv_three_smoothDistSq_le hδ0)
        ((memLp_karyPolyEval μG hμG cP).mono_exponent (by norm_num))
    have hint_abs : Integrable (fun z => δ * |karyPolyEval cP z|) (Measure.pi μG) :=
      (integrable_abs_karyPolyEval_pow μG hμG cP (j := 1) (by norm_num)).const_mul δ |>.congr
        (ae_of_all _ fun z => by simp)
    calc ∫ z, (karyPolyEval cP z - clip01 (karyPolyEval cP z)) ^ 2 ∂Measure.pi μG
        ≤ ∫ z, (smoothDistSq δ (karyPolyEval cP z) + δ * |karyPolyEval cP z|) ∂Measure.pi μG :=
          integral_mono hint_diff (hint_sG.add hint_abs) fun z => (smoothDistSq_bounds hδ0 _).2.2
      _ = (∫ z, smoothDistSq δ (karyPolyEval cP z) ∂Measure.pi μG) +
          δ * ∫ z, |karyPolyEval cP z| ∂Measure.pi μG := by
          rw [integral_add hint_sG hint_abs, integral_const_mul]
      _ ≤ 2 * δ + δ * 1 := add_le_add hG_s_le (mul_le_mul_of_nonneg_left hP_abs_le1 hδ0.le)
      _ = 3 * δ := by ring
  have hmean_P : ∫ w, P_g w ∂γN = meanF := by
    rw [← hmpF.integral_comp']
    have hEq : ∀ z, P_g (eFlat L m z) = karyPolyEval cP z := fun z => by simp [P_g]
    change ∫ z, P_g (eFlat L m z) ∂Measure.pi μG = meanF
    simp_rw [hEq]
    rw [integral_karyPolyEval μG hμG cP, hmean_cP]
  have hmean_diff : |∫ w, H_g w ∂γN - meanF| ≤ √(3 * δ) := by
    rw [← hmean_P, ← integral_sub (hH_mem2.integrable one_le_two) (hP_mem2.integrable one_le_two)]
    have hsub_int : Integrable (fun w => (H_g w - P_g w) * 1) γN := by
      have h : Integrable (fun w => H_g w - P_g w) γN :=
        (hH_mem2.integrable one_le_two).sub (hP_mem2.integrable one_le_two)
      simpa using h
    have hcs := sq_integral_mul_le (P := γN) (f := fun w => H_g w - P_g w) (g := fun _ => (1 : ℝ))
      ((hH_mem2.sub hP_mem2).integrable_sq) (integrable_const _) hsub_int
    simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul] at hcs
    have hsq_sym : ∫ w, (H_g w - P_g w) ^ 2 ∂γN = ∫ w, (P_g w - H_g w) ^ 2 ∂γN :=
      integral_congr_ae (ae_of_all _ fun w => by ring)
    rw [hsq_sym] at hcs
    exact Real.abs_le_sqrt (hcs.trans hL2_clip)
  have hstab_diff : |gaussianNoiseStability ρ P_g - gaussianNoiseStability ρ H_g| ≤
      2 * √(3 * δ) := by
    rw [gaussianNoiseStability_eq_integral_mul_gaussianNoiseOp hρ_abs hP_mem2,
      gaussianNoiseStability_eq_integral_mul_gaussianNoiseOp hρ_abs hH_mem2]
    have hUP := hP_mem2.gaussianNoiseOp hρ_abs one_le_two
    have hUH := hH_mem2.gaussianNoiseOp hρ_abs one_le_two
    have hsplit : (∫ w, P_g w * gaussianNoiseOp ρ P_g w ∂γN) -
        (∫ w, H_g w * gaussianNoiseOp ρ H_g w ∂γN) =
        (∫ w, (P_g w - H_g w) * gaussianNoiseOp ρ P_g w ∂γN) +
        (∫ w, H_g w * gaussianNoiseOp ρ (fun u => P_g u - H_g u) w ∂γN) := by
      have hlin : gaussianNoiseOp ρ P_g =ᵐ[γN]
          fun w => gaussianNoiseOp ρ H_g w + gaussianNoiseOp ρ (fun u => P_g u - H_g u) w := by
        have hPH : Integrable (fun u => P_g u - H_g u) γN :=
          (hP_mem2.integrable one_le_two).sub (hH_mem2.integrable one_le_two)
        have h1 := gaussianNoiseOp_add hρ_abs (hH_mem2.integrable one_le_two) hPH
        have h2 : (fun u => H_g u + (P_g u - H_g u)) = P_g := funext fun _ => by ring
        rw [h2] at h1
        exact h1
      have hPUP : Integrable (fun w => P_g w * gaussianNoiseOp ρ P_g w) γN :=
        hP_mem2.integrable_mul hUP
      have hHUP : Integrable (fun w => H_g w * gaussianNoiseOp ρ P_g w) γN :=
        hH_mem2.integrable_mul hUP
      have hHUH : Integrable (fun w => H_g w * gaussianNoiseOp ρ H_g w) γN :=
        hH_mem2.integrable_mul hUH
      have hterm1 : ∫ w, P_g w * gaussianNoiseOp ρ P_g w ∂γN -
            ∫ w, H_g w * gaussianNoiseOp ρ P_g w ∂γN =
          ∫ w, (P_g w - H_g w) * gaussianNoiseOp ρ P_g w ∂γN := by
        rw [← integral_sub hPUP hHUP]
        exact integral_congr_ae (ae_of_all _ fun w => by ring)
      have hterm2 : ∫ w, H_g w * gaussianNoiseOp ρ P_g w ∂γN -
            ∫ w, H_g w * gaussianNoiseOp ρ H_g w ∂γN =
          ∫ w, H_g w * gaussianNoiseOp ρ (fun u => P_g u - H_g u) w ∂γN := by
        rw [← integral_sub hHUP hHUH]
        refine integral_congr_ae ?_
        filter_upwards [hlin] with w hw
        rw [hw]; ring
      linarith
    have hL2_op : ∀ {F : (Fin L × Fin m → ℝ) → ℝ}, MemLp F 2 γN →
        ∫ w, gaussianNoiseOp ρ F w ^ 2 ∂γN ≤ ∫ w, F w ^ 2 ∂γN := fun {F} hF => by
      have hcon := eLpNorm_gaussianNoiseOp_le hρ_abs one_le_two hF.aestronglyMeasurable
      have hUF := hF.gaussianNoiseOp hρ_abs one_le_two
      have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
      have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top hUF.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top hF.aestronglyMeasurable] at hcon
      simp only [ENNReal.toReal_ofNat] at hcon
      have hlin := (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).1 hcon
      have hrew : ∀ {G : (Fin L × Fin m → ℝ) → ℝ}, MemLp G 2 γN →
          (∫⁻ w, ‖G w‖ₑ ^ (2 : ℝ) ∂γN).toReal = ∫ w, G w ^ 2 ∂γN := fun {G} hG => by
        have h1 : ∀ w, ‖G w‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (G w ^ 2) := fun w => by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
            (by norm_num), Real.rpow_two, sq_abs]
        simp_rw [h1]
        exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
          hG.integrable_sq.aestronglyMeasurable).symm
      rw [← hrew hUF, ← hrew hF]
      have hfin : ∫⁻ w, ‖F w‖ₑ ^ (2 : ℝ) ∂γN ≠ ⊤ := by
        have h := memLp_iff.1 hF
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top hF.aestronglyMeasurable] at h
        exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1
          (by simpa using h)).ne
      exact ENNReal.toReal_mono hfin hlin
    have hbd1 : |∫ w, (P_g w - H_g w) * gaussianNoiseOp ρ P_g w ∂γN| ≤ √(3 * δ) := by
      have hcs := sq_integral_mul_le (P := γN) (f := fun w => P_g w - H_g w)
        (g := gaussianNoiseOp ρ P_g) ((hP_mem2.sub hH_mem2).integrable_sq) hUP.integrable_sq
        ((hP_mem2.sub hH_mem2).integrable_mul hUP)
      have hle : (∫ w, (P_g w - H_g w) ^ 2 ∂γN) * ∫ w, gaussianNoiseOp ρ P_g w ^ 2 ∂γN ≤
          3 * δ := by
        calc _ ≤ (3 * δ) * 1 := mul_le_mul hL2_clip ((hL2_op hP_mem2).trans hP_sq_le1)
              (integral_nonneg fun _ => sq_nonneg _) (by positivity)
          _ = 3 * δ := mul_one _
      exact Real.abs_le_sqrt (hcs.trans hle)
    have hbd2 : |∫ w, H_g w * gaussianNoiseOp ρ (fun u => P_g u - H_g u) w ∂γN| ≤ √(3 * δ) := by
      have hUD := (hP_mem2.sub hH_mem2).gaussianNoiseOp hρ_abs one_le_two
      have hcs := sq_integral_mul_le (P := γN) (f := H_g)
        (g := gaussianNoiseOp ρ (fun u => P_g u - H_g u)) hH_mem2.integrable_sq hUD.integrable_sq
        (hH_mem2.integrable_mul hUD)
      have hle : (∫ w, H_g w ^ 2 ∂γN) *
          ∫ w, gaussianNoiseOp ρ (fun u => P_g u - H_g u) w ^ 2 ∂γN ≤ 3 * δ := by
        calc _ ≤ 1 * (3 * δ) := mul_le_mul hH_sq_le1 ((hL2_op (hP_mem2.sub hH_mem2)).trans hL2_clip)
              (integral_nonneg fun _ => sq_nonneg _) zero_le_one
          _ = 3 * δ := one_mul _
      exact Real.abs_le_sqrt (hcs.trans hle)
    rw [hsplit]
    calc _ ≤ |∫ w, (P_g w - H_g w) * gaussianNoiseOp ρ P_g w ∂γN| +
            |∫ w, H_g w * gaussianNoiseOp ρ (fun u => P_g u - H_g u) w ∂γN| := abs_add_le _ _
      _ ≤ √(3 * δ) + √(3 * δ) := add_le_add hbd1 hbd2
      _ = 2 * √(3 * δ) := by ring
  have hBorell : gaussianNoiseStability ρ H_g ≤
      gaussianQuadrant ρ (∫ w, H_g w ∂γN) (∫ w, H_g w ∂γN) :=
    gaussianNoiseStability_le_gaussianQuadrant hρ0.le hρ1.le hH_cont.measurable
      (fun w => clip01_mem_Icc (P_g w))
  have hQ_lip : |gaussianQuadrant ρ (∫ w, H_g w ∂γN) (∫ w, H_g w ∂γN) -
      gaussianQuadrant ρ meanF meanF| ≤ 2 * √(3 * δ) := by
    have h := abs_gaussianQuadrant_sub_le hρ_abs (∫ w, H_g w ∂γN) (∫ w, H_g w ∂γN) meanF meanF
    linarith
  have h1 := (abs_le.1 hstab_diff).2
  have h2 := (abs_le.1 hQ_lip).2
  linarith

/-- **`k`-ary Majority Is Stablest Theorem**: for every positive alphabet size `k`, noise parameter
`ρ ∈ (0, 1)`, and tolerance `η > 0`, there exist a degree cutoff `d : ℕ` and influence threshold
`τ > 0` (independent of dimension `L`) such that every `f : (Fin L → Fin k) → [0, 1]` whose
degree-`≤ d` coordinate influences are all at most `τ` satisfies
`Stab_ρ[f] ≤ Λ_ρ(E[f], E[f]) + η`. -/
theorem kary_majority_is_stablest {k : ℕ} [NeZero k] {ρ η : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 < η) :
    ∃ (d : ℕ) (τ : ℝ), 0 < τ ∧
      ∀ (L : ℕ) (f : (Fin L → Fin k) → ℝ),
        (∀ x, f x ∈ Set.Icc 0 1) →
        (∀ i : Fin L, karyLowDegInfluence f d i ≤ τ) →
        karyNoiseStability ρ f ≤ gaussianQuadrant ρ (karyMean f) (karyMean f) + η := by
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1.le⟩
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℕ, ρ ^ (d₀ + 1) ≤ η / 8 := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ht) (η / 8) (by positivity)
    refine ⟨N, ?_⟩
    have h := hN (N + 1) (Nat.le_succ N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ0.le _)] at h
    exact h.le
  obtain ⟨γ, hγ0, hγ1, hγ_close⟩ : ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ 1 - γ ^ (2 * d₀) ≤ η / 8 := by
    have hcont : ContinuousAt (fun x : ℝ => 1 - x ^ (2 * d₀)) 1 :=
      (continuous_const.sub (continuous_pow (2 * d₀))).continuousAt
    have ht := Metric.tendsto_nhds.1 hcont.tendsto (η / 8) (by positivity)
    obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.1 ht
    let γ := max (1 / 2 : ℝ) (1 - r / 2)
    have hγ0 : 0 < γ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hγ1 : γ < 1 := max_lt (by norm_num) (by linarith)
    refine ⟨γ, hγ0, hγ1, ?_⟩
    have hdist : dist γ 1 < r := by
      rw [Real.dist_eq, abs_of_neg (by linarith), neg_sub]
      have h1 : 1 - r / 2 ≤ γ := le_max_right _ _
      linarith
    have hval := hr hdist
    simp only [one_pow, sub_self, Real.dist_eq, sub_zero] at hval
    exact (le_abs_self _).trans hval.le
  let δ := min (1 : ℝ) ((η / 8) ^ 2 / 3)
  have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_err : 4 * √(3 * δ) ≤ η / 2 := by
    have h3δ : 3 * δ ≤ (η / 8) ^ 2 := by
      have := min_le_right (1 : ℝ) ((η / 8) ^ 2 / 3); linarith
    have hsq : √(3 * δ) ≤ η / 8 := (Real.sqrt_le_sqrt h3δ).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  obtain ⟨d, hd_γ, hd_ρ⟩ : ∃ d : ℕ, γ ^ (2 * (d + 1)) ≤ δ ∧ ρ ^ (d + 1) ≤ η / 4 := by
    have htγ := tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 htγ) δ hδ0
    let d := max d₀ N₁
    refine ⟨d, ?_, ?_⟩
    · have h := hN₁ (2 * (d + 1)) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hγ0.le _)] at h
      exact h.le
    · calc ρ ^ (d + 1) ≤ ρ ^ (d₀ + 1) :=
            pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.add_le_add_right (le_max_left _ _) 1)
        _ ≤ η / 8 := hd₀
        _ ≤ η / 4 := by linarith
  let C : ℝ := max 9 (k : ℝ)
  have hC0 : 0 ≤ C := by positivity
  let K_inv : ℝ := (6 / δ) * √C / 3 * √((max 16 (3 * C)) ^ (d - 1)) * (d : ℝ) + 1
  have hK_pos : 0 < K_inv := by positivity
  let τ : ℝ := (δ / K_inv) ^ 2
  have hτ0 : 0 < τ := by positivity
  refine ⟨d, τ, hτ0, fun L f hf01 hinf => ?_⟩
  let cP : (Fin L → Option (Fin (k - 1))) → ℝ := fun α =>
    if karyDeg α ≤ d then γ ^ karyDeg α * karyFourierCoeff f α else 0
  have hcP_deg : ∀ α, d < karyDeg α → cP α = 0 := fun α h => by simp [cP, not_le.2 h]
  have hf_l2 : ∑ α : Fin L → Option (Fin (k - 1)), karyFourierCoeff f α ^ 2 ≤ 1 := by
    rw [sum_karyFourierCoeff_sq]
    have hpt : ∀ x : Fin L → Fin k, f x ^ 2 ≤ 1 := fun x => by nlinarith [(hf01 x).1, (hf01 x).2]
    calc ((k : ℝ)⁻¹ ^ L) * ∑ x : Fin L → Fin k, f x ^ 2
        ≤ ((k : ℝ)⁻¹ ^ L) * ∑ _x : Fin L → Fin k, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
      _ = ((k : ℝ)⁻¹ ^ L) * ((k : ℝ) ^ L) := by simp [Fintype.card_pi]
      _ = 1 := by
          have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
          rw [← mul_pow, inv_mul_cancel₀ hk_ne, one_pow]
  have hcP_l2 : ∑ α : Fin L → Option (Fin (k - 1)), cP α ^ 2 ≤ 1 := by
    refine (Finset.sum_le_sum fun α _ => ?_).trans hf_l2
    dsimp only [cP]
    split_ifs
    · rw [mul_pow]
      have hγp : (γ ^ karyDeg α) ^ 2 ≤ 1 :=
        pow_le_one₀ (pow_nonneg hγ0.le _) (pow_le_one₀ hγ0.le hγ1.le)
      nlinarith [sq_nonneg (karyFourierCoeff f α)]
    · simp [sq_nonneg]
  have hcP_inf : ∀ t : Fin L, karyInfluence cP t ≤ τ := fun t => by
    refine le_trans ?_ (hinf t)
    rw [karyInfluence_eq_sum, karyLowDegInfluence_eq_sum]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun α : Fin L → Option (Fin (k - 1)) =>
          (α t).isSome ∧ karyDeg α ≤ d)
        (s₂ := Finset.univ.filter fun α : Fin L → Option (Fin (k - 1)) => (α t).isSome)]
    · refine Finset.sum_le_sum fun α hα => ?_
      have hdα : karyDeg α ≤ d := (Finset.mem_filter.1 hα).2.2
      simp only [cP, hdα, ↓reduceIte, mul_pow]
      have hγp : (γ ^ karyDeg α) ^ 2 ≤ 1 :=
        pow_le_one₀ (pow_nonneg hγ0.le _) (pow_le_one₀ hγ0.le hγ1.le)
      nlinarith [sq_nonneg (karyFourierCoeff f α)]
    · intro α hα; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hα).2.1⟩
    · intro α hα hnot
      have hgt : ¬ karyDeg α ≤ d := fun hle =>
        hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hα).2, hle⟩)
      simp [cP, hgt]
  have hsum_inf32 : ∑ t : Fin L, karyInfluence cP t ^ ((3 : ℝ) / 2) ≤ (d : ℝ) * √τ := by
    have hpt : ∀ t : Fin L, karyInfluence cP t ^ ((3 : ℝ) / 2) ≤ √τ * karyInfluence cP t := by
      intro t
      have hi0 : 0 ≤ karyInfluence cP t := karyInfluence_nonneg cP t
      have hrew : karyInfluence cP t ^ ((3 : ℝ) / 2) =
          √(karyInfluence cP t) * karyInfluence cP t := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' hi0 (by norm_num)]; norm_num
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hcP_inf t)) hi0
    calc ∑ t : Fin L, karyInfluence cP t ^ ((3 : ℝ) / 2)
        ≤ ∑ t : Fin L, √τ * karyInfluence cP t := Finset.sum_le_sum fun t _ => hpt t
      _ = √τ * ∑ t : Fin L, karyInfluence cP t := (Finset.mul_sum _ _ _).symm
      _ = √τ * ∑ α, (karyDeg α : ℝ) * cP α ^ 2 := by rw [sum_karyInfluence]
      _ ≤ √τ * ∑ α, (d : ℝ) * cP α ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_) (Real.sqrt_nonneg _)
          by_cases hα : karyDeg α ≤ d
          · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hα) (sq_nonneg _)
          · simp [cP, hα]
      _ = √τ * ((d : ℝ) * ∑ α, cP α ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ √τ * ((d : ℝ) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcP_l2 (Nat.cast_nonneg d))
            (Real.sqrt_nonneg _)
      _ = (d : ℝ) * √τ := by ring
  let μD := fun _ : Fin L => karyCoordMeasure k
  let μG := fun _ : Fin L => gaussCoordMeasure (k - 1)
  have hμD : ∀ i : Fin L, IsKaryEnsemble (k - 1) C (μD i) :=
    fun _ => karyCoordMeasure_isKaryEnsemble k
  have hμG : ∀ i : Fin L, IsKaryEnsemble (k - 1) C (μG i) :=
    fun _ => (gaussCoordMeasure_isKaryEnsemble (k - 1)).mono (le_max_left 9 _)
  have hinv_s := abs_integral_comp_karyPolyEval_sub_le_of_contDiff_three hC0 μD μG hμD hμG hcP_deg
    (contDiff_three_smoothDistSq δ) (abs_iteratedDeriv_three_smoothDistSq_le hδ0)
  have hinv_le : |∫ z, smoothDistSq δ (karyPolyEval cP z) ∂Measure.pi μD -
      ∫ z, smoothDistSq δ (karyPolyEval cP z) ∂Measure.pi μG| ≤ δ := by
    have hsqrtτ : √τ = δ / K_inv := Real.sqrt_sq (by positivity)
    calc _ ≤ (6 / δ) * √C / 3 * √((max 16 (3 * C)) ^ (d - 1)) * ((d : ℝ) * √τ) :=
            hinv_s.trans (mul_le_mul_of_nonneg_left hsum_inf32 (by positivity))
      _ = ((6 / δ) * √C / 3 * √((max 16 (3 * C)) ^ (d - 1)) * (d : ℝ)) * (δ / K_inv) := by
          rw [hsqrtτ]; ring
      _ ≤ K_inv * (δ / K_inv) := mul_le_mul_of_nonneg_right (by dsimp only [K_inv]; linarith)
            (by positivity)
      _ = δ := mul_div_cancel₀ δ hK_pos.ne'
  have hdisc_s := kary_majority_disc_smoothDistSq_le hγ0 hγ1 hδ0 hd_γ f hf01 hf_l2 cP (fun _ => rfl)
  have hG_s_le : ∫ z, smoothDistSq δ (karyPolyEval cP z) ∂Measure.pi μG ≤ 2 * δ := by
    have := (abs_le.1 hinv_le).1
    linarith
  have hmean_cP : cP (fun _ => none) = karyMean f := by
    have hdeg0 : karyDeg (fun _ : Fin L => (none : Option (Fin (k - 1)))) = 0 := by
      simp [karyDeg_eq_card, karySupp_eq_filter]
    simp [cP, hdeg0, karyFourierCoeff_none]
  have htransfer := kary_majority_stab_transfer hρ0 hρ1 hδ0 cP hcP_l2 hmean_cP hG_s_le
  have hstab_f_P : karyNoiseStability ρ f -
      gaussianNoiseStability ρ (karyPolyEval cP ∘ (eFlat L (k - 1)).symm) ≤ η / 2 := by
    rw [karyNoiseStability_eq_sum, gaussianNoiseStability_karyPolyEval hρ_abs cP,
      ← Finset.sum_sub_distrib]
    have hpt : ∀ α : Fin L → Option (Fin (k - 1)),
        ρ ^ karyDeg α * karyFourierCoeff f α ^ 2 - ρ ^ karyDeg α * cP α ^ 2 ≤
          (η / 2) * karyFourierCoeff f α ^ 2 := fun α => by
      dsimp only [cP]
      by_cases hαd : karyDeg α ≤ d
      · simp only [hαd, ↓reduceIte, mul_pow]
        have hrew : ρ ^ karyDeg α * karyFourierCoeff f α ^ 2 -
            ρ ^ karyDeg α * ((γ ^ karyDeg α) ^ 2 * karyFourierCoeff f α ^ 2) =
            ρ ^ karyDeg α * (1 - γ ^ (2 * karyDeg α)) * karyFourierCoeff f α ^ 2 := by
          rw [← pow_mul, mul_comm (karyDeg α) 2]; ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        by_cases hα0 : karyDeg α ≤ d₀
        · have h1 : 1 - γ ^ (2 * karyDeg α) ≤ 1 - γ ^ (2 * d₀) := by
            have := pow_le_pow_of_le_one hγ0.le hγ1.le (show 2 * karyDeg α ≤ 2 * d₀ by omega)
            linarith
          have hρ_le1 : ρ ^ karyDeg α ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
          have hnn : 0 ≤ 1 - γ ^ (2 * karyDeg α) := by
            linarith [pow_le_one₀ hγ0.le hγ1.le (n := 2 * karyDeg α)]
          nlinarith
        · have hρ_small : ρ ^ karyDeg α ≤ η / 8 :=
            (pow_le_pow_of_le_one hρ0.le hρ1.le (by omega : d₀ + 1 ≤ karyDeg α)).trans hd₀
          have hle1 : 1 - γ ^ (2 * karyDeg α) ≤ 1 := by
            linarith [pow_nonneg hγ0.le (2 * karyDeg α)]
          nlinarith [pow_nonneg hρ0.le (karyDeg α)]
      · simp only [hαd, ↓reduceIte, zero_pow two_ne_zero, mul_zero, sub_zero]
        have hρ_small : ρ ^ karyDeg α ≤ η / 4 :=
          (pow_le_pow_of_le_one hρ0.le hρ1.le (by omega : d + 1 ≤ karyDeg α)).trans hd_ρ
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    calc ∑ α, (ρ ^ karyDeg α * karyFourierCoeff f α ^ 2 - ρ ^ karyDeg α * cP α ^ 2)
        ≤ ∑ α, (η / 2) * karyFourierCoeff f α ^ 2 := Finset.sum_le_sum fun α _ => hpt α
      _ = (η / 2) * ∑ α, karyFourierCoeff f α ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (η / 2) * 1 := mul_le_mul_of_nonneg_left hf_l2 (by positivity)
      _ = η / 2 := mul_one _
  linarith

/-! ### Folded Long Code helpers: mean, convexity, permutation equivariance, and influence budget -/

/-- A folded family `f : Fin k → (Fin L → Fin k) → ℝ` satisfying `∑ a, f a x = 1` and
`f (a + c) (fun i => x i + c) = f a x` has uniform mean `1 / k` in every slice `a`. -/
theorem karyMean_eq_inv_of_folded {L k : ℕ} [NeZero k] (f : Fin k → (Fin L → Fin k) → ℝ)
    (hsum : ∀ x, ∑ a : Fin k, f a x = 1)
    (hfold : ∀ (a c : Fin k) (x : Fin L → Fin k), f (a + c) (fun i => x i + c) = f a x)
    (a : Fin k) :
    karyMean (f a) = (k : ℝ)⁻¹ := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hEq : ∀ b : Fin k, karyMean (f b) = karyMean (f a) := fun b => by
    simp only [karyMean_eq_avg]
    congr 1
    let c : Fin k := a - b
    refine Finset.sum_bij (fun (x : Fin L → Fin k) _ => fun i => x i + c) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h
      funext i; have := congrFun h i; exact add_right_cancel this
    · intro y _; refine ⟨fun i => y i - c, Finset.mem_univ _, funext fun i => sub_add_cancel _ _⟩
    · intro x _
      have hba : b + c = a := add_sub_cancel b a
      have hf := hfold b c x
      rw [hba] at hf
      exact hf.symm
  have htot : ∑ b : Fin k, karyMean (f b) = 1 := by
    simp only [karyMean_eq_avg]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, nsmul_eq_mul, mul_one, Nat.cast_pow]
    rw [← mul_pow, inv_mul_cancel₀ hk_ne, one_pow]
  have hsum_const : ∑ b : Fin k, karyMean (f b) = (k : ℝ) * karyMean (f a) := by
    simp_rw [hEq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_const] at htot
  calc karyMean (f a) = (k : ℝ)⁻¹ * ((k : ℝ) * karyMean (f a)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
    _ = (k : ℝ)⁻¹ := by rw [htot, mul_one]

/-- Convexity of low-degree influence under weighted averages: if `∑_e w e = 1` with `w e ≥ 0`,
then `Inf_t^{≤ d}(∑_e w e · g e) ≤ ∑_e w e · Inf_t^{≤ d}(g e)`. -/
theorem karyLowDegInfluence_avg_le {L k : ℕ} {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (hw0 : ∀ e ∈ s, 0 ≤ w e) (hw1 : ∑ e ∈ s, w e = 1)
    (g : ι → (Fin L → Fin k) → ℝ) (d : ℕ) (t : Fin L) :
    karyLowDegInfluence (fun x => ∑ e ∈ s, w e * g e x) d t ≤
      ∑ e ∈ s, w e * karyLowDegInfluence (g e) d t := by
  have hfc : ∀ α : Fin L → Option (Fin (k - 1)),
      karyFourierCoeff (fun x => ∑ e ∈ s, w e * g e x) α =
        ∑ e ∈ s, w e * karyFourierCoeff (g e) α := fun α => by
    simp only [karyFourierCoeff_eq_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact Finset.sum_congr rfl fun x _ => by ring
  have hsq : ∀ α : Fin L → Option (Fin (k - 1)),
      (∑ e ∈ s, w e * karyFourierCoeff (g e) α) ^ 2 ≤
        ∑ e ∈ s, w e * karyFourierCoeff (g e) α ^ 2 := fun α => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun e => √(w e))
      (fun e => √(w e) * karyFourierCoeff (g e) α)
    have hL : ∑ e ∈ s, √(w e) * (√(w e) * karyFourierCoeff (g e) α) =
        ∑ e ∈ s, w e * karyFourierCoeff (g e) α :=
      Finset.sum_congr rfl fun e he => by
        rw [← mul_assoc, Real.mul_self_sqrt (hw0 e he)]
    have hR1 : ∑ e ∈ s, √(w e) ^ 2 = 1 := by
      rw [Finset.sum_congr rfl fun e he => Real.sq_sqrt (hw0 e he), hw1]
    have hR2 : ∑ e ∈ s, (√(w e) * karyFourierCoeff (g e) α) ^ 2 =
        ∑ e ∈ s, w e * karyFourierCoeff (g e) α ^ 2 :=
      Finset.sum_congr rfl fun e he => by rw [mul_pow, Real.sq_sqrt (hw0 e he)]
    rw [hL, hR1, hR2, one_mul] at hcs
    exact hcs
  simp only [karyLowDegInfluence_eq_sum]
  simp_rw [hfc]
  calc ∑ α ∈ Finset.univ.filter (fun α : Fin L → Option (Fin (k - 1)) =>
          (α t).isSome ∧ karyDeg α ≤ d), (∑ e ∈ s, w e * karyFourierCoeff (g e) α) ^ 2
      ≤ ∑ α ∈ Finset.univ.filter (fun α : Fin L → Option (Fin (k - 1)) =>
          (α t).isSome ∧ karyDeg α ≤ d), ∑ e ∈ s, w e * karyFourierCoeff (g e) α ^ 2 :=
        Finset.sum_le_sum fun α _ => hsq α
    _ = ∑ e ∈ s, w e * ∑ α ∈ Finset.univ.filter (fun α : Fin L → Option (Fin (k - 1)) =>
          (α t).isSome ∧ karyDeg α ≤ d), karyFourierCoeff (g e) α ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm

/-- Permutation equivariance of low-degree influence: permuting coordinates by `σ : Fin L ≃ Fin L`
shifts `karyLowDegInfluence (fun x => f (x ∘ σ.symm)) d t` to `karyLowDegInfluence f d (σ t)`. -/
theorem karyLowDegInfluence_comp_perm {L k : ℕ} (f : (Fin L → Fin k) → ℝ)
    (σ : Equiv.Perm (Fin L)) (d : ℕ) (t : Fin L) :
    karyLowDegInfluence (fun x => f (x ∘ σ.symm)) d t = karyLowDegInfluence f d (σ t) := by
  have hfc : ∀ α : Fin L → Option (Fin (k - 1)),
      karyFourierCoeff (fun x => f (x ∘ σ.symm)) α = karyFourierCoeff f (α ∘ σ.symm) := fun α => by
    simp only [karyFourierCoeff_eq_sum]
    congr 1
    refine Finset.sum_bij (fun (x : Fin L → Fin k) _ => x ∘ σ.symm) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h
      funext i; have := congrFun h (σ i); simpa using this
    · intro y _; refine ⟨y ∘ σ, Finset.mem_univ _, funext fun i => by simp⟩
    · intro x _
      congr 1
      exact Fintype.prod_equiv σ (fun i => helmertOpt k (α i) (x i))
        (fun j => helmertOpt k ((α ∘ σ.symm) j) ((x ∘ σ.symm) j)) (fun i => by simp)
  have hdeg : ∀ α : Fin L → Option (Fin (k - 1)), karyDeg (α ∘ σ.symm) = karyDeg α := fun α => by
    simp only [karyDeg_eq_card, karySupp_eq_filter]
    refine Finset.card_bij (fun i _ => σ.symm i) ?_ ?_ ?_
    · intro i hi; simpa using hi
    · intro i₁ _ i₂ _ h; exact σ.symm.injective h
    · intro j hj; refine ⟨σ j, by simpa using hj, by simp⟩
  simp only [karyLowDegInfluence_eq_sum]
  simp_rw [hfc]
  refine Finset.sum_bij (fun α _ => α ∘ σ.symm) ?_ ?_ ?_ ?_
  · intro α hα
    have ⟨h1, h2⟩ := (Finset.mem_filter.1 hα).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, by rw [hdeg]; exact h2⟩
    simpa using h1
  · intro α₁ _ α₂ _ h
    funext i; have := congrFun h (σ i); simpa using this
  · intro β hβ
    have ⟨h1, h2⟩ := (Finset.mem_filter.1 hβ).2
    refine ⟨β ∘ σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, ?_⟩, funext fun i => by simp⟩
    have hEq : β = (β ∘ σ) ∘ σ.symm := funext fun i => by simp
    rw [hEq, hdeg] at h2
    exact h2
  · intro _ _; rfl

/-- Total degree-`≤ d` influence budget: for any `[0, 1]`-valued `f`,
`∑ i : Fin L, karyLowDegInfluence f d i ≤ d`. -/
theorem sum_karyLowDegInfluence_le {L k : ℕ} [NeZero k] {f : (Fin L → Fin k) → ℝ}
    (hf01 : ∀ x, f x ∈ Set.Icc 0 1) (d : ℕ) :
    ∑ i : Fin L, karyLowDegInfluence f d i ≤ (d : ℝ) := by
  let c : (Fin L → Option (Fin (k - 1))) → ℝ := fun α =>
    if karyDeg α ≤ d then karyFourierCoeff f α else 0
  have hinf_eq : ∀ i : Fin L, karyLowDegInfluence f d i = karyInfluence c i := fun i => by
    rw [karyLowDegInfluence_eq_sum, karyInfluence_eq_sum]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun α => (α i).isSome ∧ karyDeg α ≤ d)
      (s₂ := Finset.univ.filter fun α => (α i).isSome)]
    · refine Finset.sum_congr rfl fun α hα => by simp [c, (Finset.mem_filter.1 hα).2.2]
    · intro α hα; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hα).2.1⟩
    · intro α hα hnot
      have hgt : ¬ karyDeg α ≤ d := fun hle =>
        hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hα).2, hle⟩)
      simp [c, hgt]
  simp_rw [hinf_eq]
  rw [sum_karyInfluence]
  have hf_l2 : ∑ α : Fin L → Option (Fin (k - 1)), karyFourierCoeff f α ^ 2 ≤ 1 := by
    rw [sum_karyFourierCoeff_sq]
    calc ((k : ℝ)⁻¹ ^ L) * ∑ x : Fin L → Fin k, f x ^ 2
        ≤ ((k : ℝ)⁻¹ ^ L) * ∑ _x : Fin L → Fin k, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => by
            nlinarith [(hf01 x).1, (hf01 x).2]) (by positivity)
      _ = 1 := by
          have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
            Finset.prod_const, nsmul_eq_mul, mul_one, Nat.cast_pow]
          rw [← mul_pow, inv_mul_cancel₀ hk_ne, one_pow]
  calc ∑ α, (karyDeg α : ℝ) * c α ^ 2
      ≤ ∑ α, (d : ℝ) * karyFourierCoeff f α ^ 2 := by
        refine Finset.sum_le_sum fun α _ => ?_
        dsimp only [c]
        split_ifs with hα
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hα) (sq_nonneg _)
        · simp only [zero_pow two_ne_zero, mul_zero]
          exact mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _)
    _ = (d : ℝ) * ∑ α, karyFourierCoeff f α ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hf_l2 (Nat.cast_nonneg d)
    _ = (d : ℝ) := mul_one _

end CslibFrontier.Foundations.BooleanAnalysis

end
