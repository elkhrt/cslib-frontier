/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Invariance
public import CslibFrontier.Foundations.BooleanAnalysis.InvarianceNoise
public import CslibFrontier.Foundations.BooleanAnalysis.InvarianceLevy
public import CslibFrontier.Foundations.Probability.Gaussian.BorellHeatFlow
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.Gaussian.NoiseOperator
import CslibFrontier.Foundations.Probability.LevyDistance
import CslibFrontier.Foundations.Probability.SmoothTests
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Gaussian invariance principle and correlated noise stability bounds

This module develops two complementary parts of discrete-to-Gaussian invariance and noise
stability analysis:

1. **General product-space invariance for low-influence multilinear polynomials** (in namespace
   `ProbabilityTheory`): removing third-moment symmetry assumptions, we define standardized
   `B`-reasonable coordinate laws (`IsStandardizedReasonable`: mean `0`, variance `1`, fourth
   moment at most `B`), prove a non-symmetric Bonami fourth-moment bound
   `E[F(z)⁴] ≤ max(3 B, 16) ^ k · E[F(z)²]²` for multilinear polynomials of degree at most `k`,
   and derive `C³`, max-influence, Lipschitz, and Lévy-distance Lindeberg replacement error bounds
   between arbitrary standardized `B`-reasonable product spaces. Standardized `p`-biased Bernoulli
   distributions (`biasedRademacher p`, `0 < p < 1`) furnish concrete asymmetric instances whose
   third moments do not vanish when `p ≠ 1 / 2`.

2. **Boolean-to-Gaussian noise stability transfer and Majority Is Stablest** (in namespace
   `Cslib.BitString`): identifying Boolean noise stability `Stab_ρ[f]` with the Gaussian noise
   stability of the multilinear Fourier extension of `f`, we bound the `L²` distance from the
   Gaussian extension to its `[0, 1]` clipping `unitClip` via the exact `2`-Lipschitz quadratic
   truncation identity `t² - (t - unitClip t)² = 2 t · unitClip t - (unitClip t)²`. Combining this
   clipping transfer with the unconditional positive- and negative-correlation Borell isoperimetric
   inequalities yields:
   * quantitative low-degree upper (`ρ ∈ [0, 1]`) and lower (`ρ ∈ [-1, 0]`) noise stability and
     two-function correlation bounds in terms of `Λ_ρ`, degree `k`, and maximum influence `τ`;
   * quantitative and qualitative Majority Is Stablest upper (`ρ ∈ [0, 1)`) and negative-correlation
     lower (`ρ ∈ (-1, 0]`) bounds for arbitrary `[0, 1]`-valued and balanced `±1`-valued Boolean
     functions with small (stable) influences;
   * concrete non-vacuity and sharpness witnesses, including normalized Rademacher sums, `p`-biased
     ensembles, Gaussian halfspaces, and a negative-correlation comparison at `ρ = -1 / 2` between
     low-influence functions (`≥ -1 / 3 - ε`) and a dictator (`-1 / 2`).

## Main definitions

* `ProbabilityTheory.IsStandardizedReasonable`: centered unit-variance coordinate law with fourth
  moment at most `B`.
* `ProbabilityTheory.biasedRademacher`: standardized `p`-biased two-point probability measure.
* `Cslib.BitString.unitClip`, `Cslib.BitString.unitClipQuad`: clipping to `[0, 1]` and its
  `2`-Lipschitz quadratic truncation functional.

## Main results

* `ProbabilityTheory.integral_multilinearEval_pow_four_le_of_reasonable`:
  fourth-moment Bonami inequality without third-moment symmetry.
* `ProbabilityTheory.abs_integral_comp_multilinearEval_sub_le_of_reasonable`,
  `ProbabilityTheory.abs_integral_comp_multilinearEval_sub_le_of_max_influence`,
  `ProbabilityTheory.abs_integral_comp_multilinearEval_sub_le_of_lipschitzWith_reasonable`,
  `ProbabilityTheory.measureReal_multilinearEval_le_le_add_of_reasonable`,
  `ProbabilityTheory.measureReal_multilinearEval_le_sub_le_of_reasonable`:
  general product-space Lindeberg invariance bounds.
* `Cslib.BitString.gaussianNoiseStability_multilinearEval_fourierCoeff`: exact correspondence
  between Boolean and Gaussian noise stability.
* `Cslib.BitString.noiseStability_le_gaussianQuadrant_of_totalDegree_le`,
  `Cslib.BitString.gaussianQuadrant_le_noiseStability_of_totalDegree_le`:
  quantitative low-degree positive- and negative-correlation noise stability bounds.
* `Cslib.BitString.noiseStability_le_gaussianQuadrant_of_stableInfluence_le`,
  `Cslib.BitString.gaussianQuadrant_le_noiseStability_of_stableInfluence_le`:
  quantitative Majority Is Stablest upper and negative-correlation lower bounds.
* `Cslib.BitString.majorityIsStablest`, `Cslib.BitString.majorityIsLeastStable`,
  `Cslib.BitString.majorityIsStablest_signVal`, `Cslib.BitString.majorityIsLeastStable_signVal`:
  qualitative Majority Is Stablest theorems for `[0, 1]`-valued and balanced Boolean functions.
-/

public section

open MeasureTheory Finset Real
open scoped BigOperators NNReal ENNReal

/-! ## Part 1: Low-influence multilinear polynomials on general product probability spaces -/

namespace ProbabilityTheory

/-- A coordinate probability law `μ` on `ℝ` is **standardized `B`-reasonable** when it lies in
`L⁴`, has mean `0` and variance `1`, and has fourth moment at most `B`. Unlike
`HasInvarianceMoments`, no assumption is placed on the third moment, so asymmetric distributions
such as `p`-biased Bernoulli variables are covered. -/
structure IsStandardizedReasonable (B : ℝ) (μ : Measure ℝ) : Prop where
  memLp_four : MemLp id 4 μ
  integral_id : ∫ z, z ∂μ = 0
  integral_sq : ∫ z, z ^ 2 ∂μ = 1
  integral_pow_four_le : ∫ z, z ^ 4 ∂μ ≤ B

namespace IsStandardizedReasonable

variable {B C : ℝ} {μ : Measure ℝ}

/-- Monotonicity of `IsStandardizedReasonable` in the fourth-moment bound `B`. -/
theorem mono (h : IsStandardizedReasonable B μ) (hBC : B ≤ C) :
    IsStandardizedReasonable C μ where
  memLp_four := h.memLp_four
  integral_id := h.integral_id
  integral_sq := h.integral_sq
  integral_pow_four_le := h.integral_pow_four_le.trans hBC

/-- For a probability measure satisfying `IsStandardizedReasonable B μ`, Cauchy–Schwarz yields
`1 = (E[z²])² ≤ E[z⁴] ≤ B`. -/
theorem one_le [IsProbabilityMeasure μ] (h : IsStandardizedReasonable B μ) : 1 ≤ B := by
  have h4 : MemLp id ((4 : ℕ) : ℝ≥0∞) μ := by exact_mod_cast h.memLp_four
  have hCS := sq_integral_mul_le (P := μ) (f := fun z : ℝ => z ^ 2) (g := fun _ => (1 : ℝ))
    (by simpa only [← pow_mul] using integrable_pow_of_memLp h4 (j := 4) le_rfl)
    (by simpa only [one_pow] using integrable_const (1 : ℝ))
    (by simpa only [mul_one] using integrable_pow_of_memLp h4 (j := 2) (by norm_num))
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, ← pow_mul,
    h.integral_sq] at hCS
  linarith [h.integral_pow_four_le]

/-- Under `IsStandardizedReasonable B μ`, the third absolute moment satisfies `E|z|³ ≤ √B`. -/
theorem integral_abs_pow_three_le [IsProbabilityMeasure μ] (h : IsStandardizedReasonable B μ) :
    ∫ z, |z| ^ 3 ∂μ ≤ √B := by
  have hCS := sq_integral_abs_pow_three_le h.memLp_four
  rw [h.integral_sq, one_mul] at hCS
  exact Real.le_sqrt_of_sq_le (hCS.trans h.integral_pow_four_le)

/-- Under `IsStandardizedReasonable B μ`, the squared third moment satisfies `(E[z³])² ≤ B`. -/
theorem sq_integral_pow_three_le [IsProbabilityMeasure μ] (h : IsStandardizedReasonable B μ) :
    (∫ z, z ^ 3 ∂μ) ^ 2 ≤ B := by
  have h4 : MemLp id ((4 : ℕ) : ℝ≥0∞) μ := by exact_mod_cast h.memLp_four
  have hCS := sq_integral_mul_le (P := μ) (f := fun z : ℝ => z) (g := fun z : ℝ => z ^ 2)
    (integrable_pow_of_memLp h4 (j := 2) (by norm_num))
    (by simpa only [← pow_mul] using integrable_pow_of_memLp h4 (j := 4) le_rfl)
    (by simpa only [show ∀ z : ℝ, z * z ^ 2 = z ^ 3 from fun z => by ring] using
      integrable_pow_of_memLp h4 (j := 3) (by norm_num))
  simp only [show ∀ z : ℝ, z * z ^ 2 = z ^ 3 from fun z => by ring, ← pow_mul, h.integral_sq,
    one_mul] at hCS
  exact hCS.trans h.integral_pow_four_le

end IsStandardizedReasonable

/-- Every coordinate law satisfying `HasInvarianceMoments` is standardized `9`-reasonable. -/
theorem HasInvarianceMoments.isStandardizedReasonable {μ : Measure ℝ}
    (h : HasInvarianceMoments μ) : IsStandardizedReasonable 9 μ where
  memLp_four := h.memLp_four
  integral_id := h.integral_id
  integral_sq := h.integral_sq
  integral_pow_four_le := h.integral_pow_four_le

/-- The standard Gaussian distribution is standardized `3`-reasonable. -/
theorem isStandardizedReasonable_gaussianReal :
    IsStandardizedReasonable 3 (gaussianReal 0 1) where
  memLp_four := by exact_mod_cast memLp_id_gaussianReal (μ := 0) (v := 1) 4
  integral_id := integral_id_gaussianReal
  integral_sq := integral_sq_gaussianReal
  integral_pow_four_le := by rw [integral_pow_four_gaussianReal]

/-! ### Orthonormality and moments of multilinear polynomials -/

section MultilinearMoments

variable {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
  [∀ i, IsProbabilityMeasure (μ i)]

/-- **Plancherel identity for formal multilinear polynomials**: on any product probability space
with independent centered unit-variance `L⁴` coordinates,
`E[F(z) G(z)] = ∑_S F̂(S) Ĝ(S)`. -/
theorem integral_multilinearEval_mul (hμ : ∀ i, MemLp id 4 (μ i))
    (h1 : ∀ i, ∫ z, z ∂μ i = 0) (h2 : ∀ i, ∫ z, z ^ 2 ∂μ i = 1) (c d : Finset ι → ℝ) :
    ∫ z, multilinearEval c z * multilinearEval d z ∂Measure.pi μ = ∑ S, c S * d S := by
  classical
  have hadd (z : ι → ℝ) :
      multilinearEval (c + d) z = multilinearEval c z + multilinearEval d z := by
    simp only [multilinearEval_def, Pi.add_apply, add_mul, sum_add_distrib]
  have hsub (z : ι → ℝ) :
      multilinearEval (c - d) z = multilinearEval c z - multilinearEval d z := by
    simp only [multilinearEval_def, Pi.sub_apply, sub_mul, sum_sub_distrib]
  have h1sq := integral_multilinearEval_sq μ hμ h1 h2 (c + d)
  have h2sq := integral_multilinearEval_sq μ hμ h1 h2 (c - d)
  have hi1 := integrable_multilinearEval_pow μ hμ (c + d) (j := 2) (by norm_num)
  have hi2 := integrable_multilinearEval_pow μ hμ (c - d) (j := 2) (by norm_num)
  have hpol : ∫ z, multilinearEval c z * multilinearEval d z ∂Measure.pi μ =
      (∫ z, multilinearEval (c + d) z ^ 2 ∂Measure.pi μ -
        ∫ z, multilinearEval (c - d) z ^ 2 ∂Measure.pi μ) / 4 := by
    rw [← integral_sub hi1 hi2, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [hadd, hsub]; ring
  rw [hpol, h1sq, h2sq, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun S _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- The expectation of a formal multilinear polynomial on a standardized `L⁴` product space is its
constant coefficient `c ∅`. -/
theorem integral_multilinearEval (hμ : ∀ i, MemLp id 4 (μ i))
    (h1 : ∀ i, ∫ z, z ∂μ i = 0) (h2 : ∀ i, ∫ z, z ^ 2 ∂μ i = 1) (c : Finset ι → ℝ) :
    ∫ z, multilinearEval c z ∂Measure.pi μ = c ∅ := by
  classical
  let e : Finset ι → ℝ := fun S => if S = ∅ then 1 else 0
  have he (z : ι → ℝ) : multilinearEval e z = 1 := by
    rw [multilinearEval_def, sum_eq_single ∅]
    · simp [e]
    · intro S _ hS; simp [e, hS]
    · simp
  have hmul := integral_multilinearEval_mul μ hμ h1 h2 c e
  simp_rw [he, mul_one] at hmul
  rw [hmul, sum_eq_single ∅]
  · simp [e]
  · intro S _ hS; simp [e, hS]
  · simp

/-- The variance of a formal multilinear polynomial on a standardized `L⁴` product space is
`∑_{S ≠ ∅} c S ^ 2`. -/
theorem integral_multilinearEval_sub_mean_sq [DecidableEq ι] (hμ : ∀ i, MemLp id 4 (μ i))
    (h1 : ∀ i, ∫ z, z ∂μ i = 0) (h2 : ∀ i, ∫ z, z ^ 2 ∂μ i = 1) (c : Finset ι → ℝ) :
    ∫ z, (multilinearEval c z - c ∅) ^ 2 ∂Measure.pi μ = ∑ S with S ≠ ∅, c S ^ 2 := by
  let d : Finset ι → ℝ := fun S => if S = ∅ then 0 else c S
  have hd (z : ι → ℝ) : multilinearEval d z = multilinearEval c z - c ∅ := by
    rw [multilinearEval_def, multilinearEval_def]
    have hsplit : ∑ S : Finset ι, c S * ∏ i ∈ S, z i =
        c ∅ + ∑ S with S ≠ ∅, c S * ∏ i ∈ S, z i := by
      rw [← Finset.add_sum_erase _ _ (mem_univ ∅)]
      simp [Finset.filter_ne']
    rw [hsplit, show ∑ S : Finset ι, d S * ∏ i ∈ S, z i =
        ∑ S with S ≠ ∅, c S * ∏ i ∈ S, z i by
      rw [sum_filter]
      refine sum_congr rfl fun S _ => ?_
      by_cases hS : S = ∅ <;> simp [d, hS]]
    ring
  simp_rw [← hd]
  rw [integral_multilinearEval_sq μ hμ h1 h2 d, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : S = ∅ <;> simp [d, hS]

end MultilinearMoments

/-! ### Non-symmetric fourth-moment Bonami inequality -/

section NonSymmetricBonami

variable {ι : Type*} [Fintype ι]

/-- Fourth moment of `e + z d` for a centered unit-variance `L⁴` variable `z` without assuming
`E[z³] = 0`. -/
private theorem integral_add_mul_pow_four_general {m : Measure ℝ} [IsProbabilityMeasure m]
    (hm : MemLp id 4 m) (h1 : ∫ z, z ∂m = 0) (h2 : ∫ z, z ^ 2 ∂m = 1) (e d : ℝ) :
    ∫ z, (e + z * d) ^ 4 ∂m =
      e ^ 4 + 6 * (e ^ 2 * d ^ 2) + 4 * (e * d ^ 3) * (∫ z, z ^ 3 ∂m) +
        d ^ 4 * (∫ z, z ^ 4 ∂m) := by
  have h4 : MemLp id ((4 : ℕ) : ℝ≥0∞) m := by exact_mod_cast hm
  have hexp (z : ℝ) : (e + z * d) ^ 4 =
      e ^ 4 + (4 * e ^ 3 * d) * z + (6 * e ^ 2 * d ^ 2) * z ^ 2 +
        (4 * e * d ^ 3) * z ^ 3 + d ^ 4 * z ^ 4 := by ring
  simp_rw [hexp]
  have i0 : Integrable (fun _ : ℝ => e ^ 4) m := integrable_const _
  have i1 : Integrable (fun z : ℝ => (4 * e ^ 3 * d) * z) m :=
    (integrable_pow_of_memLp h4 (j := 1) (by norm_num) |>.congr (ae_of_all _ fun _ => by simp)
      |>.const_mul _)
  have i2 : Integrable (fun z : ℝ => (6 * e ^ 2 * d ^ 2) * z ^ 2) m :=
    (integrable_pow_of_memLp h4 (j := 2) (by norm_num)).const_mul _
  have i3 : Integrable (fun z : ℝ => (4 * e * d ^ 3) * z ^ 3) m :=
    (integrable_pow_of_memLp h4 (j := 3) (by norm_num)).const_mul _
  have i4 : Integrable (fun z : ℝ => d ^ 4 * z ^ 4) m :=
    (integrable_pow_of_memLp h4 (j := 4) le_rfl).const_mul _
  have s1 : Integrable (fun z : ℝ => e ^ 4 + (4 * e ^ 3 * d) * z) m := i0.add i1
  have s2 : Integrable (fun z : ℝ =>
      e ^ 4 + (4 * e ^ 3 * d) * z + (6 * e ^ 2 * d ^ 2) * z ^ 2) m := s1.add i2
  have s3 : Integrable (fun z : ℝ =>
      e ^ 4 + (4 * e ^ 3 * d) * z + (6 * e ^ 2 * d ^ 2) * z ^ 2 +
        (4 * e * d ^ 3) * z ^ 3) m := s2.add i3
  rw [integral_add s3 i4, integral_add s2 i3, integral_add s1 i2, integral_add i0 i1,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, h1, h2]
  ring

/-- Real-number induction step for the non-symmetric Bonami inequality:
`4 m₃ W ≤ 2 Z + 2 B Y` from `m₃² ≤ B` and `W² ≤ Z Y`, reducing the step to `X + 8 Z + 3 B Y ≤
C^(k + 1) (a₂ + b₂)²` whenever `max (3 B) 16 ≤ C`. -/
private theorem nonSymmetric_bonami_step_le {B C a₂ b₂ X Y Z W m₃ m₄ : ℝ} {k : ℕ}
    (hB : 0 ≤ B) (hC16 : 16 ≤ C) (hC3B : 3 * B ≤ C) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hX : X ≤ C ^ (k + 1) * a₂ ^ 2)
    (hYk : Y ≤ C ^ k * b₂ ^ 2) (hCS : Z ^ 2 ≤ X * Y) (hW : W ^ 2 ≤ Z * Y)
    (hm3 : m₃ ^ 2 ≤ B) (hm4 : m₄ ≤ B) :
    X + 6 * Z + 4 * W * m₃ + Y * m₄ ≤ C ^ (k + 1) * (a₂ + b₂) ^ 2 := by
  have hC0 : 0 ≤ C := by linarith
  have h4W : 4 * W * m₃ ≤ 2 * Z + 2 * B * Y := by
    have hsq : (4 * W * m₃) ^ 2 ≤ (2 * Z + 2 * B * Y) ^ 2 := by
      have h1 : (4 * W * m₃) ^ 2 = 16 * W ^ 2 * m₃ ^ 2 := by ring
      have h2 : 16 * W ^ 2 * m₃ ^ 2 ≤ 16 * (Z * Y) * B := by
        have hW0 : 0 ≤ W ^ 2 := sq_nonneg W
        have hZY : 0 ≤ Z * Y := mul_nonneg hZ hY
        have hm30 : 0 ≤ m₃ ^ 2 := sq_nonneg m₃
        calc 16 * W ^ 2 * m₃ ^ 2 ≤ 16 * (Z * Y) * m₃ ^ 2 := by gcongr
          _ ≤ 16 * (Z * Y) * B := by gcongr
      nlinarith [sq_nonneg (Z - B * Y)]
    nlinarith [sq_nonneg (4 * W * m₃), add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hZ)
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB) hY)]
  have h4Z : 4 * Z ≤ C ^ (k + 1) * a₂ * b₂ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    calc (4 * Z) ^ 2 = 16 * Z ^ 2 := by ring
      _ ≤ 16 * (X * Y) := by gcongr
      _ ≤ 16 * ((C ^ (k + 1) * a₂ ^ 2) * (C ^ k * b₂ ^ 2)) := by
          gcongr
      _ ≤ C * ((C ^ (k + 1) * a₂ ^ 2) * (C ^ k * b₂ ^ 2)) := by gcongr
      _ = (C ^ (k + 1) * a₂ * b₂) ^ 2 := by ring
  have h3BY : 3 * B * Y ≤ C ^ (k + 1) * b₂ ^ 2 := by
    calc 3 * B * Y ≤ C * Y := mul_le_mul_of_nonneg_right hC3B hY
      _ ≤ C * (C ^ k * b₂ ^ 2) := mul_le_mul_of_nonneg_left hYk hC0
      _ = C ^ (k + 1) * b₂ ^ 2 := by rw [pow_succ']; ring
  have hYm4 : Y * m₄ ≤ B * Y := by nlinarith
  nlinarith

private theorem integral_multilinearEval_pow_four_le_general_aux (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {B C : ℝ} (hB : 0 ≤ B) (hC16 : 16 ≤ C) (hC3B : 3 * B ≤ C)
    (hμ : ∀ i, IsStandardizedReasonable B (μ i)) (T : Finset ι) :
    ∀ (k : ℕ) (c : Finset ι → ℝ), (∀ S, ¬ S ⊆ T → c S = 0) → (∀ S, k < #S → c S = 0) →
      ∫ z, multilinearEval c z ^ 4 ∂Measure.pi μ ≤
        C ^ k * (∫ z, multilinearEval c z ^ 2 ∂Measure.pi μ) ^ 2 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro k c hc _
    simp only [multilinearEval_of_forall_nonempty fun S hS => hc S (by
      simpa [subset_empty, Finset.nonempty_iff_ne_empty] using hS), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    have : (1 : ℝ) ≤ C ^ k := one_le_pow₀ (by linarith)
    nlinarith [sq_nonneg (c ∅ ^ 2)]
  | insert a T _ ih =>
    intro k c hc hk
    have h4 (i : ι) : MemLp id 4 (μ i) := (hμ i).memLp_four
    have hint (c' : Finset ι → ℝ) {j : ℕ} (hj : j ≤ 4) :=
      integrable_multilinearEval_pow μ h4 c' hj
    set P := Measure.pi μ
    set E := multilinearEval (multilinearExpectCoeff c a)
    set D := multilinearEval (multilinearDerivCoeff c a)
    set m₃ := ∫ z, z ^ 3 ∂μ a
    set m₄ := ∫ z, z ^ 4 ∂μ a
    have hE4 : Integrable (fun v => E v ^ 4) P := hint _ le_rfl
    have hD4 : Integrable (fun v => D v ^ 4) P := hint _ le_rfl
    have hED : Integrable (fun v => E v ^ 2 * D v ^ 2) P := by
      refine ((hE4.add hD4).div_const 2).mono'
        ((((continuous_multilinearEval _).pow 2).mul
          ((continuous_multilinearEval _).pow 2)).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
      nlinarith [sq_nonneg (E v ^ 2 - D v ^ 2)]
    have hED3 : Integrable (fun v => E v * D v ^ 3) P := by
      refine ((hED.add hD4).div_const 2).mono'
        (((continuous_multilinearEval _).mul
          ((continuous_multilinearEval _).pow 3)).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
      rw [Real.norm_eq_abs, Pi.add_apply]
      have h1 : |E v * D v ^ 3| = |E v * D v| * D v ^ 2 := by
        rw [abs_mul, abs_pow, show |D v| ^ 3 = |D v| * |D v| ^ 2 by ring, sq_abs, ← mul_assoc,
          ← abs_mul]
      rw [h1]
      nlinarith [sq_nonneg (|E v * D v| - D v ^ 2), sq_abs (E v * D v),
        show (E v * D v) ^ 2 = E v ^ 2 * D v ^ 2 by ring]
    rw [← integral_integral_update μ (hint c (j := 4) le_rfl) a,
      ← integral_integral_update μ (hint c (j := 2) (by norm_num)) a]
    simp_rw [multilinearEval_update c a,
      integral_add_mul_pow_four_general (h4 a) (hμ a).integral_id (hμ a).integral_sq,
      integral_add_mul_sq ((h4 a).mono_exponent (by norm_num)) (hμ a).integral_id,
      (hμ a).integral_sq, mul_one]
    change ∫ v, E v ^ 4 + 6 * (E v ^ 2 * D v ^ 2) + 4 * (E v * D v ^ 3) * m₃ + D v ^ 4 * m₄ ∂P ≤
      C ^ k * (∫ v, E v ^ 2 + D v ^ 2 ∂P) ^ 2
    have hS1 : Integrable (fun v => E v ^ 4 + 6 * (E v ^ 2 * D v ^ 2)) P :=
      hE4.add (hED.const_mul 6)
    have hS2 : Integrable (fun v =>
        E v ^ 4 + 6 * (E v ^ 2 * D v ^ 2) + 4 * (E v * D v ^ 3) * m₃) P :=
      hS1.add ((hED3.const_mul 4).mul_const m₃)
    rw [integral_add hS2 (hD4.mul_const m₄), integral_add hS1 ((hED3.const_mul 4).mul_const m₃),
      integral_add hE4 (hED.const_mul 6), integral_mul_const, integral_mul_const,
      integral_const_mul, integral_const_mul,
      integral_add (hint _ (by norm_num)) (hint _ (by norm_num))]
    have hX := ih k _ (multilinearExpectCoeff_eq_zero_of_not_subset hc)
      (multilinearExpectCoeff_eq_zero_of_card_lt hk a)
    rcases k with _ | k
    · have hDz : ∀ v, D v = 0 := fun v => by
        simp [D, multilinearDerivCoeff_eq_zero_of_degree_zero hk a]
      have hDz' : ∀ v, multilinearEval (multilinearDerivCoeff c a) v = 0 := hDz
      simp only [hDz, hDz', zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
        zero_pow (by norm_num : 4 ≠ 0), mul_zero, zero_mul, add_zero, integral_zero, pow_zero,
        one_mul]
      simpa [E] using hX
    · have hCS := sq_integral_mul_le (f := fun v => E v ^ 2) (g := fun v => D v ^ 2) (P := P)
        (by simpa only [← pow_mul] using hE4) (by simpa only [← pow_mul] using hD4) hED
      have hW := sq_integral_mul_le (f := fun v => E v * D v) (g := fun v => D v ^ 2) (P := P)
        (by simpa only [mul_pow] using hED) (by simpa only [← pow_mul] using hD4)
        (hED3.congr (ae_of_all _ fun v => by ring))
      simp only [← pow_mul, mul_pow, show ∀ v : ι → ℝ, E v * D v * D v ^ 2 = E v * D v ^ 3
        from fun _ => by ring] at hCS hW
      exact nonSymmetric_bonami_step_le hB hC16 hC3B
        (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
        (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity) hX
        (ih k _ (multilinearDerivCoeff_eq_zero_of_not_subset hc)
          (multilinearDerivCoeff_eq_zero_of_card_lt hk a)) hCS hW
        (hμ a).sq_integral_pow_three_le (hμ a).integral_pow_four_le

/-- **Non-symmetric Bonami fourth-moment inequality**: if `z₁, …, zₙ` are independent centered
unit-variance `B`-reasonable random variables (with no symmetry assumption on third moments) and
`F` is a multilinear polynomial of degree at most `k`, then
`E[F(z)⁴] ≤ max(3 B, 16) ^ k · (∑_S F̂(S)²)²`. -/
theorem integral_multilinearEval_pow_four_le_of_reasonable (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {B : ℝ} (hB : 0 ≤ B)
    (hμ : ∀ i, IsStandardizedReasonable B (μ i)) {k : ℕ} {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) :
    ∫ z, multilinearEval c z ^ 4 ∂Measure.pi μ ≤ max (3 * B) 16 ^ k * (∑ S, c S ^ 2) ^ 2 := by
  rw [← integral_multilinearEval_sq μ (fun i => (hμ i).memLp_four)
    (fun i => (hμ i).integral_id) (fun i => (hμ i).integral_sq) c]
  exact integral_multilinearEval_pow_four_le_general_aux μ hB (le_max_right _ _)
    (le_max_left _ _) hμ univ k c (fun S hS => absurd (subset_univ S) hS) hc

end NonSymmetricBonami

/-! ### General product-space Lindeberg replacement invariance principle -/

section GeneralInvariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem isStandardizedReasonable_piecewise {B : ℝ} (s : Finset ι) {μ ν : ι → Measure ℝ}
    (hμ : ∀ i, IsStandardizedReasonable B (μ i)) (hν : ∀ i, IsStandardizedReasonable B (ν i))
    (i : ι) : IsStandardizedReasonable B (s.piecewise ν μ i) := by
  by_cases h : i ∈ s
  · rw [Finset.piecewise_eq_of_mem _ _ _ h]; exact hν i
  · rw [Finset.piecewise_eq_of_notMem _ _ _ h]; exact hμ i

/-- Third-moment bound on a formal partial derivative `D_t F` under `IsStandardizedReasonable B`. -/
private theorem integral_abs_multilinearDerivCoeff_pow_three_le_general (P : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] {B : ℝ} (hB : 0 ≤ B)
    (hP : ∀ i, IsStandardizedReasonable B (P i)) {k : ℕ} {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) (t : ι) :
    √B * ∫ z, |multilinearEval (multilinearDerivCoeff c t) z| ^ 3 ∂Measure.pi P ≤
      (√(max (3 * B) 16)) ^ k * multilinearInfluence c t ^ ((3 : ℝ) / 2) := by
  set R := max (3 * B) 16
  have hR16 : 16 ≤ R := le_max_right _ _
  have hR3B : 3 * B ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := by linarith
  have hBR : B ≤ R := by linarith
  set D := multilinearEval (multilinearDerivCoeff c t)
  set I := multilinearInfluence c t
  have hI0 : 0 ≤ I := multilinearInfluence_nonneg c t
  rcases k with _ | k
  · have hD0 := multilinearDerivCoeff_eq_zero_of_degree_zero hc t
    have hI : I = 0 := by
      simp only [I, multilinearInfluence_eq_sum_multilinearDerivCoeff_sq, hD0]; simp
    simp [D, hD0, hI]
  · have hm4 (i : ι) := (hP i).memLp_four
    have h2 : ∫ z, D z ^ 2 ∂Measure.pi P = I := by
      rw [integral_multilinearEval_sq P hm4 (fun i => (hP i).integral_id)
        (fun i => (hP i).integral_sq), ← multilinearInfluence_eq_sum_multilinearDerivCoeff_sq]
    have h4 : ∫ z, D z ^ 4 ∂Measure.pi P ≤ R ^ k * I ^ 2 := by
      have := integral_multilinearEval_pow_four_le_of_reasonable P hB hP
        (multilinearDerivCoeff_eq_zero_of_card_lt hc t)
      rwa [← multilinearInfluence_eq_sum_multilinearDerivCoeff_sq] at this
    have hD2 : Integrable (fun z => D z ^ 2) (Measure.pi P) :=
      integrable_multilinearEval_pow P hm4 _ (by norm_num)
    have hD4 : Integrable (fun z => D z ^ 4) (Measure.pi P) :=
      integrable_multilinearEval_pow P hm4 _ le_rfl
    have hD3 : Integrable (fun z => |D z| ^ 3) (Measure.pi P) :=
      integrable_abs_multilinearEval_pow P hm4 _ (by norm_num)
    have hCS := sq_integral_mul_le (P := Measure.pi P) (f := fun z => |D z|)
      (g := fun z => D z ^ 2) (by simpa using hD2) (by simpa only [← pow_mul] using hD4)
      (hD3.congr (ae_of_all _ fun z => by simp only; rw [← sq_abs (D z)]; ring))
    have h3 : ∫ z, |D z| * D z ^ 2 ∂Measure.pi P = ∫ z, |D z| ^ 3 ∂Measure.pi P := by
      congr 1 with z : 1; rw [← sq_abs (D z)]; ring
    simp only [sq_abs, ← pow_mul, Nat.reduceMul] at hCS
    rw [h3, h2] at hCS
    set M := ∫ z, |D z| ^ 3 ∂Measure.pi P
    have hM0 : 0 ≤ M := integral_nonneg fun _ => by positivity
    have hRpow : ((√R) ^ (k + 1) * I ^ ((3 : ℝ) / 2)) ^ 2 = R ^ (k + 1) * I ^ 3 := by
      rw [mul_pow, ← Real.rpow_mul_natCast hI0, ← pow_mul, mul_comm (k + 1) 2, pow_mul,
        Real.sq_sqrt hR0]
      norm_num
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [hRpow, mul_pow, Real.sq_sqrt hB]
    calc B * M ^ 2 ≤ R * (I * ∫ z, D z ^ 4 ∂Measure.pi P) :=
          mul_le_mul hBR hCS (sq_nonneg M) hR0
      _ ≤ R * (I * (R ^ k * I ^ 2)) := by gcongr
      _ = R ^ (k + 1) * I ^ 3 := by rw [pow_succ']; ring

variable (μ ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]

/-- **General `C³` Lindeberg Invariance Principle** for arbitrary (possibly asymmetric) standardized
`B`-reasonable product probability spaces: for `F` of degree at most `k` and `ψ` of class `C³` with
`|ψ'''| ≤ C`,
`|E_μ[ψ(F)] - E_ν[ψ(F)]| ≤ (C / 3) · (√max(3 B, 16)) ^ k · ∑_t Inf_t[F] ^ (3 / 2)`. -/
theorem abs_integral_comp_multilinearEval_sub_le_of_reasonable {B : ℝ} (hB : 0 ≤ B)
    (hμ : ∀ i, IsStandardizedReasonable B (μ i)) (hν : ∀ i, IsStandardizedReasonable B (ν i))
    {k : ℕ} {c : Finset ι → ℝ} (hc : ∀ S, k < #S → c S = 0) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    {C : ℝ} (hC : ∀ y, |iteratedDeriv 3 ψ y| ≤ C) :
    |∫ z, ψ (multilinearEval c z) ∂Measure.pi μ - ∫ z, ψ (multilinearEval c z) ∂Measure.pi ν| ≤
      C / 3 * (√(max (3 * B) 16)) ^ k * ∑ t, multilinearInfluence c t ^ ((3 : ℝ) / 2) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hint (s : Finset ι) :
      Integrable (fun z => ψ (multilinearEval c z)) (Measure.pi (s.piecewise ν μ)) := by
    have := isProbabilityMeasure_piecewise μ ν s
    exact integrable_comp_multilinearEval _
      (fun i => (isStandardizedReasonable_piecewise s hμ hν i).memLp_four) c (n := 2)
      (by norm_num) hψ hC
  have h1 (t : ι) (a b : ℝ) :
      |∫ s, ψ (a + s * b) ∂ν t - ∫ s, ψ (a + s * b) ∂μ t| ≤ C / 3 * √B * |b| ^ 3 := by
    have hstep := abs_integral_sub_integral_le_of_moments (n := 2)
      (by exact_mod_cast (hν t).memLp_four.mono_exponent (by norm_num))
      (by exact_mod_cast (hμ t).memLp_four.mono_exponent (by norm_num))
      (fun j hj => by
        interval_cases j
        · simp
        · simpa using (hν t).integral_id.trans (hμ t).integral_id.symm
        · rw [(hν t).integral_sq, (hμ t).integral_sq])
      hψ hC a b
    refine hstep.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (hν t).integral_abs_pow_three_le (hμ t).integral_abs_pow_three_le)
      (by positivity)).trans_eq ?_)
    rw [show (Nat.factorial (2 + 1) : ℝ) = 6 by norm_num [Nat.factorial]]; ring
  rw [mul_sum]
  refine abs_integral_pi_sub_le_sum μ ν _ fun s t ht => ?_
  have := isProbabilityMeasure_piecewise μ ν s
  have hPm := isStandardizedReasonable_piecewise s hμ hν
  rw [integral_pi_piecewise_insert_sub μ ν ht hint]
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _)
    ((integrable_abs_multilinearEval_pow _ (fun i => (hPm i).memLp_four) _ (j := 3)
      (by norm_num)).const_mul (C / 3 * √B))
    (ae_of_all _ fun v => by simp only [multilinearEval_update c t]; exact h1 t _ _))).trans ?_
  rw [integral_const_mul, mul_assoc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (integral_abs_multilinearDerivCoeff_pow_three_le_general _ hB hPm hc t)
    (by positivity : 0 ≤ C / 3)

/-- `∑_t Inf_t[F] ^ (3 / 2) ≤ √τ · k · ∑_{S ≠ ∅} F̂(S)²` for degree at most `k` and maximum
influence at most `τ`. -/
theorem sum_multilinearInfluence_rpow_three_halves_le {k : ℕ} {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) {τ : ℝ} (hτ : ∀ t, multilinearInfluence c t ≤ τ) :
    ∑ t, multilinearInfluence c t ^ ((3 : ℝ) / 2) ≤
      √τ * k * ∑ S with S ≠ ∅, c S ^ 2 := by
  have hk : ∑ S, (#S : ℝ) * c S ^ 2 ≤ k * ∑ S with S ≠ ∅, c S ^ 2 := by
    rw [mul_sum, sum_filter]
    refine sum_le_sum fun S _ => ?_
    split_ifs with hS
    · rcases le_or_gt #S k with h | h
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
      · rw [hc S h]; simp
    · rw [not_not.1 hS]; simp
  calc ∑ t, multilinearInfluence c t ^ ((3 : ℝ) / 2)
      ≤ ∑ t, √τ * multilinearInfluence c t := by
        refine sum_le_sum fun t _ => ?_
        have hI0 := multilinearInfluence_nonneg c t
        have hsplit : multilinearInfluence c t ^ ((3 : ℝ) / 2) =
            √(multilinearInfluence c t) * multilinearInfluence c t := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' hI0 (by norm_num)]
          norm_num
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hτ t)) hI0
    _ = √τ * ∑ S, (#S : ℝ) * c S ^ 2 := by rw [← mul_sum, sum_multilinearInfluence]
    _ ≤ √τ * (k * ∑ S with S ≠ ∅, c S ^ 2) := mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg τ)
    _ = _ := by ring

/-- **Max-influence `C³` Invariance Principle** for general standardized `B`-reasonable product
spaces: for `F` of degree at most `k` and every influence at most `τ ≥ 0`,
`|E_μ[ψ(F)] - E_ν[ψ(F)]| ≤ (C / 3) · k · (√max(3 B, 16)) ^ k · √τ · Var[F]`. -/
theorem abs_integral_comp_multilinearEval_sub_le_of_max_influence {B : ℝ} (hB : 0 ≤ B)
    (hμ : ∀ i, IsStandardizedReasonable B (μ i)) (hν : ∀ i, IsStandardizedReasonable B (ν i))
    {k : ℕ} {c : Finset ι → ℝ} (hc : ∀ S, k < #S → c S = 0) {τ : ℝ}
    (hτ : ∀ t, multilinearInfluence c t ≤ τ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) {C : ℝ}
    (hC : ∀ y, |iteratedDeriv 3 ψ y| ≤ C) :
    |∫ z, ψ (multilinearEval c z) ∂Measure.pi μ - ∫ z, ψ (multilinearEval c z) ∂Measure.pi ν| ≤
      C / 3 * k * (√(max (3 * B) 16)) ^ k * √τ * ∑ S with S ≠ ∅, c S ^ 2 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine (abs_integral_comp_multilinearEval_sub_le_of_reasonable μ ν hB hμ hν hc hψ hC).trans ?_
  have hsum := sum_multilinearInfluence_rpow_three_halves_le hc hτ
  calc C / 3 * (√(max (3 * B) 16)) ^ k * ∑ t, multilinearInfluence c t ^ ((3 : ℝ) / 2)
      ≤ C / 3 * (√(max (3 * B) 16)) ^ k * (√τ * k * ∑ S with S ≠ ∅, c S ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

private theorem nat_le_pow_two_mul_sqrt_max (B : ℝ) (k : ℕ) :
    (k : ℝ) ≤ (√(max (3 * B) 16)) ^ (2 * k) := by
  have h4 : (4 : ℝ) ≤ √(max (3 * B) 16) :=
    Real.le_sqrt_of_sq_le ((by norm_num : (4 : ℝ) ^ 2 ≤ 16).trans (le_max_right _ _))
  calc (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self.le
    _ ≤ (4 : ℝ) ^ k := by gcongr; norm_num
    _ ≤ (√(max (3 * B) 16)) ^ k := by gcongr
    _ ≤ (√(max (3 * B) 16)) ^ (2 * k) :=
        pow_le_pow_right₀ (by linarith) (by omega)

/-- **Lipschitz Invariance Principle** for general (possibly asymmetric) standardized `B`-reasonable
product spaces: if `F` has degree at most `k`, variance at most `1`, and every influence at most
`τ ≥ 0`, then for every `K`-Lipschitz `ψ : ℝ → ℝ`,
`|E_μ[ψ(F)] - E_ν[ψ(F)]| ≤ 10 · K · (√max(3 B, 16)) ^ k · τ ^ (1 / 6)`. -/
theorem abs_integral_comp_multilinearEval_sub_le_of_lipschitzWith_reasonable
    {B : ℝ} (hB : 0 ≤ B) (hμ : ∀ i, IsStandardizedReasonable B (μ i))
    (hν : ∀ i, IsStandardizedReasonable B (ν i)) {k : ℕ} {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) (hvar : ∑ S with S ≠ ∅, c S ^ 2 ≤ 1) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : ∀ t, multilinearInfluence c t ≤ τ) {ψ : ℝ → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ) :
    |∫ z, ψ (multilinearEval c z) ∂Measure.pi μ - ∫ z, ψ (multilinearEval c z) ∂Measure.pi ν| ≤
      10 * K * (√(max (3 * B) 16)) ^ k * τ ^ (1 / 6 : ℝ) := by
  set S := √(max (3 * B) 16)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  refine (abs_integral_comp_sub_le_of_lipschitzWith (X := multilinearEval c)
    (Y := multilinearEval c) (m := 3) (by norm_num) (τ := S ^ k * τ ^ (1 / 6 : ℝ))
    (by positivity) (fun φ C hφ hC => ⟨integrable_comp_multilinearEval μ
      (fun i => (hμ i).memLp_four) c (n := 2) (by norm_num) hφ hC, integrable_comp_multilinearEval ν
      (fun i => (hν i).memLp_four) c (n := 2) (by norm_num) hφ hC, ?_⟩) hψ).trans_eq
    (by norm_num; ring)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine (abs_integral_comp_multilinearEval_sub_le_of_max_influence μ ν hB hμ hν hc hτ hφ
    hC).trans ?_
  have hvar' : C / 3 * k * S ^ k * √τ * ∑ S' with S' ≠ ∅, c S' ^ 2 ≤ C / 3 * k * S ^ k * √τ := by
    exact mul_le_of_le_one_right (by positivity) hvar
  have hrpow : (τ ^ (1 / 6 : ℝ)) ^ 3 = √τ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ0]; norm_num
  have hk : (k : ℝ) * S ^ k / 3 ≤ (S ^ k) ^ 3 := by
    have h1 := nat_le_pow_two_mul_sqrt_max B k
    have h2 : (k : ℝ) * S ^ k ≤ S ^ (2 * k) * S ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : S ^ (2 * k) * S ^ k = (S ^ k) ^ 3 := by rw [← pow_add, ← pow_mul]; ring_nf
    linarith [show (0 : ℝ) ≤ (S ^ k) ^ 3 by positivity]
  calc C / 3 * k * S ^ k * √τ * ∑ S' with S' ≠ ∅, c S' ^ 2
      ≤ C / 3 * k * S ^ k * √τ := hvar'
    _ = C * ((k : ℝ) * S ^ k / 3 * √τ) := by ring
    _ ≤ C * ((S ^ k) ^ 3 * √τ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg τ)) hC0
    _ = C * (S ^ k * τ ^ (1 / 6 : ℝ)) ^ 3 := by rw [mul_pow, hrpow]

private theorem levy_arith_general (B : ℝ) (k : ℕ) {τ : ℝ} (hτ0 : 0 ≤ τ) :
    2 ^ (3 - 1) * ((3 : ℕ) + 1 : ℝ) ^ 3 * (k * (√(max (3 * B) 16)) ^ k * √τ / 3) ≤
      (4 * (√(max (3 * B) 16)) ^ k * τ ^ (1 / 8 : ℝ)) ^ (3 + 1) := by
  set S := √(max (3 * B) 16)
  have hS1 : 1 ≤ S :=
    Real.le_sqrt_of_sq_le ((by norm_num : (1 : ℝ) ^ 2 ≤ 16).trans (le_max_right _ _))
  have hS0 : 0 ≤ S := by linarith
  have hk : (k : ℝ) ≤ S ^ (3 * k) :=
    (nat_le_pow_two_mul_sqrt_max B k).trans (pow_le_pow_right₀ hS1 (by omega))
  have hrpow : (τ ^ (1 / 8 : ℝ)) ^ 4 = √τ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ0]; norm_num
  have hpow : (4 * S ^ k * τ ^ (1 / 8 : ℝ)) ^ (3 + 1) = 256 * S ^ (4 * k) * √τ := by
    rw [show 3 + 1 = 4 by rfl, mul_pow, mul_pow, hrpow, ← pow_mul, mul_comm k 4]
    norm_num
  rw [hpow]
  have h1 : (k : ℝ) * S ^ k ≤ S ^ (4 * k) := by
    calc (k : ℝ) * S ^ k ≤ S ^ (3 * k) * S ^ k := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = S ^ (4 * k) := by rw [← pow_add]; ring_nf
  have h2 : (k : ℝ) * S ^ k * √τ / 3 ≤ S ^ (4 * k) * √τ := by
    have := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg τ)
    linarith [show (0 : ℝ) ≤ S ^ (4 * k) * √τ by positivity]
  norm_num
  linarith

/-- **Lévy-distance Invariance Principle, upper bound** for general (possibly asymmetric)
standardized `B`-reasonable product spaces: with `δ = 4 · (√max(3 B, 16)) ^ k · τ ^ (1 / 8)`,
`Pr_μ[F ≤ u] ≤ Pr_ν[F ≤ u + δ] + δ`. -/
theorem measureReal_multilinearEval_le_le_add_of_reasonable {B : ℝ} (hB : 0 ≤ B)
    (hμ : ∀ i, IsStandardizedReasonable B (μ i)) (hν : ∀ i, IsStandardizedReasonable B (ν i))
    {k : ℕ} {c : Finset ι → ℝ} (hc : ∀ S, k < #S → c S = 0)
    (hvar : ∑ S with S ≠ ∅, c S ^ 2 ≤ 1) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : ∀ t, multilinearInfluence c t ≤ τ) (u : ℝ) :
    (Measure.pi μ).real {z | multilinearEval c z ≤ u} ≤
      (Measure.pi ν).real {z | multilinearEval c z ≤
          u + 4 * (√(max (3 * B) 16)) ^ k * τ ^ (1 / 8 : ℝ)} +
        4 * (√(max (3 * B) 16)) ^ k * τ ^ (1 / 8 : ℝ) :=
  measureReal_le_le_add_of_forall_contDiff (m := 3)
    (B := k * (√(max (3 * B) 16)) ^ k * √τ / 3)
    (continuous_multilinearEval c).aemeasurable (continuous_multilinearEval c).aemeasurable
    (fun φ C hφ hC => by
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
      refine (abs_integral_comp_multilinearEval_sub_le_of_max_influence μ ν hB hμ hν hc hτ hφ
        hC).trans ?_
      have := mul_le_of_le_one_right
        (show 0 ≤ C / 3 * k * (√(max (3 * B) 16)) ^ k * √τ by positivity) hvar
      linarith)
    (by positivity) (levy_arith_general B k hτ0) u

/-- **Lévy-distance Invariance Principle, lower bound** for general (possibly asymmetric)
standardized `B`-reasonable product spaces: with `δ = 4 · (√max(3 B, 16)) ^ k · τ ^ (1 / 8)`,
`Pr_ν[F ≤ u - δ] - δ ≤ Pr_μ[F ≤ u]`. -/
theorem measureReal_multilinearEval_le_sub_le_of_reasonable {B : ℝ} (hB : 0 ≤ B)
    (hμ : ∀ i, IsStandardizedReasonable B (μ i)) (hν : ∀ i, IsStandardizedReasonable B (ν i))
    {k : ℕ} {c : Finset ι → ℝ} (hc : ∀ S, k < #S → c S = 0)
    (hvar : ∑ S with S ≠ ∅, c S ^ 2 ≤ 1) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : ∀ t, multilinearInfluence c t ≤ τ) (u : ℝ) :
    (Measure.pi ν).real {z | multilinearEval c z ≤
          u - 4 * (√(max (3 * B) 16)) ^ k * τ ^ (1 / 8 : ℝ)} -
        4 * (√(max (3 * B) 16)) ^ k * τ ^ (1 / 8 : ℝ) ≤
      (Measure.pi μ).real {z | multilinearEval c z ≤ u} :=
  measureReal_le_sub_le_of_forall_contDiff (m := 3)
    (B := k * (√(max (3 * B) 16)) ^ k * √τ / 3)
    (continuous_multilinearEval c).aemeasurable (continuous_multilinearEval c).aemeasurable
    (fun φ C hφ hC => by
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
      refine (abs_integral_comp_multilinearEval_sub_le_of_max_influence μ ν hB hμ hν hc hτ hφ
        hC).trans ?_
      have := mul_le_of_le_one_right
        (show 0 ≤ C / 3 * k * (√(max (3 * B) 16)) ^ k * √τ by positivity) hvar
      linarith)
    (by positivity) (levy_arith_general B k hτ0) u

end GeneralInvariance

/-! ### Standardized `p`-biased Bernoulli distributions -/

/-- The **standardized `p`-biased two-point measure**: assigns mass `p` to `√((1 - p) / p)` and
mass `1 - p` to `-√(p / (1 - p))`. For `p ∈ (0, 1)`, this is a probability measure with mean `0`,
variance `1`, fourth moment at most `1 / (p (1 - p))`, and nonzero third moment when `p ≠ 1 / 2`. -/
noncomputable def biasedRademacher (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac (√((1 - p) / p)) +
    ENNReal.ofReal (1 - p) • Measure.dirac (-√(p / (1 - p)))

theorem isProbabilityMeasure_biasedRademacher {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (biasedRademacher p) := by
  constructor
  simp only [biasedRademacher, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- Expectation under `biasedRademacher p`. -/
theorem integral_biasedRademacher {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : ℝ → ℝ) :
    ∫ z, g z ∂biasedRademacher p =
      p * g (√((1 - p) / p)) + (1 - p) * g (-√(p / (1 - p))) := by
  have h1 : Integrable g (ENNReal.ofReal p • Measure.dirac (√((1 - p) / p))) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable g (ENNReal.ofReal (1 - p) • Measure.dirac (-√(p / (1 - p)))) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [biasedRademacher, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.2 hp1), smul_eq_mul, smul_eq_mul]

/-- For every `p ∈ (0, 1)`, `biasedRademacher p` is standardized `(1 / (p (1 - p)))`-reasonable. -/
theorem isStandardizedReasonable_biasedRademacher {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsStandardizedReasonable (1 / (p * (1 - p))) (biasedRademacher p) where
  memLp_four := by
    have := isProbabilityMeasure_biasedRademacher hp0.le hp1.le
    set M := max (√((1 - p) / p)) (√(p / (1 - p)))
    refine MemLp.of_bound aestronglyMeasurable_id M ?_
    have ha : |√((1 - p) / p)| ≤ M := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact le_max_left _ _
    have hb : |√(p / (1 - p))| ≤ M := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact le_max_right _ _
    rw [ae_iff, biasedRademacher]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero]
    have hms : MeasurableSet {x : ℝ | ¬ ‖id x‖ ≤ M} :=
      (measurableSet_le continuous_norm.measurable measurable_const).compl
    have h1 : Measure.dirac (√((1 - p) / p)) {x : ℝ | ¬ ‖id x‖ ≤ M} = 0 := by
      rw [Measure.dirac_apply' _ hms, Set.indicator_of_notMem (by simp [Real.norm_eq_abs, ha])]
    have h2 : Measure.dirac (-√(p / (1 - p))) {x : ℝ | ¬ ‖id x‖ ≤ M} = 0 := by
      rw [Measure.dirac_apply' _ hms, Set.indicator_of_notMem (by simp [Real.norm_eq_abs, hb])]
    exact ⟨Or.inr h1, Or.inr h2⟩
  integral_id := by
    rw [integral_biasedRademacher hp0.le hp1.le]
    have h1 : 0 < 1 - p := sub_pos.2 hp1
    have ha : p * √((1 - p) / p) = √(p * (1 - p)) := by
      have hp' : √p ≠ 0 := (Real.sqrt_pos.2 hp0).ne'
      calc p * √((1 - p) / p)
          = (√p * √p) * (√(1 - p) / √p) := by rw [Real.mul_self_sqrt hp0.le, Real.sqrt_div h1.le]
        _ = √p * √(1 - p) := by field_simp
        _ = √(p * (1 - p)) := (Real.sqrt_mul hp0.le _).symm
    have hb : (1 - p) * √(p / (1 - p)) = √(p * (1 - p)) := by
      have h1' : √(1 - p) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
      calc (1 - p) * √(p / (1 - p))
          = (√(1 - p) * √(1 - p)) * (√p / √(1 - p)) := by
            rw [Real.mul_self_sqrt h1.le, Real.sqrt_div hp0.le]
        _ = √p * √(1 - p) := by field_simp
        _ = √(p * (1 - p)) := (Real.sqrt_mul hp0.le _).symm
    linarith
  integral_sq := by
    rw [integral_biasedRademacher hp0.le hp1.le]
    have h1 : 0 < 1 - p := sub_pos.2 hp1
    rw [neg_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp; ring
  integral_pow_four_le := by
    rw [integral_biasedRademacher hp0.le hp1.le]
    have h1 : 0 < 1 - p := sub_pos.2 hp1
    have h4a : √((1 - p) / p) ^ 4 = ((1 - p) / p) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
    have h4b : (-√(p / (1 - p))) ^ 4 = (p / (1 - p)) ^ 2 := by
      rw [neg_pow, show Even 4 by decide |>.neg_one_pow, one_mul,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
    rw [h4a, h4b]
    have hEq : p * ((1 - p) / p) ^ 2 + (1 - p) * (p / (1 - p)) ^ 2 =
        (1 - 3 * p + 3 * p ^ 2) / (p * (1 - p)) := by
      field_simp; ring
    rw [hEq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith

/-- For `p ∈ (0, 1)` with `p ≠ 1 / 2`, the third moment of `biasedRademacher p` is nonzero. -/
theorem integral_pow_three_biasedRademacher_ne_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hpne : p ≠ 1 / 2) : ∫ z, z ^ 3 ∂biasedRademacher p ≠ 0 := by
  rw [integral_biasedRademacher hp0.le hp1.le]
  have h1 : 0 < 1 - p := sub_pos.2 hp1
  have ha : √((1 - p) / p) ^ 3 = ((1 - p) / p) * √((1 - p) / p) := by
    rw [pow_succ, Real.sq_sqrt (by positivity)]
  have hb : (-√(p / (1 - p))) ^ 3 = -((p / (1 - p)) * √(p / (1 - p))) := by
    rw [neg_pow, show Odd 3 by decide |>.neg_one_pow, pow_succ, Real.sq_sqrt (by positivity)]
    ring
  rw [ha, hb]
  have hr1 : p * ((1 - p) / p * √((1 - p) / p)) = (1 - p) * √((1 - p) / p) := by
    field_simp
  have hr2 : (1 - p) * -((p / (1 - p)) * √(p / (1 - p))) = -(p * √(p / (1 - p))) := by
    field_simp
  rw [hr1, hr2]
  have hpos : 0 < √(p * (1 - p)) := Real.sqrt_pos.2 (by positivity)
  have hmul : ((1 - p) * √((1 - p) / p) + -(p * √(p / (1 - p)))) * √(p * (1 - p)) =
      (1 - 2 * p) * (1 - p + p) := by
    have hm1 : √((1 - p) / p) * √(p * (1 - p)) = 1 - p := by
      rw [← Real.sqrt_mul (by positivity)]
      have : (1 - p) / p * (p * (1 - p)) = (1 - p) ^ 2 := by field_simp
      rw [this, Real.sqrt_sq h1.le]
    have hm2 : √(p / (1 - p)) * √(p * (1 - p)) = p := by
      rw [← Real.sqrt_mul (by positivity)]
      have : p / (1 - p) * (p * (1 - p)) = p ^ 2 := by field_simp
      rw [this, Real.sqrt_sq hp0.le]
    linear_combination (1 - p) * hm1 - p * hm2
  intro hzero
  rw [hzero, zero_mul] at hmul
  have : 1 - 2 * p = 0 := by linarith
  exact hpne (by linarith)

end ProbabilityTheory

/-! ## Part 2: Boolean cube to Gaussian space, clipping transfer, and Majority Is Stablest -/

namespace Cslib.BitString

open ProbabilityTheory

/-- Uniform random signs are standardized `1`-reasonable. -/
theorem isStandardizedReasonable_rademacher : IsStandardizedReasonable 1 rademacher where
  memLp_four := hasInvarianceMoments_rademacher.memLp_four
  integral_id := hasInvarianceMoments_rademacher.integral_id
  integral_sq := hasInvarianceMoments_rademacher.integral_sq
  integral_pow_four_le := by rw [integral_rademacher]; norm_num

/-! ### Exact correspondence between Boolean and Gaussian noise stability -/

section BooleanGaussianCorrespondence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gaussian expectation of the multilinear Fourier extension of `f` equals `𝔼 x, f x`. -/
theorem integral_multilinearEval_fourierCoeff_gaussian (f : (ι → Bool) → ℝ) :
    ∫ z, multilinearEval (fourierCoeff f) z ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      𝔼 x, f x := by
  rw [integral_multilinearEval (fun _ => gaussianReal 0 1)
    (fun _ => isStandardizedReasonable_gaussianReal.memLp_four)
    (fun _ => isStandardizedReasonable_gaussianReal.integral_id)
    (fun _ => isStandardizedReasonable_gaussianReal.integral_sq), fourierCoeff_empty]

/-- **Exact Boolean–Gaussian two-function noise correlation identity**: for `|ρ| ≤ 1`, the
correlated Gaussian expectation of the multilinear Fourier extensions of `f` and `g` equals the
Boolean correlation `𝔼 x, f x * noiseOp ρ g x`. -/
theorem integral_mul_correlatedGaussianPi_multilinearEval_fourierCoeff {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (f g : (ι → Bool) → ℝ) :
    ∫ p, multilinearEval (fourierCoeff f) p.1 * multilinearEval (fourierCoeff g) p.2
        ∂correlatedGaussianPi ι ρ =
      𝔼 x, f x * noiseOp ρ g x := by
  have hmem (h : (ι → Bool) → ℝ) :
      MemLp (multilinearEval (fourierCoeff h)) 2
        (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    exact_mod_cast memLp_multilinearEval (fun _ : ι => gaussianReal 0 1) (p := 2) two_ne_zero
      (fun _ => isStandardizedReasonable_gaussianReal.memLp_four.mono_exponent (by norm_num))
      (fourierCoeff h)
  rw [← integral_mul_gaussianNoiseOp hρ (hmem f) (hmem g)]
  have hU (z : ι → ℝ) : gaussianNoiseOp ρ (multilinearEval (fourierCoeff g)) z =
      multilinearEval (fun S => ρ ^ #S * fourierCoeff g S) z := by
    rw [show multilinearEval (fourierCoeff g) =
        fun x => ∑ S : Finset ι, fourierCoeff g S * ∏ i ∈ S, x i from
      funext (multilinearEval_def _), gaussianNoiseOp_sum_mul_prod, multilinearEval_def]
    refine sum_congr rfl fun S _ => by ring
  simp_rw [hU]
  rw [integral_multilinearEval_mul (fun _ => gaussianReal 0 1)
    (fun _ => isStandardizedReasonable_gaussianReal.memLp_four)
    (fun _ => isStandardizedReasonable_gaussianReal.integral_id)
    (fun _ => isStandardizedReasonable_gaussianReal.integral_sq), expect_mul_noiseOp_eq_sum]
  refine sum_congr rfl fun S _ => by ring

/-- **Exact Boolean–Gaussian noise stability identity**: for `|ρ| ≤ 1`, the Gaussian noise
stability of the multilinear Fourier extension of `f` equals `noiseStability ρ f`. -/
theorem gaussianNoiseStability_multilinearEval_fourierCoeff {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (f : (ι → Bool) → ℝ) :
    gaussianNoiseStability ρ (multilinearEval (fourierCoeff f)) = noiseStability ρ f := by
  simpa only [gaussianNoiseStability, noiseStability] using
    integral_mul_correlatedGaussianPi_multilinearEval_fourierCoeff hρ f f

end BooleanGaussianCorrespondence

/-! ### Clipping to `[0, 1]` and the `2`-Lipschitz quadratic truncation identity -/

/-- Orthogonal projection (clamping) of a real number onto `[0, 1]`. -/
def unitClip (t : ℝ) : ℝ := max 0 (min 1 t)

/-- The `2`-Lipschitz quadratic truncation functional `χ(t) = 2 t · unitClip t - (unitClip t)²`,
which satisfies `(t - unitClip t)² = t² - χ(t)` for every `t : ℝ` and `χ(t) = t²` on `[0, 1]`. -/
def unitClipQuad (t : ℝ) : ℝ := 2 * t * unitClip t - unitClip t ^ 2

theorem unitClip_mem_Icc (t : ℝ) : unitClip t ∈ Set.Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem unitClip_eq_self {t : ℝ} (ht : t ∈ Set.Icc 0 1) : unitClip t = t := by
  simp only [unitClip, min_eq_right ht.2, max_eq_right ht.1]

@[fun_prop]
theorem continuous_unitClip : Continuous unitClip := by
  unfold unitClip; fun_prop

theorem sq_sub_unitClipQuad (t : ℝ) : (t - unitClip t) ^ 2 = t ^ 2 - unitClipQuad t := by
  simp only [unitClipQuad]; ring

theorem unitClipQuad_eq_sq {t : ℝ} (ht : t ∈ Set.Icc 0 1) : unitClipQuad t = t ^ 2 := by
  rw [unitClipQuad, unitClip_eq_self ht]; ring

private theorem unitClipQuad_mono_and_le {a b : ℝ} (hab : a ≤ b) :
    0 ≤ unitClipQuad b - unitClipQuad a ∧ unitClipQuad b - unitClipQuad a ≤ 2 * (b - a) := by
  have heval (t : ℝ) :
      (t ≤ 0 → unitClipQuad t = 0) ∧
      (0 ≤ t → t ≤ 1 → unitClipQuad t = t ^ 2) ∧
      (1 ≤ t → unitClipQuad t = 2 * t - 1) := by
    refine ⟨fun h => ?_, fun h0 h1 => unitClipQuad_eq_sq ⟨h0, h1⟩, fun h => ?_⟩
    · have : unitClip t = 0 := by
        simp only [unitClip, min_eq_right (h.trans zero_le_one), max_eq_left h]
      simp [unitClipQuad, this]
    · have : unitClip t = 1 := by
        simp only [unitClip, min_eq_left h, max_eq_right zero_le_one]
      simp [unitClipQuad, this]
  rcases le_or_gt a 0 with ha0 | ha0
  · rw [(heval a).1 ha0, sub_zero]
    rcases le_or_gt b 0 with hb0 | hb0
    · rw [(heval b).1 hb0]; constructor <;> linarith
    · rcases le_or_gt b 1 with hb1 | hb1
      · rw [(heval b).2.1 hb0.le hb1]; constructor <;> nlinarith
      · rw [(heval b).2.2 hb1.le]; constructor <;> nlinarith
  · rcases le_or_gt a 1 with ha1 | ha1
    · rw [(heval a).2.1 ha0.le ha1]
      rcases le_or_gt b 1 with hb1 | hb1
      · rw [(heval b).2.1 (ha0.le.trans hab) hb1]; constructor <;> nlinarith
      · rw [(heval b).2.2 hb1.le]; constructor <;> nlinarith [sq_nonneg (1 - a)]
    · rw [(heval a).2.2 ha1.le, (heval b).2.2 (ha1.le.trans hab)]
      constructor <;> linarith

/-- `unitClipQuad` is `2`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_unitClipQuad : LipschitzWith 2 unitClipQuad := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  rcases le_total a b with hab | hba
  · obtain ⟨h0, h2⟩ := unitClipQuad_mono_and_le hab
    rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 hab)]
    exact h2
  · obtain ⟨h0, h2⟩ := unitClipQuad_mono_and_le hba
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 hba)]
    exact h2

section ClippingDistance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem expect_sub_expect_sq_le_one_of_mem_Icc {f : (ι → Bool) → ℝ}
    (hf01 : ∀ x, f x ∈ Set.Icc 0 1) : 𝔼 x, (f x - 𝔼 y, f y) ^ 2 ≤ 1 := by
  have hmean0 : 0 ≤ 𝔼 y, f y := Finset.expect_nonneg fun y _ => (hf01 y).1
  have hmean1 : 𝔼 y, f y ≤ 1 :=
    (expect_le_expect fun y _ => (hf01 y).2).trans_eq (Fintype.expect_const _)
  calc 𝔼 x, (f x - 𝔼 y, f y) ^ 2 ≤ 𝔼 _x : ι → Bool, (1 : ℝ) := by
        refine expect_le_expect fun x _ => ?_
        have hlo : -1 ≤ f x - 𝔼 y, f y := by linarith [(hf01 x).1]
        have hhi : f x - 𝔼 y, f y ≤ 1 := by linarith [(hf01 x).2]
        nlinarith
    _ = 1 := Fintype.expect_const _

/-- **Exact `L²` clipping distance identity**: for any `f : (ι → Bool) → [0, 1]`, the squared `L²`
distance between its Gaussian multilinear extension `F` and `unitClip ∘ F` equals
`𝔼_x [unitClipQuad (f x)] - E_γ[unitClipQuad (F z)]`. -/
theorem integral_sq_sub_unitClip_multilinearEval_eq {f : (ι → Bool) → ℝ}
    (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    ∫ z, (multilinearEval (fourierCoeff f) z -
          unitClip (multilinearEval (fourierCoeff f) z)) ^ 2
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      (𝔼 x, unitClipQuad (f x)) -
        ∫ z, unitClipQuad (multilinearEval (fourierCoeff f) z)
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  set γn := Measure.pi fun _ : ι => gaussianReal 0 1
  set F := multilinearEval (fourierCoeff f)
  have hF2 : Integrable (fun z => F z ^ 2) γn :=
    integrable_multilinearEval_pow _ (fun _ => isStandardizedReasonable_gaussianReal.memLp_four)
      _ (by norm_num)
  have hχ : Integrable (fun z => unitClipQuad (F z)) γn := by
    have hF1 : Integrable (fun z => |F z|) γn :=
      integrable_abs_multilinearEval_pow _
        (fun _ => isStandardizedReasonable_gaussianReal.memLp_four) _ (by norm_num)
        |>.congr (ae_of_all _ fun _ => pow_one _)
    refine (hF1.const_mul 2 |>.add (integrable_const 1)).mono'
      (lipschitzWith_unitClipQuad.continuous.comp
        (continuous_multilinearEval _)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    have hlip := lipschitzWith_unitClipQuad.dist_le_mul (F z) 0
    have h0 : unitClipQuad 0 = 0 := by simp [unitClipQuad, unitClip]
    rw [Real.dist_eq, Real.dist_eq, h0, sub_zero, sub_zero, NNReal.coe_ofNat] at hlip
    linarith
  simp_rw [sq_sub_unitClipQuad]
  rw [integral_sub hF2 hχ,
    integral_multilinearEval_sq_of_hasInvarianceMoments _
      (fun _ => hasInvarianceMoments_gaussianReal),
    ← expect_sq_eq_sum_fourierCoeff_sq]
  congr 1
  exact expect_congr rfl fun x _ => (unitClipQuad_eq_sq (hf01 x)).symm

/-- **Low-degree Gaussian clipping distance bound**: for `f : (ι → Bool) → [0, 1]` of degree at
most `k` and every influence at most `τ ≥ 0`,
`E_γ[(F(z) - unitClip (F(z)))²] ≤ 18 · 2ᵏ · τ^(1 / 4)`. -/
theorem integral_sq_sub_unitClip_le_of_totalDegree_le {f : (ι → Bool) → ℝ}
    (hf01 : ∀ x, f x ∈ Set.Icc 0 1) {k : ℕ} (hdeg : totalDegree f ≤ k) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : ∀ i, influence i f ≤ τ) :
    ∫ z, (multilinearEval (fourierCoeff f) z -
          unitClip (multilinearEval (fourierCoeff f) z)) ^ 2
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      18 * 2 ^ k * τ ^ (1 / 4 : ℝ) := by
  rw [integral_sq_sub_unitClip_multilinearEval_eq hf01]
  have h := abs_expect_comp_sub_integral_comp_multilinearEval_le_of_lipschitzWith
    (fun _ : ι => gaussianReal 0 1) (fun _ => hasInvarianceMoments_gaussianReal) hdeg
    (expect_sub_expect_sq_le_one_of_mem_Icc hf01) hτ0 hτ lipschitzWith_unitClipQuad
  refine (le_abs_self _).trans (h.trans_eq ?_)
  norm_num

/-- **Noise-smoothed Gaussian clipping distance bound**: for `f : (ι → Bool) → [0, 1]`,
`0 ≤ δ ≤ 1 / 20`, `0 ≤ τ ≤ 1`, and every `(1 - δ)`-stable influence at most `τ`,
`E_γ[(T_{1 - δ} f(z) - unitClip (T_{1 - δ} f(z)))²] ≤ 30 · τ^(δ / 3)`. -/
theorem integral_sq_sub_unitClip_noiseOp_le {f : (ι → Bool) → ℝ} (hf01 : ∀ x, f x ∈ Set.Icc 0 1)
    {τ δ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 20)
    (hτ : ∀ i, stableInfluence (1 - δ) i f ≤ τ) :
    ∫ z, (multilinearEval (fourierCoeff (noiseOp (1 - δ) f)) z -
          unitClip (multilinearEval (fourierCoeff (noiseOp (1 - δ) f)) z)) ^ 2
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      30 * τ ^ (δ / 3) := by
  have hmem : ∀ x, noiseOp (1 - δ) f x ∈ Set.Icc 0 1 := fun x => by
    refine ⟨noiseOp_nonneg (by linarith) (by linarith) (fun y => (hf01 y).1) x, ?_⟩
    have h1 := noiseOp_nonneg (ρ := 1 - δ) (by linarith) (by linarith)
      (g := fun y => 1 - f y) (fun y => sub_nonneg.2 (hf01 y).2) x
    rw [noiseOp_sub, noiseOp_const] at h1
    linarith
  rw [integral_sq_sub_unitClip_multilinearEval_eq hmem]
  have h := abs_expect_comp_noiseOp_sub_integral_comp_multilinearEval_le_of_lipschitzWith
    (fun _ : ι => gaussianReal 0 1) (fun _ => hasInvarianceMoments_gaussianReal)
    (expect_sub_expect_sq_le_one_of_mem_Icc hf01) hτ0 hτ1 hδ0 hδ hτ lipschitzWith_unitClipQuad
  refine (le_abs_self _).trans (h.trans_eq ?_)
  norm_num

end ClippingDistance

/-! ### Stability transfer through Gaussian clipping -/

section StabilityTransfer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Comparing correlated expectations of Gaussian multilinear extensions to their `[0, 1]`-clipped
versions in terms of `L²` clipping error. -/
private theorem abs_expect_mul_noiseOp_sub_clipped_le {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (f : (ι → Bool) → ℝ) {g : (ι → Bool) → ℝ} (hg01 : ∀ x, g x ∈ Set.Icc 0 1) :
    |(𝔼 x, f x * noiseOp ρ g x) -
        ∫ p, unitClip (multilinearEval (fourierCoeff f) p.1) *
            unitClip (multilinearEval (fourierCoeff g) p.2) ∂correlatedGaussianPi ι ρ| ≤
      √(∫ z, (multilinearEval (fourierCoeff f) z -
            unitClip (multilinearEval (fourierCoeff f) z)) ^ 2
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) +
      √(∫ z, (multilinearEval (fourierCoeff g) z -
            unitClip (multilinearEval (fourierCoeff g) z)) ^ 2
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) := by
  set γn := Measure.pi fun _ : ι => gaussianReal 0 1
  set Cρ := correlatedGaussianPi ι ρ
  set F := multilinearEval (fourierCoeff f)
  set G := multilinearEval (fourierCoeff g)
  set Hf := fun z => unitClip (F z)
  set Hg := fun z => unitClip (G z)
  rw [← integral_mul_correlatedGaussianPi_multilinearEval_fourierCoeff hρ f g]
  have hmp1 := measurePreserving_fst_correlatedGaussianPi ι ρ
  have hmp2 := measurePreserving_snd_correlatedGaussianPi ι hρ
  have hF_m2 : MemLp F 2 γn := by
    exact_mod_cast memLp_multilinearEval _ (p := 2) two_ne_zero
      (fun _ => isStandardizedReasonable_gaussianReal.memLp_four.mono_exponent (by norm_num)) _
  have hG_m2 : MemLp G 2 γn := by
    exact_mod_cast memLp_multilinearEval _ (p := 2) two_ne_zero
      (fun _ => isStandardizedReasonable_gaussianReal.memLp_four.mono_exponent (by norm_num)) _
  have hHf_m2 : MemLp Hf 2 γn :=
    MemLp.of_bound (continuous_unitClip.comp (continuous_multilinearEval _)).aestronglyMeasurable 1
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (unitClip_mem_Icc _).1]; exact (unitClip_mem_Icc _).2)
  have hHg_m2 : MemLp Hg 2 γn :=
    MemLp.of_bound (continuous_unitClip.comp (continuous_multilinearEval _)).aestronglyMeasurable 1
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (unitClip_mem_Icc _).1]; exact (unitClip_mem_Icc _).2)
  have hFG_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => F p.1 * G p.2) Cρ :=
    (hF_m2.comp_measurePreserving hmp1).integrable_mul (hG_m2.comp_measurePreserving hmp2)
  have hH_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => Hf p.1 * Hg p.2) Cρ :=
    (hHf_m2.comp_measurePreserving hmp1).integrable_mul (hHg_m2.comp_measurePreserving hmp2)
  have hT1_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => (F p.1 - Hf p.1) * G p.2) Cρ :=
    ((hF_m2.sub hHf_m2).comp_measurePreserving hmp1).integrable_mul
      (hG_m2.comp_measurePreserving hmp2)
  have hT2_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => Hf p.1 * (G p.2 - Hg p.2)) Cρ :=
    (hHf_m2.comp_measurePreserving hmp1).integrable_mul
      ((hG_m2.sub hHg_m2).comp_measurePreserving hmp2)
  have hsplit : (∫ p, F p.1 * G p.2 ∂Cρ) - ∫ p, Hf p.1 * Hg p.2 ∂Cρ =
      (∫ p, (F p.1 - Hf p.1) * G p.2 ∂Cρ) + ∫ p, Hf p.1 * (G p.2 - Hg p.2) ∂Cρ := by
    rw [← integral_sub hFG_int hH_int, ← integral_add hT1_int hT2_int]
    refine integral_congr_ae (ae_of_all _ fun p => by ring)
  have hG2_le : ∫ z, G z ^ 2 ∂γn ≤ 1 := by
    rw [integral_multilinearEval_sq_of_hasInvarianceMoments _
      (fun _ => hasInvarianceMoments_gaussianReal), ← expect_sq_eq_sum_fourierCoeff_sq]
    exact (expect_le_expect fun x _ => by
      nlinarith [(hg01 x).1, (hg01 x).2]).trans_eq (Fintype.expect_const _)
  have hHf2_le : ∫ z, Hf z ^ 2 ∂γn ≤ 1 :=
    (integral_mono hHf_m2.integrable_sq (integrable_const 1) fun z => by
      nlinarith [(unitClip_mem_Icc (F z)).1, (unitClip_mem_Icc (F z)).2]).trans_eq (by simp)
  have hCS1 : |∫ p, (F p.1 - Hf p.1) * G p.2 ∂Cρ| ≤ √(∫ z, (F z - Hf z) ^ 2 ∂γn) := by
    have hcs := sq_integral_mul_le (P := Cρ)
      (f := fun p => F p.1 - Hf p.1) (g := fun p => G p.2)
      (hmp1.integrable_comp_of_integrable (hF_m2.sub hHf_m2).integrable_sq)
      (hmp2.integrable_comp_of_integrable hG_m2.integrable_sq) hT1_int
    have heq1 : ∫ p, (F p.1 - Hf p.1) ^ 2 ∂Cρ = ∫ z, (F z - Hf z) ^ 2 ∂γn := by
      conv_rhs => dsimp only [γn]; rw [← hmp1.map_eq]
      rw [integral_map hmp1.aemeasurable
        (by rw [hmp1.map_eq]; exact (hF_m2.sub hHf_m2).integrable_sq.aestronglyMeasurable)]
    have heq2 : ∫ p, G p.2 ^ 2 ∂Cρ = ∫ z, G z ^ 2 ∂γn := by
      conv_rhs => dsimp only [γn]; rw [← hmp2.map_eq]
      rw [integral_map hmp2.aemeasurable
        (by rw [hmp2.map_eq]; exact hG_m2.integrable_sq.aestronglyMeasurable)]
    rw [heq1, heq2] at hcs
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    exact hcs.trans (mul_le_of_le_one_right (integral_nonneg fun _ => sq_nonneg _) hG2_le)
  have hCS2 : |∫ p, Hf p.1 * (G p.2 - Hg p.2) ∂Cρ| ≤ √(∫ z, (G z - Hg z) ^ 2 ∂γn) := by
    have hcs := sq_integral_mul_le (P := Cρ)
      (f := fun p => Hf p.1) (g := fun p => G p.2 - Hg p.2)
      (hmp1.integrable_comp_of_integrable hHf_m2.integrable_sq)
      (hmp2.integrable_comp_of_integrable (hG_m2.sub hHg_m2).integrable_sq) hT2_int
    have heq1 : ∫ p, Hf p.1 ^ 2 ∂Cρ = ∫ z, Hf z ^ 2 ∂γn := by
      conv_rhs => dsimp only [γn]; rw [← hmp1.map_eq]
      rw [integral_map hmp1.aemeasurable
        (by rw [hmp1.map_eq]; exact hHf_m2.integrable_sq.aestronglyMeasurable)]
    have heq2 : ∫ p, (G p.2 - Hg p.2) ^ 2 ∂Cρ = ∫ z, (G z - Hg z) ^ 2 ∂γn := by
      conv_rhs => dsimp only [γn]; rw [← hmp2.map_eq]
      rw [integral_map hmp2.aemeasurable
        (by rw [hmp2.map_eq]; exact (hG_m2.sub hHg_m2).integrable_sq.aestronglyMeasurable)]
    rw [heq1, heq2] at hcs
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    exact hcs.trans (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) hHf2_le)
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hCS1 hCS2)

private theorem abs_mean_sub_clipped_mean_le (f : (ι → Bool) → ℝ) :
    |(𝔼 x, f x) -
        ∫ z, unitClip (multilinearEval (fourierCoeff f) z)
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1)| ≤
      √(∫ z, (multilinearEval (fourierCoeff f) z -
            unitClip (multilinearEval (fourierCoeff f) z)) ^ 2
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) := by
  set γn := Measure.pi fun _ : ι => gaussianReal 0 1
  set F := multilinearEval (fourierCoeff f)
  have hF_m2 : MemLp F 2 γn := by
    exact_mod_cast memLp_multilinearEval _ (p := 2) two_ne_zero
      (fun _ => isStandardizedReasonable_gaussianReal.memLp_four.mono_exponent (by norm_num)) _
  have hH_m2 : MemLp (fun z => unitClip (F z)) 2 γn :=
    MemLp.of_bound (continuous_unitClip.comp (continuous_multilinearEval _)).aestronglyMeasurable 1
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (unitClip_mem_Icc _).1]; exact (unitClip_mem_Icc _).2)
  rw [← integral_multilinearEval_fourierCoeff_gaussian f]
  simpa using LipschitzWith.id.abs_integral_comp_sub_le_sqrt hF_m2 hH_m2

/-- General positive-correlation Boolean correlation upper bound in terms of Gaussian clipping
error (`ρ ∈ [0, 1]`). -/
theorem expect_mul_noiseOp_le_gaussianQuadrant_add_clip_err {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : (ι → Bool) → ℝ) {g : (ι → Bool) → ℝ} (hg01 : ∀ x, g x ∈ Set.Icc 0 1) :
    𝔼 x, f x * noiseOp ρ g x ≤
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) +
        2 * √(∫ z, (multilinearEval (fourierCoeff f) z -
              unitClip (multilinearEval (fourierCoeff f) z)) ^ 2
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) +
        2 * √(∫ z, (multilinearEval (fourierCoeff g) z -
              unitClip (multilinearEval (fourierCoeff g) z)) ^ 2
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) := by
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1⟩
  have hB := integral_mul_correlatedGaussianPi_le_gaussianQuadrant hρ0 hρ1
    (continuous_unitClip.comp (continuous_multilinearEval (fourierCoeff f))).measurable
    (continuous_unitClip.comp (continuous_multilinearEval (fourierCoeff g))).measurable
    (fun z => unitClip_mem_Icc _) (fun z => unitClip_mem_Icc _)
  simp only [Function.comp_apply] at hB
  have hclip := abs_expect_mul_noiseOp_sub_clipped_le hρ f hg01
  have hQ := abs_gaussianQuadrant_sub_le hρ
    (∫ z, unitClip (multilinearEval (fourierCoeff f) z)
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1))
    (∫ z, unitClip (multilinearEval (fourierCoeff g) z)
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1))
    (𝔼 x, f x) (𝔼 x, g x)
  have hmf := abs_mean_sub_clipped_mean_le f
  have hmg := abs_mean_sub_clipped_mean_le g
  rw [abs_sub_comm] at hmf hmg
  linarith [le_abs_self ((𝔼 x, f x * noiseOp ρ g x) -
      ∫ p, unitClip (multilinearEval (fourierCoeff f) p.1) *
        unitClip (multilinearEval (fourierCoeff g) p.2) ∂correlatedGaussianPi ι ρ),
    le_abs_self (gaussianQuadrant ρ
      (∫ z, unitClip (multilinearEval (fourierCoeff f) z)
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1))
      (∫ z, unitClip (multilinearEval (fourierCoeff g) z)
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) -
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x))]

/-- General negative-correlation Boolean correlation lower bound in terms of Gaussian clipping
error (`ρ ∈ [-1, 0]`). -/
theorem gaussianQuadrant_sub_clip_err_le_expect_mul_noiseOp {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 0)
    (f : (ι → Bool) → ℝ) {g : (ι → Bool) → ℝ} (hg01 : ∀ x, g x ∈ Set.Icc 0 1) :
    gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) -
        2 * √(∫ z, (multilinearEval (fourierCoeff f) z -
              unitClip (multilinearEval (fourierCoeff f) z)) ^ 2
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) -
        2 * √(∫ z, (multilinearEval (fourierCoeff g) z -
              unitClip (multilinearEval (fourierCoeff g) z)) ^ 2
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) ≤
      𝔼 x, f x * noiseOp ρ g x := by
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨hρ0, by linarith⟩
  have hB := gaussianQuadrant_le_integral_mul_correlatedGaussianPi hρ0 hρ1
    (continuous_unitClip.comp (continuous_multilinearEval (fourierCoeff f))).measurable
    (continuous_unitClip.comp (continuous_multilinearEval (fourierCoeff g))).measurable
    (fun z => unitClip_mem_Icc _) (fun z => unitClip_mem_Icc _)
  simp only [Function.comp_apply] at hB
  have hclip := abs_expect_mul_noiseOp_sub_clipped_le hρ f hg01
  have hQ := abs_gaussianQuadrant_sub_le hρ
    (𝔼 x, f x) (𝔼 x, g x)
    (∫ z, unitClip (multilinearEval (fourierCoeff f) z)
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1))
    (∫ z, unitClip (multilinearEval (fourierCoeff g) z)
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1))
  have hmf := abs_mean_sub_clipped_mean_le f
  have hmg := abs_mean_sub_clipped_mean_le g
  linarith [neg_le_of_abs_le hclip,
    le_abs_self (gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) -
      gaussianQuadrant ρ
        (∫ z, unitClip (multilinearEval (fourierCoeff f) z)
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1))
        (∫ z, unitClip (multilinearEval (fourierCoeff g) z)
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1)))]

end StabilityTransfer

/-! ### Low-degree positive- and negative-correlation Boolean stability bounds -/

section LowDegreeStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Low-degree two-function positive-correlation upper bound** (`ρ ∈ [0, 1]`): for
`f, g : (ι → Bool) → [0, 1]` of degree at most `k` with every influence at most `τ ≥ 0`,
`𝔼_x [f(x) T_ρ g(x)] ≤ Λ_ρ(𝔼 f, 𝔼 g) + 4 √(18 · 2ᵏ · τ^(1 / 4))`. -/
theorem expect_mul_noiseOp_le_gaussianQuadrant_of_totalDegree_le {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) {f g : (ι → Bool) → ℝ} (hf01 : ∀ x, f x ∈ Set.Icc 0 1)
    (hg01 : ∀ x, g x ∈ Set.Icc 0 1) {k : ℕ} (hfdeg : totalDegree f ≤ k) (hgdeg : totalDegree g ≤ k)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hfτ : ∀ i, influence i f ≤ τ) (hgτ : ∀ i, influence i g ≤ τ) :
    𝔼 x, f x * noiseOp ρ g x ≤
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) + 4 * √(18 * 2 ^ k * τ ^ (1 / 4 : ℝ)) := by
  have h := expect_mul_noiseOp_le_gaussianQuadrant_add_clip_err hρ0 hρ1 f hg01
  have h1 := Real.sqrt_le_sqrt (integral_sq_sub_unitClip_le_of_totalDegree_le hf01 hfdeg hτ0 hfτ)
  have h2 := Real.sqrt_le_sqrt (integral_sq_sub_unitClip_le_of_totalDegree_le hg01 hgdeg hτ0 hgτ)
  linarith

/-- **Low-degree two-function negative-correlation lower bound** (`ρ ∈ [-1, 0]`): for
`f, g : (ι → Bool) → [0, 1]` of degree at most `k` with every influence at most `τ ≥ 0`,
`Λ_ρ(𝔼 f, 𝔼 g) - 4 √(18 · 2ᵏ · τ^(1 / 4)) ≤ 𝔼_x [f(x) T_ρ g(x)]`. -/
theorem gaussianQuadrant_le_expect_mul_noiseOp_of_totalDegree_le {ρ : ℝ} (hρ0 : -1 ≤ ρ)
    (hρ1 : ρ ≤ 0) {f g : (ι → Bool) → ℝ} (hf01 : ∀ x, f x ∈ Set.Icc 0 1)
    (hg01 : ∀ x, g x ∈ Set.Icc 0 1) {k : ℕ} (hfdeg : totalDegree f ≤ k) (hgdeg : totalDegree g ≤ k)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hfτ : ∀ i, influence i f ≤ τ) (hgτ : ∀ i, influence i g ≤ τ) :
    gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) - 4 * √(18 * 2 ^ k * τ ^ (1 / 4 : ℝ)) ≤
      𝔼 x, f x * noiseOp ρ g x := by
  have h := gaussianQuadrant_sub_clip_err_le_expect_mul_noiseOp hρ0 hρ1 f hg01
  have h1 := Real.sqrt_le_sqrt (integral_sq_sub_unitClip_le_of_totalDegree_le hf01 hfdeg hτ0 hfτ)
  have h2 := Real.sqrt_le_sqrt (integral_sq_sub_unitClip_le_of_totalDegree_le hg01 hgdeg hτ0 hgτ)
  linarith

/-- **Low-degree positive-correlation noise stability upper bound** (`ρ ∈ [0, 1]`): for
`f : (ι → Bool) → [0, 1]` of degree at most `k` and every influence at most `τ ≥ 0`,
`Stab_ρ[f] ≤ Λ_ρ(𝔼 f, 𝔼 f) + 4 √(18 · 2ᵏ · τ^(1 / 4))`. -/
theorem noiseStability_le_gaussianQuadrant_of_totalDegree_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (ι → Bool) → ℝ} (hf01 : ∀ x, f x ∈ Set.Icc 0 1) {k : ℕ} (hdeg : totalDegree f ≤ k)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∀ i, influence i f ≤ τ) :
    noiseStability ρ f ≤
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) + 4 * √(18 * 2 ^ k * τ ^ (1 / 4 : ℝ)) :=
  expect_mul_noiseOp_le_gaussianQuadrant_of_totalDegree_le hρ0 hρ1 hf01 hf01 hdeg hdeg hτ0 hτ hτ

/-- **Low-degree negative-correlation noise stability lower bound** (`ρ ∈ [-1, 0]`): for
`f : (ι → Bool) → [0, 1]` of degree at most `k` and every influence at most `τ ≥ 0`,
`Λ_ρ(𝔼 f, 𝔼 f) - 4 √(18 · 2ᵏ · τ^(1 / 4)) ≤ Stab_ρ[f]`. -/
theorem gaussianQuadrant_le_noiseStability_of_totalDegree_le {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 0)
    {f : (ι → Bool) → ℝ} (hf01 : ∀ x, f x ∈ Set.Icc 0 1) {k : ℕ} (hdeg : totalDegree f ≤ k)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∀ i, influence i f ≤ τ) :
    gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) - 4 * √(18 * 2 ^ k * τ ^ (1 / 4 : ℝ)) ≤
      noiseStability ρ f :=
  gaussianQuadrant_le_expect_mul_noiseOp_of_totalDegree_le hρ0 hρ1 hf01 hf01 hdeg hdeg hτ0 hτ hτ

end LowDegreeStability

/-! ### Noise-smoothing perturbation and Majority Is Stablest -/

section MajorityIsStablest

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem one_sub_pow_le_mul {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    1 - (1 - δ) ^ m ≤ m * δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow0 : 0 ≤ (1 - δ) ^ m := pow_nonneg (by linarith) m
    have hpow1 : (1 - δ) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ, Nat.cast_succ]
    nlinarith

private theorem nat_mul_pow_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (m : ℝ) * r ^ m ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  rw [le_div_iff₀ h1r]
  rcases m with _ | m
  · simp
  · have hgeom : (m + 1 : ℝ) * r ^ (m + 1) * (1 - r) ≤ 1 := by
      have h1 : (m + 1 : ℝ) * (1 - r) * r ^ m ≤ 1 := by
        have hsum : (∑ j ∈ range (m + 1), (1 - r) * r ^ j) = 1 - r ^ (m + 1) := by
          rw [← mul_sum, geom_sum_eq hr1.ne]
          have : r - 1 ≠ 0 := by linarith
          field_simp; ring
        have hterm : (m + 1 : ℝ) * ((1 - r) * r ^ m) ≤ ∑ j ∈ range (m + 1), (1 - r) * r ^ j := by
          calc (m + 1 : ℝ) * ((1 - r) * r ^ m)
              = ∑ _j ∈ range (m + 1), (1 - r) * r ^ m := by simp
            _ ≤ ∑ j ∈ range (m + 1), (1 - r) * r ^ j :=
                sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one hr0 hr1.le (Nat.lt_succ_iff.1 (mem_range.1 hj))) h1r.le
        have : 0 ≤ r ^ (m + 1) := pow_nonneg hr0 _
        linarith
      calc (m + 1 : ℝ) * r ^ (m + 1) * (1 - r)
          = r * ((m + 1 : ℝ) * (1 - r) * r ^ m) := by rw [pow_succ]; ring
        _ ≤ 1 * 1 := mul_le_mul hr1.le h1 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    simpa [Nat.cast_succ] using hgeom

/-- **Noise-smoothing perturbation of noise stability**: for every `|ρ| < 1` and `0 ≤ δ ≤ 1`,
`|Stab_ρ[f] - Stab_ρ[T_{1 - δ} f]| ≤ (2 δ / (1 - |ρ|)) · Var[f]`. -/
theorem abs_noiseStability_sub_noiseStability_noiseOp_le {ρ δ : ℝ} (hρ : |ρ| < 1) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (f : (ι → Bool) → ℝ) :
    |noiseStability ρ f - noiseStability ρ (noiseOp (1 - δ) f)| ≤
      2 * δ / (1 - |ρ|) * 𝔼 x, (f x - 𝔼 y, f y) ^ 2 := by
  rw [noiseStability_eq_sum, noiseStability_eq_sum, expect_sub_expect_sq_eq_sum_fourierCoeff_sq,
    ← sum_sub_distrib, mul_sum]
  have h1r : 0 < 1 - |ρ| := sub_pos.2 hρ
  calc |∑ S : Finset ι, (ρ ^ #S * fourierCoeff f S ^ 2 -
          ρ ^ #S * fourierCoeff (noiseOp (1 - δ) f) S ^ 2)|
      ≤ ∑ S : Finset ι, |ρ ^ #S * fourierCoeff f S ^ 2 -
          ρ ^ #S * fourierCoeff (noiseOp (1 - δ) f) S ^ 2| := abs_sum_le_sum_abs _ _
    _ = ∑ S with S ≠ ∅, |ρ ^ #S * (1 - (1 - δ) ^ (2 * #S)) * fourierCoeff f S ^ 2| := by
        rw [sum_filter]
        refine sum_congr rfl fun S _ => ?_
        rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm #S 2]
        split_ifs with hS
        · congr 1; ring
        · rw [not_not.1 hS]; simp
    _ ≤ ∑ S with S ≠ ∅, 2 * δ / (1 - |ρ|) * fourierCoeff f S ^ 2 := by
        refine sum_le_sum fun S _ => ?_
        rw [abs_mul, abs_mul, abs_pow,
          abs_of_nonneg (sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))),
          abs_of_nonneg (sq_nonneg (fourierCoeff f S))]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 := one_sub_pow_le_mul hδ0 hδ1 (2 * #S)
        have h2 := nat_mul_pow_le_inv_one_sub (abs_nonneg ρ) hρ #S
        calc |ρ| ^ #S * (1 - (1 - δ) ^ (2 * #S))
            ≤ |ρ| ^ #S * ((2 * #S : ℕ) * δ) :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg _) _)
          _ = 2 * δ * ((#S : ℝ) * |ρ| ^ #S) := by push_cast; ring
          _ ≤ 2 * δ * (1 / (1 - |ρ|)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * δ / (1 - |ρ|) := by ring

/-- **Quantitative Majority Is Stablest** (`0 ≤ ρ < 1`): for `f : (ι → Bool) → [0, 1]` with
`0 ≤ δ ≤ 1 / 20`, `0 ≤ τ ≤ 1`, and `∀ i, Inf_i^{(1 - δ)}[f] ≤ τ`,
`Stab_ρ[f] ≤ Λ_ρ(𝔼 f, 𝔼 f) + 2 δ / (1 - ρ) + 4 √(30 · τ^(δ / 3))`. -/
theorem noiseStability_le_gaussianQuadrant_of_stableInfluence_le {ρ δ τ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 20) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {f : (ι → Bool) → ℝ} (hf01 : ∀ x, f x ∈ Set.Icc 0 1)
    (hτ : ∀ i, stableInfluence (1 - δ) i f ≤ τ) :
    noiseStability ρ f ≤
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) + 2 * δ / (1 - ρ) + 4 * √(30 * τ ^ (δ / 3)) := by
  have hρabs : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hpert := abs_noiseStability_sub_noiseStability_noiseOp_le hρabs hδ0 (by linarith) f
  rw [abs_of_nonneg hρ0] at hpert
  have hvar := expect_sub_expect_sq_le_one_of_mem_Icc hf01
  have hpert' : noiseStability ρ f - noiseStability ρ (noiseOp (1 - δ) f) ≤ 2 * δ / (1 - ρ) :=
    (le_abs_self _).trans (hpert.trans (mul_le_of_le_one_right (by positivity) hvar))
  have hg01 : ∀ x, noiseOp (1 - δ) f x ∈ Set.Icc 0 1 := fun x => by
    refine ⟨noiseOp_nonneg (by linarith) (by linarith) (fun y => (hf01 y).1) x, ?_⟩
    have h1 := noiseOp_nonneg (ρ := 1 - δ) (by linarith) (by linarith)
      (g := fun y => 1 - f y) (fun y => sub_nonneg.2 (hf01 y).2) x
    rw [noiseOp_sub, noiseOp_const] at h1
    linarith
  have hmean : 𝔼 x, noiseOp (1 - δ) f x = 𝔼 x, f x := by
    rw [← fourierCoeff_empty, fourierCoeff_noiseOp, card_empty, pow_zero, one_mul,
      fourierCoeff_empty]
  have htr :=
    expect_mul_noiseOp_le_gaussianQuadrant_add_clip_err hρ0 hρ1.le (noiseOp (1 - δ) f) hg01
  have hclip := Real.sqrt_le_sqrt (integral_sq_sub_unitClip_noiseOp_le hf01 hτ0 hτ1 hδ0 hδ hτ)
  change noiseStability ρ (noiseOp (1 - δ) f) ≤ _ at htr
  rw [hmean] at htr
  linarith

/-- **Quantitative Negative-Correlation Majority Is Stablest** (`-1 < ρ ≤ 0`): for
`f : (ι → Bool) → [0, 1]` with `0 ≤ δ ≤ 1 / 20`, `0 ≤ τ ≤ 1`, and `∀ i, Inf_i^{(1 - δ)}[f] ≤ τ`,
`Λ_ρ(𝔼 f, 𝔼 f) - 2 δ / (1 + ρ) - 4 √(30 · τ^(δ / 3)) ≤ Stab_ρ[f]`. -/
theorem gaussianQuadrant_le_noiseStability_of_stableInfluence_le {ρ δ τ : ℝ} (hρ0 : -1 < ρ)
    (hρ1 : ρ ≤ 0) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 20) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {f : (ι → Bool) → ℝ} (hf01 : ∀ x, f x ∈ Set.Icc 0 1)
    (hτ : ∀ i, stableInfluence (1 - δ) i f ≤ τ) :
    gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) - 2 * δ / (1 + ρ) - 4 * √(30 * τ ^ (δ / 3)) ≤
      noiseStability ρ f := by
  have hρabs : |ρ| < 1 := abs_lt.2 ⟨hρ0, by linarith⟩
  have hpert := abs_noiseStability_sub_noiseStability_noiseOp_le hρabs hδ0 (by linarith) f
  rw [abs_of_nonpos hρ1, sub_neg_eq_add] at hpert
  have hvar := expect_sub_expect_sq_le_one_of_mem_Icc hf01
  have hpert' : noiseStability ρ (noiseOp (1 - δ) f) - noiseStability ρ f ≤ 2 * δ / (1 + ρ) := by
    rw [abs_sub_comm] at hpert
    exact (le_abs_self _).trans
      (hpert.trans (mul_le_of_le_one_right (div_nonneg (by positivity) (by linarith)) hvar))
  have hg01 : ∀ x, noiseOp (1 - δ) f x ∈ Set.Icc 0 1 := fun x => by
    refine ⟨noiseOp_nonneg (by linarith) (by linarith) (fun y => (hf01 y).1) x, ?_⟩
    have h1 := noiseOp_nonneg (ρ := 1 - δ) (by linarith) (by linarith)
      (g := fun y => 1 - f y) (fun y => sub_nonneg.2 (hf01 y).2) x
    rw [noiseOp_sub, noiseOp_const] at h1
    linarith
  have hmean : 𝔼 x, noiseOp (1 - δ) f x = 𝔼 x, f x := by
    rw [← fourierCoeff_empty, fourierCoeff_noiseOp, card_empty, pow_zero, one_mul,
      fourierCoeff_empty]
  have htr :=
    gaussianQuadrant_sub_clip_err_le_expect_mul_noiseOp hρ0.le hρ1 (noiseOp (1 - δ) f) hg01
  have hclip := Real.sqrt_le_sqrt (integral_sq_sub_unitClip_noiseOp_le hf01 hτ0 hτ1 hδ0 hδ hτ)
  change _ ≤ noiseStability ρ (noiseOp (1 - δ) f) at htr
  rw [hmean] at htr
  linarith

private theorem exists_delta_tau_small {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ τ : ℝ, 0 < δ ∧ δ ≤ 1 / 20 ∧ 0 < τ ∧ τ ≤ 1 ∧
      2 * δ / r + 4 * √(30 * τ ^ (δ / 3)) ≤ ε := by
  let δ := min (1 / 20) (ε * r / 4)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ20 : δ ≤ 1 / 20 := min_le_left _ _
  have hδ_err : 2 * δ / r ≤ ε / 2 := by
    rw [div_le_iff₀ hr]
    linarith [min_le_right (1 / 20 : ℝ) (ε * r / 4)]
  let a := min (1 : ℝ) (ε ^ 2 / 1920)
  have ha0 : 0 < a := lt_min zero_lt_one (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  let τ := a ^ (3 / δ)
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos ha0 _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one ha0.le ha1 (by positivity)
  have hpow : τ ^ (δ / 3) = a := by
    dsimp only [τ]
    rw [← Real.rpow_mul ha0.le]
    have : 3 / δ * (δ / 3) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hsqrt : 4 * √(30 * τ ^ (δ / 3)) ≤ ε / 2 := by
    rw [hpow]
    have hsq : 30 * a ≤ (ε / 8) ^ 2 := by
      have hae : a ≤ ε ^ 2 / 1920 := min_le_right _ _
      linarith [show (ε / 8) ^ 2 = ε ^ 2 / 64 by ring]
    have hle : √(30 * a) ≤ ε / 8 :=
      (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  exact ⟨δ, τ, hδ0, hδ20, hτ0, hτ1, by linarith⟩

/-- **Majority Is Stablest** (`0 ≤ ρ < 1`, `[0, 1]`-valued): for every `0 ≤ ρ < 1` and `ε > 0`,
there exists `τ > 0` such that every `[0, 1]`-valued function on any finite Boolean cube whose
coordinates all have influence at most `τ` satisfies `Stab_ρ[f] ≤ Λ_ρ(𝔼 f, 𝔼 f) + ε`. -/
theorem majorityIsStablest {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (κ : Type*) [Fintype κ] [DecidableEq κ] (f : (κ → Bool) → ℝ),
      (∀ x, f x ∈ Set.Icc 0 1) → (∀ i, influence i f ≤ τ) →
      noiseStability ρ f ≤ gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) + ε := by
  obtain ⟨δ, τ, hδ0, hδ20, hτ0, hτ1, hsum⟩ := exists_delta_tau_small (sub_pos.2 hρ1) hε
  refine ⟨τ, hτ0, fun κ _ _ f hf01 hinf => ?_⟩
  have hstab (i : κ) : stableInfluence (1 - δ) i f ≤ τ := by
    have hle := stableInfluence_mono (ρ := 1 - δ) (ρ' := 1) (by linarith) (by linarith) i f
    rw [stableInfluence_one] at hle
    exact hle.trans (hinf i)
  exact (noiseStability_le_gaussianQuadrant_of_stableInfluence_le hρ0 hρ1 hδ0.le hδ20 hτ0.le hτ1
    hf01 hstab).trans (by linarith)

/-- **Negative-Correlation Majority Is Stablest** (`-1 < ρ ≤ 0`, `[0, 1]`-valued): for every
`-1 < ρ ≤ 0` and `ε > 0`, there exists `τ > 0` such that every `[0, 1]`-valued function on any
finite Boolean cube whose coordinates all have influence at most `τ` satisfies
`Λ_ρ(𝔼 f, 𝔼 f) - ε ≤ Stab_ρ[f]`. -/
theorem majorityIsLeastStable {ρ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (κ : Type*) [Fintype κ] [DecidableEq κ] (f : (κ → Bool) → ℝ),
      (∀ x, f x ∈ Set.Icc 0 1) → (∀ i, influence i f ≤ τ) →
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) - ε ≤ noiseStability ρ f := by
  obtain ⟨δ, τ, hδ0, hδ20, hτ0, hτ1, hsum⟩ :=
    exists_delta_tau_small (show 0 < 1 + ρ by linarith) hε
  refine ⟨τ, hτ0, fun κ _ _ f hf01 hinf => ?_⟩
  have hstab (i : κ) : stableInfluence (1 - δ) i f ≤ τ := by
    have hle := stableInfluence_mono (ρ := 1 - δ) (ρ' := 1) (by linarith) (by linarith) i f
    rw [stableInfluence_one] at hle
    exact hle.trans (hinf i)
  exact le_trans (by linarith)
    (gaussianQuadrant_le_noiseStability_of_stableInfluence_le hρ0 hρ1 hδ0.le hδ20 hτ0.le hτ1
      hf01 hstab)

private theorem fourierCoeff_affine_half {F : (ι → Bool) → ℝ} {S : Finset ι} (hS : S ≠ ∅) :
    fourierCoeff (fun x => (F x + 1) / 2) S = fourierCoeff F S / 2 := by
  have h1 : fourierCoeff (fun _ : ι → Bool => (1 : ℝ)) S = 0 := by
    rw [fourierCoeff_const]; simp [hS]
  have hsplit : (fun x => (F x + 1) / 2) = fun x => (1 / 2 : ℝ) * (F x + 1) := by
    funext x; ring
  rw [hsplit, fourierCoeff_const_mul, fourierCoeff_add, h1, add_zero]; ring

private theorem influence_affine_half (F : (ι → Bool) → ℝ) (i : ι) :
    influence i (fun x => (F x + 1) / 2) = influence i F / 4 := by
  rw [influence_eq_sum_fourierCoeff_sq, influence_eq_sum_fourierCoeff_sq, sum_div]
  refine sum_congr rfl fun S hS => ?_
  have hne : S ≠ ∅ := by
    rintro rfl
    simp at hS
  rw [fourierCoeff_affine_half hne]; ring

omit [Fintype ι] [DecidableEq ι] in
private theorem totalDegree_affine_half_le [Finite ι] {F : (ι → Bool) → ℝ} {k : ℕ}
    (hdeg : totalDegree F ≤ k) : totalDegree (fun x => (F x + 1) / 2) ≤ k := by
  let _ := Fintype.ofFinite ι
  classical
  rw [totalDegree_le_iff_fourierCoeff_eq_zero] at hdeg ⊢
  intro S hS
  have hne : S ≠ ∅ := by
    rintro rfl
    simp at hS
  rw [fourierCoeff_affine_half hne, hdeg S hS, zero_div]

private theorem expect_affine_half {F : (ι → Bool) → ℝ} (hmean : 𝔼 x, F x = 0) :
    𝔼 x, (F x + 1) / 2 = 1 / 2 := by
  rw [← expect_div, expect_add_distrib, hmean, zero_add, Fintype.expect_const]

private theorem noiseStability_eq_four_mul_affine_half_sub_one (ρ : ℝ) {F : (ι → Bool) → ℝ}
    (hmean : 𝔼 x, F x = 0) :
    noiseStability ρ F = 4 * noiseStability ρ (fun x => (F x + 1) / 2) - 1 := by
  rw [noiseStability_eq_sum, noiseStability_eq_sum]
  have hsplit (g : (ι → Bool) → ℝ) :
      ∑ S : Finset ι, ρ ^ #S * fourierCoeff g S ^ 2 =
        fourierCoeff g ∅ ^ 2 + ∑ S with S ≠ ∅, ρ ^ #S * fourierCoeff g S ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (mem_univ ∅)]
    simp [Finset.filter_ne']
  have hf0 : fourierCoeff F ∅ = 0 := by rw [fourierCoeff_empty, hmean]
  have hg0 : fourierCoeff (fun x => (F x + 1) / 2) ∅ = 1 / 2 := by
    rw [fourierCoeff_empty, expect_affine_half hmean]
  rw [hsplit F, hsplit (fun x => (F x + 1) / 2), hf0, hg0]
  have hsum : ∑ S with S ≠ ∅, 4 * (ρ ^ #S * fourierCoeff (fun x => (F x + 1) / 2) S ^ 2) =
      ∑ S with S ≠ ∅, ρ ^ #S * fourierCoeff F S ^ 2 := by
    refine sum_congr rfl fun S hS => ?_
    simp only [mem_filter, mem_univ, true_and] at hS
    rw [fourierCoeff_affine_half hS]; ring
  rw [mul_add, mul_sum, hsum]
  ring

/-- **Low-degree balanced `[-1, 1]`-valued positive-correlation bound** (`0 ≤ ρ ≤ 1`):
`Stab_ρ[F] ≤ 1 - (2 / π) arccos ρ + 16 √(18 · 2ᵏ · (τ / 4)^(1 / 4))`. -/
theorem noiseStability_le_of_totalDegree_le_of_mem_Icc_neg_one_one {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) {F : (ι → Bool) → ℝ} (hF11 : ∀ x, F x ∈ Set.Icc (-1) 1) (hmean : 𝔼 x, F x = 0)
    {k : ℕ} (hdeg : totalDegree F ≤ k) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∀ i, influence i F ≤ τ) :
    noiseStability ρ F ≤
      1 - 2 / π * arccos ρ + 16 * √(18 * 2 ^ k * (τ / 4) ^ (1 / 4 : ℝ)) := by
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1⟩
  let f : (ι → Bool) → ℝ := fun x => (F x + 1) / 2
  have hf01 (x : ι → Bool) : f x ∈ Set.Icc 0 1 :=
    ⟨by dsimp only [f]; linarith [(hF11 x).1], by dsimp only [f]; linarith [(hF11 x).2]⟩
  have hfmean : 𝔼 x, f x = 1 / 2 := expect_affine_half hmean
  have hfτ (i : ι) : influence i f ≤ τ / 4 := by
    rw [influence_affine_half]; linarith [hτ i]
  have hb := noiseStability_le_gaussianQuadrant_of_totalDegree_le hρ0 hρ1 hf01
    (totalDegree_affine_half_le hdeg) (by positivity) hfτ
  rw [hfmean, gaussianQuadrant_half_half hρ] at hb
  rw [noiseStability_eq_four_mul_affine_half_sub_one ρ hmean]
  have hpi : 4 * (1 / 2 - arccos ρ / (2 * π)) - 1 = 1 - 2 / π * arccos ρ := by ring
  linarith

/-- **Low-degree balanced `[-1, 1]`-valued negative-correlation bound** (`-1 ≤ ρ ≤ 0`):
`1 - (2 / π) arccos ρ - 16 √(18 · 2ᵏ · (τ / 4)^(1 / 4)) ≤ Stab_ρ[F]`. -/
theorem le_noiseStability_of_totalDegree_le_of_mem_Icc_neg_one_one {ρ : ℝ} (hρ0 : -1 ≤ ρ)
    (hρ1 : ρ ≤ 0) {F : (ι → Bool) → ℝ} (hF11 : ∀ x, F x ∈ Set.Icc (-1) 1) (hmean : 𝔼 x, F x = 0)
    {k : ℕ} (hdeg : totalDegree F ≤ k) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∀ i, influence i F ≤ τ) :
    1 - 2 / π * arccos ρ - 16 * √(18 * 2 ^ k * (τ / 4) ^ (1 / 4 : ℝ)) ≤
      noiseStability ρ F := by
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨hρ0, by linarith⟩
  let f : (ι → Bool) → ℝ := fun x => (F x + 1) / 2
  have hf01 (x : ι → Bool) : f x ∈ Set.Icc 0 1 :=
    ⟨by dsimp only [f]; linarith [(hF11 x).1], by dsimp only [f]; linarith [(hF11 x).2]⟩
  have hfmean : 𝔼 x, f x = 1 / 2 := expect_affine_half hmean
  have hfτ (i : ι) : influence i f ≤ τ / 4 := by
    rw [influence_affine_half]; linarith [hτ i]
  have hb := gaussianQuadrant_le_noiseStability_of_totalDegree_le hρ0 hρ1 hf01
    (totalDegree_affine_half_le hdeg) (by positivity) hfτ
  rw [hfmean, gaussianQuadrant_half_half hρ] at hb
  rw [noiseStability_eq_four_mul_affine_half_sub_one ρ hmean]
  have hpi : 4 * (1 / 2 - arccos ρ / (2 * π)) - 1 = 1 - 2 / π * arccos ρ := by ring
  linarith

/-- **Majority Is Stablest for balanced Boolean functions** (`0 ≤ ρ < 1`): for every `0 ≤ ρ < 1`
and `ε > 0`, there exists `τ > 0` such that every balanced Boolean function `f : (κ → Bool) → Bool`
whose coordinates all have influence at most `τ` satisfies
`Stab_ρ[(-1) ^ f] ≤ 1 - (2 / π) arccos ρ + ε`. -/
theorem majorityIsStablest_signVal {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (κ : Type*) [Fintype κ] [DecidableEq κ] (f : (κ → Bool) → Bool),
      (𝔼 x, signVal (f x) = 0) → (∀ i, influence i (fun x => signVal (f x)) ≤ τ) →
      noiseStability ρ (fun x => signVal (f x)) ≤ 1 - 2 / π * arccos ρ + ε := by
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1.le⟩
  obtain ⟨τ₀, hτ₀, hM⟩ := majorityIsStablest hρ0 hρ1 (show 0 < ε / 4 by positivity)
  refine ⟨4 * τ₀, by positivity, fun κ _ _ f hmean hinf => ?_⟩
  let g : (κ → Bool) → ℝ := fun x => (signVal (f x) + 1) / 2
  have hg01 (x : κ → Bool) : g x ∈ Set.Icc 0 1 := by
    dsimp only [g]; cases f x <;> norm_num [signVal]
  have hgmean : 𝔼 x, g x = 1 / 2 := expect_affine_half hmean
  have hginf (i : κ) : influence i g ≤ τ₀ := by
    rw [influence_affine_half]; linarith [hinf i]
  have hb := hM κ g hg01 hginf
  rw [hgmean, gaussianQuadrant_half_half hρ] at hb
  rw [noiseStability_eq_four_mul_affine_half_sub_one ρ hmean]
  have hpi : 4 * (1 / 2 - arccos ρ / (2 * π)) - 1 = 1 - 2 / π * arccos ρ := by ring
  linarith

/-- **Negative-Correlation Majority Is Stablest for balanced Boolean functions** (`-1 < ρ ≤ 0`):
for every `-1 < ρ ≤ 0` and `ε > 0`, there exists `τ > 0` such that every balanced Boolean function
`f : (κ → Bool) → Bool` whose coordinates all have influence at most `τ` satisfies
`1 - (2 / π) arccos ρ - ε ≤ Stab_ρ[(-1) ^ f]`. -/
theorem majorityIsLeastStable_signVal {ρ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (κ : Type*) [Fintype κ] [DecidableEq κ] (f : (κ → Bool) → Bool),
      (𝔼 x, signVal (f x) = 0) → (∀ i, influence i (fun x => signVal (f x)) ≤ τ) →
      1 - 2 / π * arccos ρ - ε ≤ noiseStability ρ (fun x => signVal (f x)) := by
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨hρ0.le, by linarith⟩
  obtain ⟨τ₀, hτ₀, hM⟩ := majorityIsLeastStable hρ0 hρ1 (show 0 < ε / 4 by positivity)
  refine ⟨4 * τ₀, by positivity, fun κ _ _ f hmean hinf => ?_⟩
  let g : (κ → Bool) → ℝ := fun x => (signVal (f x) + 1) / 2
  have hg01 (x : κ → Bool) : g x ∈ Set.Icc 0 1 := by
    dsimp only [g]; cases f x <;> norm_num [signVal]
  have hgmean : 𝔼 x, g x = 1 / 2 := expect_affine_half hmean
  have hginf (i : κ) : influence i g ≤ τ₀ := by
    rw [influence_affine_half]; linarith [hinf i]
  have hb := hM κ g hg01 hginf
  rw [hgmean, gaussianQuadrant_half_half hρ] at hb
  rw [noiseStability_eq_four_mul_affine_half_sub_one ρ hmean]
  have hpi : 4 * (1 / 2 - arccos ρ / (2 * π)) - 1 = 1 - 2 / π * arccos ρ := by ring
  linarith

end MajorityIsStablest

/-! ### Concrete non-vacuity witnesses and low-degree / negative-correlation applications -/

section ConcreteApplications

/-- The normalized Rademacher sum `S_n(x) = (1 / √n) ∑_i signVal (x i)` on `Fin n → Bool`. -/
noncomputable def normalizedRademacherSum (n : ℕ) (x : Fin n → Bool) : ℝ :=
  (√n)⁻¹ * ∑ i : Fin n, signVal (x i)

/-- Fourier coefficients of `normalizedRademacherSum n`: `(√n)⁻¹` on singletons and `0`
otherwise. -/
theorem fourierCoeff_normalizedRademacherSum (n : ℕ) (S : Finset (Fin n)) :
    fourierCoeff (normalizedRademacherSum n) S =
      if #S = 1 then (√n)⁻¹ else 0 := by
  let c : Finset (Fin n) → ℝ := fun T => if #T = 1 then (√n)⁻¹ else 0
  have hEq : normalizedRademacherSum n = fun x => ∑ T : Finset (Fin n), c T * chi ℝ T x := by
    funext x
    unfold normalizedRademacherSum
    have hsum : ∑ T : Finset (Fin n), c T * chi ℝ T x =
        ∑ i : Fin n, (√n)⁻¹ * signVal (x i) := by
      have hcard : (univ.filter fun T : Finset (Fin n) => #T = 1) =
          univ.image (fun i : Fin n => ({i} : Finset (Fin n))) := by
        ext T
        simp only [mem_filter, mem_univ, true_and, mem_image, card_eq_one]
        exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
      calc ∑ T : Finset (Fin n), c T * chi ℝ T x
          = ∑ T with #T = 1, (√n)⁻¹ * chi ℝ T x := by
            rw [sum_filter]
            refine sum_congr rfl fun T _ => ?_
            by_cases hT : #T = 1 <;> simp [c, hT]
        _ = ∑ T ∈ univ.image (fun i : Fin n => ({i} : Finset (Fin n))),
              (√n)⁻¹ * chi ℝ T x := by rw [hcard]
        _ = ∑ i : Fin n, (√n)⁻¹ * chi ℝ {i} x :=
            sum_image fun _ _ _ _ h => singleton_injective h
        _ = ∑ i : Fin n, (√n)⁻¹ * signVal (x i) :=
            sum_congr rfl fun i _ => by rw [chi_singleton]
    rw [hsum, ← mul_sum]
  rw [hEq, fourierCoeff_sum_mul_chi]

/-- `normalizedRademacherSum n` has degree at most `1`. -/
theorem totalDegree_normalizedRademacherSum_le (n : ℕ) :
    totalDegree (normalizedRademacherSum n) ≤ 1 := by
  rw [totalDegree_le_iff_fourierCoeff_eq_zero]
  intro S hS
  rw [fourierCoeff_normalizedRademacherSum]
  simp [Nat.ne_of_gt hS]

/-- Each coordinate has influence `1 / n` on `normalizedRademacherSum n`. -/
theorem influence_normalizedRademacherSum (n : ℕ) (i : Fin n) :
    influence i (normalizedRademacherSum n) = (n : ℝ)⁻¹ := by
  rw [influence_eq_sum_fourierCoeff_sq]
  simp_rw [fourierCoeff_normalizedRademacherSum]
  have hsingle : ∑ S with i ∈ S, (if #S = 1 then (√n)⁻¹ else (0 : ℝ)) ^ 2 =
      (if #({i} : Finset (Fin n)) = 1 then (√n)⁻¹ else (0 : ℝ)) ^ 2 := by
    refine sum_eq_single_of_mem (s := univ.filter fun S : Finset (Fin n) => i ∈ S) {i}
      (mem_filter.2 ⟨mem_univ _, mem_singleton_self i⟩) fun S hS hne => ?_
    simp only [mem_filter, mem_univ, true_and] at hS
    have hcard : #S ≠ 1 := by
      intro hc
      obtain ⟨j, rfl⟩ := card_eq_one.1 hc
      rw [mem_singleton] at hS
      exact hne (by subst hS; rfl)
    simp [hcard]
  rw [hsingle, card_singleton]
  simp only [↓reduceIte, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- **Concrete `C⁴` Gaussian invariance rate for normalized Rademacher sums**: for `n ≥ 1` and `ψ`
of class `C⁴` with `|ψ⁗| ≤ C`, `|𝔼_x ψ(S_n(x)) - E_Z ψ(Z_n)| ≤ (3 C / 4) / n`. -/
theorem abs_expect_comp_normalizedRademacherSum_sub_gaussian_le {n : ℕ} (hn : 0 < n)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ) {C : ℝ} (hC : ∀ y, |iteratedDeriv 4 ψ y| ≤ C) :
    |𝔼 x, ψ (normalizedRademacherSum n x) -
        ∫ y, ψ (multilinearEval (fourierCoeff (normalizedRademacherSum n)) y)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)| ≤
      3 / 4 * C / n := by
  have h := abs_expect_comp_sub_integral_comp_multilinearEval_le
    (fun _ : Fin n => gaussianReal 0 1) (fun _ => hasInvarianceMoments_gaussianReal)
    (totalDegree_normalizedRademacherSum_le n) hψ hC
  have hsum : ∑ i : Fin n, influence i (normalizedRademacherSum n) ^ 2 = (n : ℝ)⁻¹ := by
    simp only [influence_normalizedRademacherSum n, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
  rw [hsum] at h
  refine h.trans_eq ?_
  ring

/-- **Concrete asymmetric witness**: `biasedRademacher (1 / 4)` is standardized
`(16 / 3)`-reasonable yet has nonzero third moment (so symmetric-moment invariance hypotheses do
not apply to it). -/
theorem biasedRademacher_quarter_witness :
    IsStandardizedReasonable (16 / 3) (biasedRademacher (1 / 4)) ∧
      ∫ z, z ^ 3 ∂biasedRademacher (1 / 4) ≠ 0 := by
  refine ⟨?_, integral_pow_three_biasedRademacher_ne_zero (by norm_num) (by norm_num)
    (by norm_num)⟩
  have h := isStandardizedReasonable_biasedRademacher (p := 1 / 4) (by norm_num) (by norm_num)
  exact h.mono (by norm_num)

/-- **Exact sharpness of Gaussian stability bounds**: the halfspace `{z : Fin 1 → ℝ | z 0 ≤ 0}`
attains `1 / 2 - arccos ρ / (2 π)` for every `ρ ∈ [-1, 1]` (matching both the positive-correlation
upper bound and the negative-correlation lower bound). -/
theorem gaussianHalfspace_attains_borell {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    gaussianNoiseStability ρ ({z : Fin 1 → ℝ | z 0 ≤ 0}.indicator 1) =
      1 / 2 - arccos ρ / (2 * π) := by
  have h := gaussianNoiseStability_indicator_Iic_eval (ι := Fin 1) hρ (0 : Fin 1)
  have hset : {z : Fin 1 → ℝ | z 0 ≤ 0} = (fun z : Fin 1 → ℝ => z 0) ⁻¹' Set.Iic 0 := rfl
  rw [hset]
  exact h

/-- **Concrete negative-correlation low-degree application at `ρ = -1 / 2`**: every balanced
`[-1, 1]`-valued function of degree at most `k` and maximum influence at most `τ` satisfies
`-1 / 3 - 16 √(18 · 2ᵏ · (τ / 4)^(1 / 4)) ≤ Stab_{-1 / 2}[F]`. -/
theorem neg_one_third_le_noiseStability_neg_half_of_totalDegree_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {F : (ι → Bool) → ℝ} (hF11 : ∀ x, F x ∈ Set.Icc (-1) 1) (hmean : 𝔼 x, F x = 0)
    {k : ℕ} (hdeg : totalDegree F ≤ k) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∀ i, influence i F ≤ τ) :
    -(1 / 3 : ℝ) - 16 * √(18 * 2 ^ k * (τ / 4) ^ (1 / 4 : ℝ)) ≤
      noiseStability (-(1 / 2 : ℝ)) F := by
  have h := le_noiseStability_of_totalDegree_le_of_mem_Icc_neg_one_one
    (ρ := -(1 / 2 : ℝ)) (by norm_num) (by norm_num) hF11 hmean hdeg hτ0 hτ
  have harccos : arccos (-(1 / 2 : ℝ)) = 2 * π / 3 := by
    rw [arccos_neg, ← Real.cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]
    ring
  have hval : 1 - 2 / π * arccos (-(1 / 2 : ℝ)) = -(1 / 3 : ℝ) := by
    rw [harccos]
    have hpi : π ≠ 0 := pi_ne_zero
    field_simp; ring
  rwa [hval] at h

/-- **Contrast with a dictator at `ρ = -1 / 2`**: the 1-coordinate dictator `x ↦ signVal (x 0)` has
degree `1` and achieves noise stability `-1 / 2 < -1 / 3`, beating every low-influence balanced
function. -/
theorem noiseStability_neg_half_dictator :
    noiseStability (-(1 / 2 : ℝ)) (fun x : Fin 1 → Bool => signVal (x 0)) = -(1 / 2 : ℝ) := by
  have hEq : (fun x : Fin 1 → Bool => signVal (x 0)) = chi ℝ ({0} : Finset (Fin 1)) := by
    funext x; rw [chi_singleton]
  rw [hEq, noiseStability]
  simp_rw [noiseOp_chi, card_singleton, pow_one]
  have hsq : ∀ x : Fin 1 → Bool, chi ℝ ({0} : Finset (Fin 1)) x *
      (-(1 / 2 : ℝ) * chi ℝ ({0} : Finset (Fin 1)) x) = -(1 / 2 : ℝ) := fun x => by
    rw [chi_singleton]; cases x 0 <;> norm_num [signVal]
  simp only [hsq, Fintype.expect_const]

end ConcreteApplications

end Cslib.BitString
