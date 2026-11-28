/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.QuadrantDeriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Higher-Order Derivatives and Convexity of the Bivariate Gaussian Quadrant Function

This module extends `CslibFrontier.Foundations.Probability.Gaussian.QuadrantDeriv` with
higher-order analytic properties of the bivariate Gaussian quadrant function
`J_ρ(x, y) = ProbabilityTheory.gaussianQuadrant ρ x y`:

* Semidefiniteness of the scaled `2 × 2` Hessian matrix `M_{ρ,σ}(x, y)` for `|σ| ≤ ρ` (`ρ ∈ [0, 1)`)
  and `|σ| ≤ -ρ` (`ρ ∈ (-1, 0]`).
* Explicit formulas and uniform polynomial-in-distance-to-boundary bounds for all third-order
  partial derivatives of `J_ρ` on `(0, 1)²`, together with continuous uniform bounds for all
  partial derivatives of orders `1` through `3` on `[ε, 1 - ε]²`.
* Plackett's identity for the correlation derivative `∂J_ρ(x, y) / ∂ρ` and the uniform bound
  `|∂J_ρ(x, y) / ∂ρ| ≤ (1 - ρ²) ^ (-3 / 2)`.
* Convexity of the diagonal slice `a ↦ J_ρ(a, a)` for `ρ ∈ (-1, 0)`, yielding
  `J_ρ(a, a) + J_ρ(1 - a, 1 - a) ≥ 1 - (arccos ρ) / π`.

## Main definitions

* `CslibFrontier.Foundations.Probability.Gaussian.quadrantMatrix`: the scaled `2 × 2` Hessian
  matrix `M_{ρ,σ}(x, y)` of `J_ρ`.
* `CslibFrontier.Foundations.Probability.Gaussian.quadrantThirdDerivBound`: explicit continuous
  bound function on `(-1, 1)` for third partial derivatives of `J_ρ`.
* `CslibFrontier.Foundations.Probability.Gaussian.quadrantDerivBound`: explicit continuous bound
  function on `(-1, 1) × (0, 1 / 2)` for partial derivatives of orders `1` through `3`.

## Main results

* `CslibFrontier.Foundations.Probability.Gaussian.negSemidef_quadrantMatrix`,
  `CslibFrontier.Foundations.Probability.Gaussian.posSemidef_quadrantMatrix`: semidefiniteness of
  `M_{ρ,σ}(x, y)` for positive and negative correlations.
* `CslibFrontier.Foundations.Probability.Gaussian.abs_deriv_xxx_gaussianQuadrant_le`,
  `CslibFrontier.Foundations.Probability.Gaussian.abs_deriv_xxy_gaussianQuadrant_le`,
  `CslibFrontier.Foundations.Probability.Gaussian.abs_deriv_xyy_gaussianQuadrant_le`,
  `CslibFrontier.Foundations.Probability.Gaussian.abs_deriv_yyy_gaussianQuadrant_le`: uniform
  bounds on all third partial derivatives of `J_ρ`.
* `CslibFrontier.Foundations.Probability.Gaussian.hasDerivAt_gaussianQuadrant_rho`,
  `CslibFrontier.Foundations.Probability.Gaussian.abs_deriv_gaussianQuadrant_rho_le`: Plackett's
  identity and uniform bound on `∂J_ρ / ∂ρ`.
* `CslibFrontier.Foundations.Probability.Gaussian.abs_partial_gaussianQuadrant_le`: uniform bound
  on all partial derivatives of orders `1 ≤ i + j ≤ 3` on `[ε, 1 - ε]²`.
* `CslibFrontier.Foundations.Probability.Gaussian.gaussianQuadrant_diag_add_one_sub_ge`: diagonal
  lower bound `J_ρ(a, a) + J_ρ(1 - a, 1 - a) ≥ 1 - (arccos ρ) / π` for `ρ ∈ (-1, 0)`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal Topology

namespace CslibFrontier.Foundations.Probability.Gaussian

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

/-! ### Helper lemmas for the Gaussian density and quantile -/

private theorem sqrt_one_sub_sq_pos {ρ : ℝ} (hρ : |ρ| < 1) : 0 < √(1 - ρ ^ 2) :=
  Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ))

private theorem hasDerivAt_stdGaussianPDF (u : ℝ) :
    HasDerivAt φ (-u * φ u) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) (-u) u := by
    have hsq := ((hasDerivAt_id u).sub_const 0).pow 2
    have hneg := hsq.neg.div_const (2 * ((1 : ℝ≥0) : ℝ))
    refine hneg.congr_deriv ?_
    simp only [Nat.cast_ofNat, id_eq, sub_zero, NNReal.coe_one, mul_one]
    ring
  have h2 := (h1.exp).const_mul (√(2 * π * (1 : ℝ≥0)))⁻¹
  convert h2 using 1
  · ext x
    simp [gaussianPDFReal_def]
  · simp [gaussianPDFReal_def]
    ring

private theorem deriv_gaussianQuantile_eq {x : ℝ} (hx : x ∈ Ioo 0 1) :
    deriv gaussianQuantile x = (φ (gaussianQuantile x))⁻¹ :=
  (hasDerivAt_gaussianQuantile hx).deriv

private theorem gaussianPDFReal_std_eq (u : ℝ) :
    φ u = (√(2 * π))⁻¹ * Real.exp (-u ^ 2 / 2) := by
  simp [gaussianPDFReal_def]

private theorem gaussianPDFReal_std_le_one (u : ℝ) : φ u ≤ 1 := by
  have h1 := gaussianPDFReal_le 0 1 u
  have h2 : (1 : ℝ) ≤ √(2 * π * (1 : ℝ≥0)) := by
    rw [NNReal.coe_one, mul_one, Real.one_le_sqrt]
    linarith [Real.pi_gt_three]
  exact h1.trans (inv_le_one_of_one_le₀ h2)

/-- Elementary Gaussian tail bound on the standard Gaussian quantile function: for every
`x ∈ (0, 1)`, `exp ((Φ⁻¹ x)² / 2) ≤ (x (1 - x))⁻¹`. -/
theorem exp_half_sq_gaussianQuantile_le {x : ℝ} (hx : x ∈ Ioo 0 1) :
    Real.exp (gaussianQuantile x ^ 2 / 2) ≤ (x * (1 - x))⁻¹ := by
  have hneg : ∀ s : ℝ, s ≤ 0 → Real.exp (s ^ 2 / 2) ≤ (Φ s)⁻¹ := by
    intro s hs
    have hΦ_pos : 0 < Φ s := cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) s
    have hle : Φ s ≤ Real.exp (-s ^ 2 / 2) := by
      rw [cdf_gaussianReal_eq_integral 0 one_ne_zero s]
      have hpoint : ∀ u ∈ Iic s, φ u ≤ Real.exp (-s ^ 2 / 2) * φ (u - s) := by
        intro u hu
        simp only [gaussianPDFReal_std_eq]
        rw [mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have : u ≤ s := hu
        nlinarith [hs, this]
      have hint1 : IntegrableOn φ (Iic s) volume :=
        (integrable_gaussianPDFReal 0 1).integrableOn
      have hint2 : IntegrableOn (fun u ↦ Real.exp (-s ^ 2 / 2) * φ (u - s)) (Iic s) volume :=
        ((integrable_gaussianPDFReal 0 1).comp_sub_right s).const_mul _ |>.integrableOn
      calc ∫ u in Iic s, φ u
          ≤ ∫ u in Iic s, Real.exp (-s ^ 2 / 2) * φ (u - s) :=
            setIntegral_mono_on hint1 hint2 measurableSet_Iic hpoint
        _ = Real.exp (-s ^ 2 / 2) * ∫ u in Iic s, φ (u - s) := integral_const_mul _ _
        _ ≤ Real.exp (-s ^ 2 / 2) * ∫ u : ℝ, φ (u - s) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            exact setIntegral_le_integral ((integrable_gaussianPDFReal 0 1).comp_sub_right s)
              (ae_of_all _ fun u ↦ gaussianPDFReal_nonneg 0 1 (u - s))
        _ = Real.exp (-s ^ 2 / 2) := by
            rw [MeasureTheory.integral_sub_right_eq_self φ s,
              integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
    rw [neg_div, Real.exp_neg] at hle
    have hinv := (inv_le_inv₀ (inv_pos.2 (Real.exp_pos _)) hΦ_pos).2 hle
    rwa [inv_inv] at hinv
  set s := gaussianQuantile x
  have hxs : Φ s = x := cdf_gaussianQuantile hx
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.2 hx.2
  rcases le_total s 0 with hs | hs
  · have h1 := hneg s hs
    rw [hxs] at h1
    exact h1.trans (inv_anti₀ (mul_pos hx0 hx1) (mul_le_of_le_one_right hx0.le (by linarith)))
  · have h1 := hneg (-s) (neg_nonpos.2 hs)
    rw [cdf_gaussianReal_neg one_ne_zero s, hxs, neg_sq] at h1
    exact h1.trans (inv_anti₀ (mul_pos hx0 hx1) (mul_le_of_le_one_left hx1.le hx.2.le))

/-- Squared quantile tail bound: `exp ((Φ⁻¹ x)²) ≤ (x (1 - x))⁻¹ ^ 2` for `x ∈ (0, 1)`. -/
theorem exp_sq_gaussianQuantile_le {x : ℝ} (hx : x ∈ Ioo 0 1) :
    Real.exp (gaussianQuantile x ^ 2) ≤ (x * (1 - x))⁻¹ ^ 2 := by
  have h := exp_half_sq_gaussianQuantile_le hx
  calc Real.exp (gaussianQuantile x ^ 2)
      = Real.exp (gaussianQuantile x ^ 2 / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (x * (1 - x))⁻¹ ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h 2

/-- Elementary bound `|u| ≤ exp (u² / 2)`. -/
private theorem abs_le_exp_half_sq (u : ℝ) : |u| ≤ Real.exp (u ^ 2 / 2) := by
  have h1 : |u| ≤ u ^ 2 / 2 + 1 := by
    have : |u| ^ 2 = u ^ 2 := sq_abs u
    nlinarith [sq_nonneg (|u| - 1)]
  exact h1.trans (by linarith [Real.add_one_le_exp (u ^ 2 / 2)])

/-! ### Semidefiniteness of the scaled Hessian `M_{ρ,σ}(x, y)` -/

/-- The `2 × 2` matrix `M_{ρ,σ}(x, y)` obtained from the Hessian of `J_ρ` by scaling the
off-diagonal entries by `σ`. -/
noncomputable def quadrantMatrix (ρ σ x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => deriv (fun u ↦ deriv (fun u ↦ gaussianQuadrant ρ u y) u) x
    | 0, 1 => σ * deriv (fun u ↦ deriv (fun v ↦ gaussianQuadrant ρ u v) y) x
    | 1, 0 => σ * deriv (fun v ↦ deriv (fun u ↦ gaussianQuadrant ρ u v) x) y
    | 1, 1 => deriv (fun v ↦ deriv (fun v ↦ gaussianQuadrant ρ x v) v) y

/-- Entrywise characterization of `quadrantMatrix`. -/
theorem quadrantMatrix_apply_00 (ρ σ x y : ℝ) :
    quadrantMatrix ρ σ x y 0 0 = deriv (fun u ↦ deriv (fun u ↦ gaussianQuadrant ρ u y) u) x := by
  rfl

theorem quadrantMatrix_apply_01 (ρ σ x y : ℝ) :
    quadrantMatrix ρ σ x y 0 1 = σ * deriv (fun u ↦ deriv (fun v ↦ gaussianQuadrant ρ u v) y) x :=
  by rfl

theorem quadrantMatrix_apply_10 (ρ σ x y : ℝ) :
    quadrantMatrix ρ σ x y 1 0 = σ * deriv (fun v ↦ deriv (fun u ↦ gaussianQuadrant ρ u v) x) y :=
  by rfl

theorem quadrantMatrix_apply_11 (ρ σ x y : ℝ) :
    quadrantMatrix ρ σ x y 1 1 = deriv (fun v ↦ deriv (fun v ↦ gaussianQuadrant ρ x v) v) y := by
  rfl

/-- The mixed second derivatives of `J_ρ` agree on `(0, 1)²` for `|ρ| < 1`. -/
theorem deriv_gaussianQuadrant_mixed_eq {ρ : ℝ} (hρ : |ρ| < 1) {x y : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    deriv (fun u ↦ deriv (fun v ↦ gaussianQuadrant ρ u v) y) x =
      deriv (fun v ↦ deriv (fun u ↦ gaussianQuadrant ρ u v) x) y := by
  rw [(hasDerivAt_gaussianQuadrant_right_left hρ hx hy).deriv,
    (hasDerivAt_gaussianQuadrant_left_right hρ hx hy).deriv,
    mul_assoc, mul_assoc]
  congr 1
  rw [inv_mul_eq_div, inv_mul_eq_div,
    div_eq_div_iff (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
      (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne']
  linear_combination
    -gaussianPDFReal_mul_gaussianPDFReal_comm hρ (gaussianQuantile x) (gaussianQuantile y)

/-- `M_{ρ,σ}(x, y)` is symmetric on `(0, 1)²` for `|ρ| < 1`. -/
theorem quadrantMatrix_symm {ρ : ℝ} (hρ : |ρ| < 1) (σ : ℝ) {x y : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    (quadrantMatrix ρ σ x y) 0 1 = (quadrantMatrix ρ σ x y) 1 0 := by
  simp only [quadrantMatrix, Matrix.of_apply]
  rw [deriv_gaussianQuadrant_mixed_eq hρ hx hy]

/-- Product of diagonal second derivatives equals `ρ²` times the squared mixed derivative. -/
theorem deriv_xx_mul_deriv_yy_eq {ρ : ℝ} (hρ : |ρ| < 1) {x y : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    deriv (fun u ↦ deriv (fun u ↦ gaussianQuadrant ρ u y) u) x *
      deriv (fun v ↦ deriv (fun v ↦ gaussianQuadrant ρ x v) v) y =
      ρ ^ 2 * (deriv (fun u ↦ deriv (fun v ↦ gaussianQuadrant ρ u v) y) x) ^ 2 := by
  have hsq : (deriv (fun u ↦ deriv (fun v ↦ gaussianQuadrant ρ u v) y) x) ^ 2 =
      deriv (fun u ↦ deriv (fun v ↦ gaussianQuadrant ρ u v) y) x *
        deriv (fun v ↦ deriv (fun u ↦ gaussianQuadrant ρ u v) x) y := by
    rw [sq, deriv_gaussianQuadrant_mixed_eq hρ hx hy]
  rw [hsq, (hasDerivAt_gaussianQuadrant_left_left hρ hx hy).deriv,
    (hasDerivAt_gaussianQuadrant_right_right hρ hx hy).deriv,
    (hasDerivAt_gaussianQuadrant_right_left hρ hx hy).deriv,
    (hasDerivAt_gaussianQuadrant_left_right hρ hx hy).deriv]
  ring

private theorem posSemidef_two_by_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsymm : M 0 1 = M 1 0) (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1)
    (hdet : M 0 1 ^ 2 ≤ M 0 0 * M 1 1) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hsymm]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_trivial]
    rw [← hsymm]
    rcases h00.eq_or_lt with h0 | h0pos
    · have hb : M 0 1 = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg (M 0 1)))
      rw [← h0, hb]
      nlinarith [mul_nonneg h11 (sq_nonneg (v 1))]
    · refine (mul_nonneg_iff_of_pos_left h0pos).1 ?_
      nlinarith [sq_nonneg (M 0 0 * v 0 + M 0 1 * v 1),
        mul_nonneg (sub_nonneg.2 hdet) (sq_nonneg (v 1))]

/-- For `0 ≤ ρ < 1`, `|σ| ≤ ρ`, and `(x, y) ∈ (0, 1)²`,
the matrix `M_{ρ,σ}(x, y)` is negative semidefinite. -/
theorem negSemidef_quadrantMatrix {ρ σ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : |σ| ≤ ρ)
    {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    (-quadrantMatrix ρ σ x y).PosSemidef := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hsymm := quadrantMatrix_symm hρ σ hx hy
  have hprod := deriv_xx_mul_deriv_yy_eq hρ hx hy
  set M := quadrantMatrix ρ σ x y
  have h00 : M 0 0 ≤ 0 := by
    simp only [M, quadrantMatrix, Matrix.of_apply]
    rw [(hasDerivAt_gaussianQuadrant_left_left hρ hx hy).deriv, neg_mul, neg_mul, neg_nonpos]
    have := sqrt_one_sub_sq_pos hρ
    have := gaussianPDFReal_pos 0 1 (gaussianQuantile x) one_ne_zero
    have := gaussianPDFReal_pos 0 1
      ((gaussianQuantile y - ρ * gaussianQuantile x) / √(1 - ρ ^ 2)) one_ne_zero
    positivity
  have h11 : M 1 1 ≤ 0 := by
    simp only [M, quadrantMatrix, Matrix.of_apply]
    rw [(hasDerivAt_gaussianQuadrant_right_right hρ hx hy).deriv, neg_mul, neg_mul, neg_nonpos]
    have := sqrt_one_sub_sq_pos hρ
    have := gaussianPDFReal_pos 0 1 (gaussianQuantile y) one_ne_zero
    have := gaussianPDFReal_pos 0 1
      ((gaussianQuantile x - ρ * gaussianQuantile y) / √(1 - ρ ^ 2)) one_ne_zero
    positivity
  refine posSemidef_two_by_two (by simp [hsymm]) (by simp [h00]) (by simp [h11]) ?_
  have hσ2 : σ ^ 2 ≤ ρ ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hρ0])
  simp only [Matrix.neg_apply, neg_sq, neg_mul_neg, M, quadrantMatrix, Matrix.of_apply]
  rw [hprod, mul_pow]
  exact mul_le_mul_of_nonneg_right hσ2 (sq_nonneg _)

/-- Quadratic-form nonpositivity of `quadrantMatrix` for `0 ≤ ρ < 1` and `|σ| ≤ ρ`. -/
theorem quadForm_quadrantMatrix_nonpos {ρ σ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : |σ| ≤ ρ)
    {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (u v : ℝ) :
    u ^ 2 * (quadrantMatrix ρ σ x y 0 0) + 2 * u * v * (quadrantMatrix ρ σ x y 0 1) +
      v ^ 2 * (quadrantMatrix ρ σ x y 1 1) ≤ 0 := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have h := (negSemidef_quadrantMatrix hρ0 hρ1 hσ hx hy).dotProduct_mulVec_nonneg ![u, v]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hsymm := quadrantMatrix_symm hρ σ hx hy
  rw [← hsymm] at h
  linarith [show u * (-quadrantMatrix ρ σ x y 0 0 * u + -quadrantMatrix ρ σ x y 0 1 * v) +
      v * (-quadrantMatrix ρ σ x y 0 1 * u + -quadrantMatrix ρ σ x y 1 1 * v) =
      -(u ^ 2 * quadrantMatrix ρ σ x y 0 0 + 2 * u * v * quadrantMatrix ρ σ x y 0 1 +
        v ^ 2 * quadrantMatrix ρ σ x y 1 1) by ring]

/-- For `-1 < ρ ≤ 0`, `|σ| ≤ -ρ`, and `(x, y) ∈ (0, 1)²`,
the matrix `M_{ρ,σ}(x, y)` is positive semidefinite. -/
theorem posSemidef_quadrantMatrix {ρ σ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ ≤ 0) (hσ : |σ| ≤ -ρ)
    {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    (quadrantMatrix ρ σ x y).PosSemidef := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨hρ0, by linarith⟩
  have hsymm := quadrantMatrix_symm hρ σ hx hy
  have hprod := deriv_xx_mul_deriv_yy_eq hρ hx hy
  set M := quadrantMatrix ρ σ x y
  have h00 : 0 ≤ M 0 0 := by
    simp only [M, quadrantMatrix, Matrix.of_apply]
    rw [(hasDerivAt_gaussianQuadrant_left_left hρ hx hy).deriv]
    have := sqrt_one_sub_sq_pos hρ
    have := gaussianPDFReal_pos 0 1 (gaussianQuantile x) one_ne_zero
    have := gaussianPDFReal_pos 0 1
      ((gaussianQuantile y - ρ * gaussianQuantile x) / √(1 - ρ ^ 2)) one_ne_zero
    have hneg : 0 ≤ -ρ := neg_nonneg.2 hρ1
    rw [show -(ρ / √(1 - ρ ^ 2)) = (-ρ) / √(1 - ρ ^ 2) by ring]
    positivity
  have h11 : 0 ≤ M 1 1 := by
    simp only [M, quadrantMatrix, Matrix.of_apply]
    rw [(hasDerivAt_gaussianQuadrant_right_right hρ hx hy).deriv]
    have := sqrt_one_sub_sq_pos hρ
    have := gaussianPDFReal_pos 0 1 (gaussianQuantile y) one_ne_zero
    have := gaussianPDFReal_pos 0 1
      ((gaussianQuantile x - ρ * gaussianQuantile y) / √(1 - ρ ^ 2)) one_ne_zero
    have hneg : 0 ≤ -ρ := neg_nonneg.2 hρ1
    rw [show -(ρ / √(1 - ρ ^ 2)) = (-ρ) / √(1 - ρ ^ 2) by ring]
    positivity
  refine posSemidef_two_by_two hsymm h00 h11 ?_
  have hσ2 : σ ^ 2 ≤ ρ ^ 2 := by
    have : |σ| ≤ |ρ| := by rwa [abs_of_nonpos hρ1]
    exact sq_le_sq.2 this
  simp only [M, quadrantMatrix, Matrix.of_apply]
  rw [hprod, mul_pow]
  exact mul_le_mul_of_nonneg_right hσ2 (sq_nonneg _)

/-! ### Explicit third partial derivatives and continuous bounds -/

/-- The third partial derivative `∂³J_ρ / ∂x³` on `(0, 1)²`. -/
theorem hasDerivAt_gaussianQuadrant_xxx {ρ : ℝ} (hρ : |ρ| < 1) {x y : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    HasDerivAt (fun u ↦ deriv (fun u ↦ deriv (fun u ↦ gaussianQuadrant ρ u y) u) u)
      (-(ρ / √(1 - ρ ^ 2)) *
        ((gaussianQuantile x + ρ * ((gaussianQuantile y - ρ * gaussianQuantile x) /
          √(1 - ρ ^ 2)) / √(1 - ρ ^ 2)) *
        (φ (gaussianQuantile x))⁻¹ ^ 2 *
        φ ((gaussianQuantile y - ρ * gaussianQuantile x) / √(1 - ρ ^ 2)))) x := by
  set r := √(1 - ρ ^ 2)
  set s := gaussianQuantile x
  set t := gaussianQuantile y
  set w := (t - ρ * s) / r
  have hφs : φ s ≠ 0 := (gaussianPDFReal_pos 0 1 s one_ne_zero).ne'
  have hq : HasDerivAt gaussianQuantile (φ s)⁻¹ x := hasDerivAt_gaussianQuantile hx
  have hinv : HasDerivAt (fun u ↦ (φ (gaussianQuantile u))⁻¹) (s * (φ s)⁻¹ ^ 2) x := by
    have h1 : HasDerivAt (fun u ↦ (φ (gaussianQuantile u))⁻¹)
        (-(-s * φ s * (φ s)⁻¹) / φ s ^ 2) x :=
      ((hasDerivAt_stdGaussianPDF s).comp x hq).inv hφs
    refine h1.congr_deriv ?_
    field_simp [hφs]
  have hw_arg : HasDerivAt (fun u ↦ (t - ρ * gaussianQuantile u) / r)
      (-(ρ / r) * (φ s)⁻¹) x := by
    have h1 := ((hq.const_mul ρ).const_sub t).div_const r
    refine h1.congr_deriv ?_
    ring
  have hφw : HasDerivAt (fun u ↦ φ ((t - ρ * gaussianQuantile u) / r))
      ((w * (ρ / r) * (φ s)⁻¹) * φ w) x := by
    have h1 := (hasDerivAt_stdGaussianPDF w).comp x hw_arg
    exact h1.congr_deriv (by ring)
  have hprod := (hinv.mul hφw).const_mul (-(ρ / r))
  refine (hprod.congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    rw [(hasDerivAt_gaussianQuadrant_left_left hρ hu hy).deriv]
    simp only [Pi.mul_apply, r, t]; ring

/-- The mixed third partial derivative `∂³J_ρ / ∂y∂x²` on `(0, 1)²`. -/
theorem hasDerivAt_gaussianQuadrant_xxy {ρ : ℝ} (hρ : |ρ| < 1) {x y : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    HasDerivAt (fun v ↦ deriv (fun u ↦ deriv (fun u ↦ gaussianQuadrant ρ u v) u) x)
      ((ρ / (1 - ρ ^ 2)) * ((gaussianQuantile y - ρ * gaussianQuantile x) / √(1 - ρ ^ 2)) *
        (φ (gaussianQuantile x))⁻¹ * (φ (gaussianQuantile y))⁻¹ *
        φ ((gaussianQuantile y - ρ * gaussianQuantile x) / √(1 - ρ ^ 2))) y := by
  set r := √(1 - ρ ^ 2)
  set s := gaussianQuantile x
  set t := gaussianQuantile y
  set w := (t - ρ * s) / r
  have hr2 : r ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)).le
  have hrpos : 0 < r := sqrt_one_sub_sq_pos hρ
  have hq : HasDerivAt gaussianQuantile (φ t)⁻¹ y := hasDerivAt_gaussianQuantile hy
  have hw_arg : HasDerivAt (fun v ↦ (gaussianQuantile v - ρ * s) / r)
      ((φ t)⁻¹ / r) y := by
    exact (hq.sub_const (ρ * s)).div_const r
  have hφw := (hasDerivAt_stdGaussianPDF w).comp y hw_arg
  have hfull := hφw.const_mul (-(ρ / r) * (φ s)⁻¹)
  refine (hfull.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [← hr2]
    field_simp [hrpos.ne']
  · filter_upwards [Ioo_mem_nhds hy.1 hy.2] with v hv
    rw [(hasDerivAt_gaussianQuadrant_left_left hρ hx hv).deriv]
    rfl

/-- Explicit continuous bound function `C(ρ)` on `(-1, 1)` for third partial derivatives. -/
noncomputable def quadrantThirdDerivBound (ρ : ℝ) : ℝ :=
  (16 * π * Real.exp 2 + 3) / (1 - ρ ^ 2) ^ (3 / 2 : ℝ)

/-- Closed-form formula for `quadrantThirdDerivBound ρ`. -/
theorem quadrantThirdDerivBound_eq (ρ : ℝ) :
    quadrantThirdDerivBound ρ = (16 * π * Real.exp 2 + 3) / (1 - ρ ^ 2) ^ (3 / 2 : ℝ) := by rfl

/-- `quadrantThirdDerivBound` is continuous on `(-1, 1)`. -/
theorem continuousOn_quadrantThirdDerivBound :
    ContinuousOn quadrantThirdDerivBound (Ioo (-1) 1) := by
  refine ContinuousOn.div continuousOn_const ?_ fun ρ hρ ↦ ?_
  · exact ((continuousOn_const.sub (continuousOn_pow 2)).rpow_const
      fun ρ hρ ↦ Or.inl (sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 (abs_lt.2 hρ))).ne')
  · exact (Real.rpow_pos_of_pos (sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 (abs_lt.2 hρ))) _).ne'

/-- `quadrantThirdDerivBound ρ ≥ 3` for every `ρ ∈ (-1, 1)`. -/
theorem three_le_quadrantThirdDerivBound {ρ : ℝ} (hρ : |ρ| < 1) :
    3 ≤ quadrantThirdDerivBound ρ := by
  have h1 : 0 < 1 - ρ ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)
  have h2 : (1 - ρ ^ 2) ^ (3 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one h1.le (by nlinarith [sq_nonneg ρ]) (by norm_num)
  have h3 : 0 < (1 - ρ ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos h1 _
  rw [quadrantThirdDerivBound, le_div_iff₀ h3]
  have : (0 : ℝ) ≤ 16 * π * Real.exp 2 := by positivity
  nlinarith

/-- `quadrantThirdDerivBound ρ > 0` for every `ρ ∈ (-1, 1)`. -/
theorem quadrantThirdDerivBound_pos {ρ : ℝ} (hρ : |ρ| < 1) :
    0 < quadrantThirdDerivBound ρ :=
  lt_of_lt_of_le (by norm_num) (three_le_quadrantThirdDerivBound hρ)

private theorem inv_pow_three_le_rpow_neg {a C : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hC : 3 ≤ C) :
    a⁻¹ ^ 3 ≤ a ^ (-C) := by
  rw [← Real.rpow_natCast, Real.inv_rpow ha0.le, ← Real.rpow_neg ha0.le]
  exact Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by norm_num; linarith)

private theorem inv_stdGaussianPDF_le_exp_sq (u : ℝ) :
    (φ u)⁻¹ ≤ √(2 * π) * Real.exp (u ^ 2) := by
  rw [gaussianPDFReal_std_eq, mul_inv, inv_inv, ← Real.exp_neg, neg_div, neg_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith [sq_nonneg u]

/-- Uniform bound on the pure third partial derivative `∂³J_ρ / ∂x³`. -/
theorem abs_deriv_xxx_gaussianQuadrant_le {ρ : ℝ} (hρ : |ρ| < 1) {x y : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    |deriv (fun u ↦ deriv (fun u ↦ deriv (fun u ↦ gaussianQuadrant ρ u y) u) u) x| ≤
      quadrantThirdDerivBound ρ * (x * y * (1 - x) * (1 - y)) ^ (-quadrantThirdDerivBound ρ) := by
  rw [(hasDerivAt_gaussianQuadrant_xxx hρ hx hy).deriv]
  set r := √(1 - ρ ^ 2)
  set s := gaussianQuantile x
  set t := gaussianQuantile y
  set w := (t - ρ * s) / r
  set a := x * y * (1 - x) * (1 - y)
  have h1 : 0 < 1 - ρ ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)
  have hrpos : 0 < r := sqrt_one_sub_sq_pos hρ
  have hrle : r ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg ρ])
  have hr3 : r ^ 3 = (1 - ρ ^ 2) ^ (3 / 2 : ℝ) := by
    rw [show r = (1 - ρ ^ 2) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _, ← Real.rpow_natCast,
      ← Real.rpow_mul h1.le]
    norm_num
  have hx01 : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
  have hy01 : 0 < y * (1 - y) := mul_pos hy.1 (sub_pos.2 hy.2)
  have ha0 : 0 < a := by
    have : a = (x * (1 - x)) * (y * (1 - y)) := by ring
    rw [this]; exact mul_pos hx01 hy01
  have ha1 : a ≤ 1 := by
    have h1x : x * (1 - x) ≤ 1 := by nlinarith [hx.1, hx.2]
    have h1y : y * (1 - y) ≤ 1 := by nlinarith [hy.1, hy.2]
    have : a = (x * (1 - x)) * (y * (1 - y)) := by ring
    rw [this]; nlinarith
  have hs_half := exp_half_sq_gaussianQuantile_le hx
  have ht_half := exp_half_sq_gaussianQuantile_le hy
  have hE1 : Real.exp (s ^ 2 / 2) ≤ a⁻¹ := by
    refine hs_half.trans (inv_anti₀ ha0 ?_)
    have : a = (x * (1 - x)) * (y * (1 - y)) := by ring
    rw [this]
    exact mul_le_of_le_one_right hx01.le (by nlinarith [hy.1, hy.2])
  have hE2 : Real.exp (t ^ 2 / 2) ≤ a⁻¹ := by
    refine ht_half.trans (inv_anti₀ ha0 ?_)
    have : a = (x * (1 - x)) * (y * (1 - y)) := by ring
    rw [this]
    exact mul_le_of_le_one_left hy01.le (by nlinarith [hx.1, hx.2])
  have hEs2 : Real.exp (s ^ 2) ≤ a⁻¹ ^ 2 := by
    calc Real.exp (s ^ 2) = Real.exp (s ^ 2 / 2) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ a⁻¹ ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hE1 2
  have hlin : |s + ρ * w / r| ≤ (|s| + |t|) / r ^ 2 := by
    have hrew : s + ρ * w / r = (ρ * t + (1 - 2 * ρ ^ 2) * s) / r ^ 2 := by
      simp only [w]
      have : r ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
      field_simp [hrpos.ne']
      rw [this]; ring
    rw [hrew, abs_div, abs_of_pos (pow_pos hrpos 2)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg r)
    have hρ1 : |ρ| ≤ 1 := hρ.le
    have h2ρ : |1 - 2 * ρ ^ 2| ≤ 1 := abs_le.2 ⟨by nlinarith [sq_lt_one_iff_abs_lt_one ρ |>.2 hρ],
      by nlinarith [sq_nonneg ρ]⟩
    calc |ρ * t + (1 - 2 * ρ ^ 2) * s|
        ≤ |ρ * t| + |(1 - 2 * ρ ^ 2) * s| := abs_add_le _ _
      _ = |ρ| * |t| + |1 - 2 * ρ ^ 2| * |s| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |t| + 1 * |s| := add_le_add
            (mul_le_mul_of_nonneg_right hρ1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right h2ρ (abs_nonneg _))
      _ = |s| + |t| := by ring
  have hφ_inv2 : (φ s)⁻¹ ^ 2 * φ w ≤ √(2 * π) * Real.exp (s ^ 2) := by
    rw [gaussianPDFReal_std_eq s, gaussianPDFReal_std_eq w]
    have hsq : ((√(2 * π))⁻¹ * Real.exp (-s ^ 2 / 2))⁻¹ ^ 2 =
        (2 * π) * Real.exp (s ^ 2) := by
      rw [mul_inv, inv_inv, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_neg,
        ← Real.exp_nat_mul]
      congr 2; ring
    rw [hsq]
    have hexpw : Real.exp (-w ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg w])
    have h2π : (2 * π) * (√(2 * π))⁻¹ = √(2 * π) := by
      have hpos : 0 < 2 * π := by positivity
      field_simp [(Real.sqrt_pos.2 hpos).ne']
      exact (Real.sq_sqrt hpos.le).symm
    calc (2 * π) * Real.exp (s ^ 2) * ((√(2 * π))⁻¹ * Real.exp (-w ^ 2 / 2))
        ≤ (2 * π) * Real.exp (s ^ 2) * ((√(2 * π))⁻¹ * 1) := by gcongr
      _ = √(2 * π) * Real.exp (s ^ 2) := by rw [mul_one]; linear_combination Real.exp (s ^ 2) * h2π
  have habs_st : |s| + |t| ≤ 2 * a⁻¹ := by
    linarith [abs_le_exp_half_sq s, abs_le_exp_half_sq t, hE1, hE2]
  have hmain : |-(ρ / r) * ((s + ρ * w / r) * (φ s)⁻¹ ^ 2 * φ w)| ≤
      (2 * √(2 * π) / r ^ 3) * a⁻¹ ^ 3 := by
    rw [abs_mul, abs_neg, abs_div, abs_of_pos hrpos, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg (φ s)⁻¹), abs_of_nonneg (gaussianPDFReal_nonneg 0 1 w)]
    have hφw_nn : 0 ≤ φ w := gaussianPDFReal_nonneg 0 1 w
    have hρle : |ρ| ≤ 1 := hρ.le
    calc |ρ| / r * (|s + ρ * w / r| * (φ s)⁻¹ ^ 2 * φ w)
        ≤ 1 / r * (((|s| + |t|) / r ^ 2) * (√(2 * π) * Real.exp (s ^ 2))) := by
          have h0 : 0 ≤ (φ s)⁻¹ ^ 2 * φ w := by positivity
          have hstep : |s + ρ * w / r| * (φ s)⁻¹ ^ 2 * φ w =
              |s + ρ * w / r| * ((φ s)⁻¹ ^ 2 * φ w) := by ring
          rw [hstep]
          exact mul_le_mul (div_le_div_of_nonneg_right hρle hrpos.le)
            (mul_le_mul hlin hφ_inv2 h0 (by positivity))
            (by positivity) (by positivity)
      _ ≤ 1 / r * ((2 * a⁻¹ / r ^ 2) * (√(2 * π) * a⁻¹ ^ 2)) := by gcongr
      _ = (2 * √(2 * π) / r ^ 3) * a⁻¹ ^ 3 := by field_simp [hrpos.ne']
  have hsqrt2pi : √(2 * π) ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_lt_four]
  have hC_ge : 2 * √(2 * π) / r ^ 3 ≤ quadrantThirdDerivBound ρ := by
    rw [quadrantThirdDerivBound, hr3]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos h1 _).le
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    nlinarith
  exact hmain.trans ((mul_le_mul_of_nonneg_right hC_ge (by positivity)).trans
    (mul_le_mul_of_nonneg_left (inv_pow_three_le_rpow_neg ha0 ha1
      (three_le_quadrantThirdDerivBound hρ)) (quadrantThirdDerivBound_pos hρ).le))

/-- Uniform bound on the mixed third partial derivative `∂³J_ρ / ∂y∂x²`. -/
theorem abs_deriv_xxy_gaussianQuadrant_le {ρ : ℝ} (hρ : |ρ| < 1) {x y : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    |deriv (fun v ↦ deriv (fun u ↦ deriv (fun u ↦ gaussianQuadrant ρ u v) u) x) y| ≤
      quadrantThirdDerivBound ρ * (x * y * (1 - x) * (1 - y)) ^ (-quadrantThirdDerivBound ρ) := by
  rw [(hasDerivAt_gaussianQuadrant_xxy hρ hx hy).deriv]
  set r := √(1 - ρ ^ 2)
  set s := gaussianQuantile x
  set t := gaussianQuantile y
  set w := (t - ρ * s) / r
  set a := x * y * (1 - x) * (1 - y)
  have h1 : 0 < 1 - ρ ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)
  have hrpos : 0 < r := sqrt_one_sub_sq_pos hρ
  have hr3 : r ^ 3 = (1 - ρ ^ 2) ^ (3 / 2 : ℝ) := by
    rw [show r = (1 - ρ ^ 2) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _, ← Real.rpow_natCast,
      ← Real.rpow_mul h1.le]
    norm_num
  have hx01 : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
  have hy01 : 0 < y * (1 - y) := mul_pos hy.1 (sub_pos.2 hy.2)
  have ha0 : 0 < a := by
    have : a = (x * (1 - x)) * (y * (1 - y)) := by ring
    rw [this]; exact mul_pos hx01 hy01
  have ha1 : a ≤ 1 := by
    have h1x : x * (1 - x) ≤ 1 := by nlinarith [hx.1, hx.2]
    have h1y : y * (1 - y) ≤ 1 := by nlinarith [hy.1, hy.2]
    have : a = (x * (1 - x)) * (y * (1 - y)) := by ring
    rw [this]; nlinarith
  have hs_half := exp_half_sq_gaussianQuantile_le hx
  have ht_half := exp_half_sq_gaussianQuantile_le hy
  have hE1 : Real.exp (s ^ 2 / 2) ≤ a⁻¹ := by
    refine hs_half.trans (inv_anti₀ ha0 ?_)
    have : a = (x * (1 - x)) * (y * (1 - y)) := by ring
    rw [this]; exact mul_le_of_le_one_right hx01.le (by nlinarith [hy.1, hy.2])
  have hE2 : Real.exp (t ^ 2 / 2) ≤ a⁻¹ := by
    refine ht_half.trans (inv_anti₀ ha0 ?_)
    have : a = (x * (1 - x)) * (y * (1 - y)) := by ring
    rw [this]; exact mul_le_of_le_one_left hy01.le (by nlinarith [hx.1, hx.2])
  have hw_le : |w| ≤ (|t| + |s|) / r := by
    rw [abs_div, abs_of_pos hrpos]
    refine div_le_div_of_nonneg_right ?_ hrpos.le
    calc |t - ρ * s| ≤ |t| + |ρ * s| := abs_sub _ _
      _ = |t| + |ρ| * |s| := by rw [abs_mul]
      _ ≤ |t| + 1 * |s| := by linarith [mul_le_mul_of_nonneg_right hρ.le (abs_nonneg s)]
      _ = |t| + |s| := by ring
  have hφ_prod :
      (φ s)⁻¹ * (φ t)⁻¹ * φ w ≤ √(2 * π) * Real.exp (s ^ 2 / 2) * Real.exp (t ^ 2 / 2) := by
    rw [gaussianPDFReal_std_eq s, gaussianPDFReal_std_eq t, gaussianPDFReal_std_eq w]
    have hinv_s : ((√(2 * π))⁻¹ * Real.exp (-s ^ 2 / 2))⁻¹ = √(2 * π) * Real.exp (s ^ 2 / 2) := by
      rw [mul_inv, inv_inv, ← Real.exp_neg]; congr 2; ring
    have hinv_t : ((√(2 * π))⁻¹ * Real.exp (-t ^ 2 / 2))⁻¹ = √(2 * π) * Real.exp (t ^ 2 / 2) := by
      rw [mul_inv, inv_inv, ← Real.exp_neg]; congr 2; ring
    rw [hinv_s, hinv_t]
    have hexpw : Real.exp (-w ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg w])
    calc √(2 * π) * Real.exp (s ^ 2 / 2) * (√(2 * π) * Real.exp (t ^ 2 / 2)) *
            ((√(2 * π))⁻¹ * Real.exp (-w ^ 2 / 2))
        ≤ √(2 * π) * Real.exp (s ^ 2 / 2) * (√(2 * π) * Real.exp (t ^ 2 / 2)) *
            ((√(2 * π))⁻¹ * 1) := by gcongr
      _ = √(2 * π) * Real.exp (s ^ 2 / 2) * Real.exp (t ^ 2 / 2) := by
          field_simp [(Real.sqrt_pos.2 (by positivity : 0 < 2 * π)).ne']
  have habs_st : |t| + |s| ≤ 2 * a⁻¹ := by
    linarith [abs_le_exp_half_sq s, abs_le_exp_half_sq t, hE1, hE2]
  have hmain : |ρ / (1 - ρ ^ 2) * w * (φ s)⁻¹ * (φ t)⁻¹ * φ w| ≤
      (2 * √(2 * π) / r ^ 3) * a⁻¹ ^ 3 := by
    have hφs_nn : 0 ≤ φ s := gaussianPDFReal_nonneg 0 1 s
    have hφt_nn : 0 ≤ φ t := gaussianPDFReal_nonneg 0 1 t
    have hφw_nn : 0 ≤ φ w := gaussianPDFReal_nonneg 0 1 w
    have hrew : ρ / (1 - ρ ^ 2) * w * (φ s)⁻¹ * (φ t)⁻¹ * φ w =
        (ρ / (1 - ρ ^ 2)) * w * ((φ s)⁻¹ * (φ t)⁻¹ * φ w) := by ring
    rw [hrew, abs_mul, abs_mul, abs_div, abs_of_pos h1,
      abs_of_nonneg (by positivity : 0 ≤ (φ s)⁻¹ * (φ t)⁻¹ * φ w)]
    have h1eq : 1 - ρ ^ 2 = r ^ 2 := (Real.sq_sqrt h1.le).symm
    calc |ρ| / (1 - ρ ^ 2) * |w| * ((φ s)⁻¹ * (φ t)⁻¹ * φ w)
        ≤ 1 / r ^ 2 * ((|t| + |s|) / r) *
            (√(2 * π) * (Real.exp (s ^ 2 / 2) * Real.exp (t ^ 2 / 2))) := by
          rw [h1eq]
          refine mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hρ.le (sq_nonneg r))
            hw_le (abs_nonneg w) (by positivity)) ?_ (by positivity) (by positivity)
          linarith [hφ_prod]
      _ ≤ 1 / r ^ 2 * (2 * a⁻¹ / r) * (√(2 * π) * (a⁻¹ * a⁻¹)) := by gcongr
      _ = (2 * √(2 * π) / r ^ 3) * a⁻¹ ^ 3 := by field_simp [hrpos.ne']
  have hsqrt2pi : √(2 * π) ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_lt_four]
  have hC_ge : 2 * √(2 * π) / r ^ 3 ≤ quadrantThirdDerivBound ρ := by
    rw [quadrantThirdDerivBound, hr3]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos h1 _).le
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    nlinarith
  exact hmain.trans ((mul_le_mul_of_nonneg_right hC_ge (by positivity)).trans
    (mul_le_mul_of_nonneg_left (inv_pow_three_le_rpow_neg ha0 ha1
      (three_le_quadrantThirdDerivBound hρ)) (quadrantThirdDerivBound_pos hρ).le))

/-- Uniform bound on the pure third partial derivative `∂³J_ρ / ∂y³`. -/
theorem abs_deriv_yyy_gaussianQuadrant_le {ρ : ℝ} (hρ : |ρ| < 1) {x y : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    |deriv (fun v ↦ deriv (fun v ↦ deriv (fun v ↦ gaussianQuadrant ρ x v) v) v) y| ≤
      quadrantThirdDerivBound ρ * (x * y * (1 - x) * (1 - y)) ^ (-quadrantThirdDerivBound ρ) := by
  have hsymm : (fun v ↦ gaussianQuadrant ρ x v) = (fun v ↦ gaussianQuadrant ρ v x) :=
    funext fun v ↦ gaussianQuadrant_comm hρ.le x v
  rw [hsymm]
  have h := abs_deriv_xxx_gaussianQuadrant_le hρ hy hx
  rwa [show y * x * (1 - y) * (1 - x) = x * y * (1 - x) * (1 - y) by ring] at h

/-- Uniform bound on the mixed third partial derivative `∂³J_ρ / ∂x∂y²`, symmetric to
`abs_deriv_xxy_gaussianQuadrant_le`. -/
theorem abs_deriv_xyy_gaussianQuadrant_le {ρ : ℝ} (hρ : |ρ| < 1) {x y : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    |deriv (fun u ↦ deriv (fun v ↦ deriv (fun v ↦ gaussianQuadrant ρ u v) v) y) x| ≤
      quadrantThirdDerivBound ρ * (x * y * (1 - x) * (1 - y)) ^ (-quadrantThirdDerivBound ρ) := by
  have hsymm : (fun u ↦ deriv (fun v ↦ deriv (fun v ↦ gaussianQuadrant ρ u v) v) y) =
      (fun u ↦ deriv (fun v ↦ deriv (fun v ↦ gaussianQuadrant ρ v u) v) y) := by
    ext u
    simp_rw [gaussianQuadrant_comm hρ.le u]
  rw [hsymm]
  have h := abs_deriv_xxy_gaussianQuadrant_le hρ hy hx
  rwa [show y * x * (1 - y) * (1 - x) = x * y * (1 - x) * (1 - y) by ring] at h

/-! ### Plackett's identity and `|∂J_ρ / ∂ρ| ≤ (1 - ρ²) ^ (-3 / 2)` -/

/-- **Plackett's identity**: for `|ρ| < 1` and `x, y ∈ (0, 1)`, the derivative of
`r ↦ J_r(x, y)` at `ρ` is the bivariate Gaussian density at `(Φ⁻¹ x, Φ⁻¹ y)`:
`(2π √(1 - ρ²))⁻¹ exp (-(s² - 2ρst + t²) / (2(1 - ρ²)))`. -/
theorem hasDerivAt_gaussianQuadrant_rho {ρ : ℝ} (hρ : |ρ| < 1) {x y : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    HasDerivAt (fun r ↦ gaussianQuadrant r x y)
      ((2 * π * √(1 - ρ ^ 2))⁻¹ *
        Real.exp (-(gaussianQuantile x ^ 2 - 2 * ρ * gaussianQuantile x * gaussianQuantile y +
          gaussianQuantile y ^ 2) / (2 * (1 - ρ ^ 2)))) ρ := by
  set s := gaussianQuantile x
  set t := gaussianQuantile y
  have hρ_mem : ρ ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 hρ
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.1 isOpen_Ioo ρ hρ_mem
  set δ' := δ / 2
  have hδ'pos : 0 < δ' := half_pos hδpos
  have hIcc_sub : Icc (ρ - δ') (ρ + δ') ⊆ Ioo (-1) 1 := fun r hr ↦ by
    apply hδsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [δ'] at hr
    constructor <;> linarith [hr.1, hr.2]
  have hρ_nhds : Icc (ρ - δ') (ρ + δ') ∈ 𝓝 ρ := Icc_mem_nhds (by linarith) (by linarith)
  set m := min (1 - (ρ - δ') ^ 2) (1 - (ρ + δ') ^ 2)
  have hm_pos : 0 < m := by
    refine lt_min ?_ ?_
    · exact sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (abs_lt.2 (hIcc_sub ⟨le_rfl, by linarith⟩)))
    · exact sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (abs_lt.2 (hIcc_sub ⟨by linarith, le_rfl⟩)))
  have hm_le : ∀ r ∈ Icc (ρ - δ') (ρ + δ'), m ≤ 1 - r ^ 2 := fun r hr ↦ by
    have hsq : r ^ 2 ≤ max ((ρ - δ') ^ 2) ((ρ + δ') ^ 2) := by
      rcases le_total 0 r with hr0 | hr0
      · exact le_max_of_le_right
          (sq_le_sq.2 (by rw [abs_of_nonneg hr0]; exact le_trans hr.2 (le_abs_self _)))
      · exact le_max_of_le_left
          (sq_le_sq.2 (by rw [abs_of_nonpos hr0]; exact le_trans (neg_le_neg hr.1) (neg_le_abs _)))
    rcases le_max_iff.1 hsq with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  set F : ℝ → ℝ → ℝ := fun r u ↦ φ u * Φ ((t - r * u) / √(1 - r ^ 2))
  set F' : ℝ → ℝ → ℝ := fun r u ↦
    φ u * φ ((t - r * u) / √(1 - r ^ 2)) * ((r * t - u) / (1 - r ^ 2) ^ (3 / 2 : ℝ))
  have hdiff : ∀ u : ℝ, ∀ r ∈ Icc (ρ - δ') (ρ + δ'), HasDerivAt (F · u) (F' r u) r := by
    intro u r hr
    have hr1 : 0 < 1 - r ^ 2 := lt_of_lt_of_le hm_pos (hm_le r hr)
    have hsqrt : HasDerivAt (fun z ↦ √(1 - z ^ 2)) (-r / √(1 - r ^ 2)) r := by
      have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-2 * r) r := by
        simpa [two_mul] using ((hasDerivAt_pow 2 r).const_sub 1)
      have h2 := (Real.hasDerivAt_sqrt hr1.ne').comp r h1
      refine h2.congr_deriv ?_
      ring
    have hnum : HasDerivAt (fun z : ℝ ↦ t - z * u) (-u) r := by
      simpa using ((hasDerivAt_id r).mul_const u).const_sub t
    have hquot : HasDerivAt (fun z : ℝ ↦ (t - z * u) / √(1 - z ^ 2))
        ((r * t - u) / (1 - r ^ 2) ^ (3 / 2 : ℝ)) r := by
      have hq := hnum.div hsqrt (Real.sqrt_pos.2 hr1).ne'
      refine hq.congr_deriv ?_
      have h32 : (1 - r ^ 2) ^ (3 / 2 : ℝ) = (1 - r ^ 2) * √(1 - r ^ 2) := by
        rw [Real.sqrt_eq_rpow, mul_comm, ← Real.rpow_add_one hr1.ne']
        congr 1; norm_num
      have hsq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hr1.le
      rw [h32]
      field_simp [(Real.sqrt_pos.2 hr1).ne', hr1.ne']
      rw [hsq]; ring
    have hcomp := ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp r hquot).const_mul (φ u)
    exact hcomp.congr_deriv (by simp only [F']; ring)
  set bound : ℝ → ℝ := fun u ↦ φ u * ((|t| + |u|) / m ^ (3 / 2 : ℝ))
  have hbound_int : Integrable bound (volume.restrict (Iic s)) := by
    have hφ_int : Integrable φ volume := integrable_gaussianPDFReal 0 1
    have hmul_int : Integrable (fun u : ℝ ↦ φ u * |u|) volume := by
      have hmem : Integrable (fun u : ℝ ↦ |u|) (gaussianReal 0 1) :=
        ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integrable_withDensity_iff (measurable_gaussianPDF 0 1)
          (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hmem
      simpa only [toReal_gaussianPDF, smul_eq_mul, mul_comm] using hmem
    have htot : Integrable bound volume := by
      have : bound = fun u ↦ (|t| / m ^ (3 / 2 : ℝ)) * φ u +
          (1 / m ^ (3 / 2 : ℝ)) * (φ u * |u|) := by
        ext u; simp only [bound]; ring
      rw [this]
      exact (hφ_int.const_mul _).add (hmul_int.const_mul _)
    exact htot.integrableOn
  have h_le : ∀ u : ℝ, ∀ r ∈ Icc (ρ - δ') (ρ + δ'), ‖F' r u‖ ≤ bound u := by
    intro u r hr
    have hr1 : 0 < 1 - r ^ 2 := lt_of_lt_of_le hm_pos (hm_le r hr)
    have hrabs : |r| ≤ 1 := (abs_lt.2 (hIcc_sub hr)).le
    rw [Real.norm_eq_abs]
    simp only [F', bound, abs_mul, abs_div, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _),
      abs_of_pos (Real.rpow_pos_of_pos hr1 _)]
    have hφle : φ ((t - r * u) / √(1 - r ^ 2)) ≤ 1 := gaussianPDFReal_std_le_one _
    have hnum : |r * t - u| ≤ |t| + |u| := by
      calc |r * t - u| ≤ |r * t| + |u| := abs_sub _ _
        _ = |r| * |t| + |u| := by rw [abs_mul]
        _ ≤ 1 * |t| + |u| := by gcongr
        _ = |t| + |u| := by ring
    have hden : m ^ (3 / 2 : ℝ) ≤ (1 - r ^ 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hm_pos.le (hm_le r hr) (by norm_num)
    calc φ u * φ ((t - r * u) / √(1 - r ^ 2)) * (|r * t - u| / (1 - r ^ 2) ^ (3 / 2 : ℝ))
        ≤ φ u * 1 * ((|t| + |u|) / m ^ (3 / 2 : ℝ)) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hφle (gaussianPDFReal_nonneg 0 1 u))
            (div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hm_pos _) hden)
            (by positivity)
            (mul_nonneg (gaussianPDFReal_nonneg 0 1 u) zero_le_one)
      _ = φ u * ((|t| + |u|) / m ^ (3 / 2 : ℝ)) := by rw [mul_one]
  have hF_meas : ∀ᶠ r in 𝓝 ρ, AEStronglyMeasurable (F r) (volume.restrict (Iic s)) := by
    filter_upwards [hρ_nhds] with r _
    exact ((continuous_gaussianPDFReal 0 1).mul
      ((continuous_cdf_gaussianReal 0 one_ne_zero).comp (by fun_prop))).aestronglyMeasurable
  have hF_int : Integrable (F ρ) (volume.restrict (Iic s)) := by
    have hc : Continuous (fun u ↦ Φ ((t - ρ * u) / √(1 - ρ ^ 2))) :=
      (continuous_cdf_gaussianReal 0 one_ne_zero).comp (by fun_prop)
    exact ((integrable_gaussianPDFReal 0 1).mul_bdd hc.aestronglyMeasurable (c := 1)
      (ae_of_all _ fun u ↦ (Real.norm_of_nonneg (cdf_nonneg _ _)).trans_le
        (cdf_le_one _ _))).integrableOn
  have hF'_meas : AEStronglyMeasurable (F' ρ) (volume.restrict (Iic s)) :=
    (((continuous_gaussianPDFReal 0 1).mul
      ((continuous_gaussianPDFReal 0 1).comp (by fun_prop))).mul (by fun_prop)).aestronglyMeasurable
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hρ_nhds hF_meas hF_int
    hF'_meas (ae_of_all _ h_le) hbound_int (ae_of_all _ hdiff)).2
  -- Evaluate `∫ u in Iic s, F' ρ u` by the Fundamental Theorem of Calculus.
  set G : ℝ → ℝ := fun u ↦ (2 * π * √(1 - ρ ^ 2))⁻¹ *
    Real.exp (-(u ^ 2 - 2 * ρ * u * t + t ^ 2) / (2 * (1 - ρ ^ 2)))
  have hρ1 : 0 < 1 - ρ ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (F' ρ u) u := by
    intro u
    have hpoly : HasDerivAt (fun v : ℝ ↦ -(v ^ 2 - 2 * ρ * v * t + t ^ 2) / (2 * (1 - ρ ^ 2)))
        ((ρ * t - u) / (1 - ρ ^ 2)) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ v ^ 2 - 2 * ρ * v * t + t ^ 2) (2 * u - 2 * ρ * t) u := by
        have hp :=
          ((hasDerivAt_pow 2 u).sub (((hasDerivAt_id u).const_mul (2 * ρ)).mul_const t)).add_const
            (t ^ 2)
        exact hp.congr_deriv (by simp)
      refine ((h1.neg).div_const (2 * (1 - ρ ^ 2))).congr_deriv ?_
      field_simp [hρ1.ne']
      ring
    have hG' := (hpoly.exp).const_mul (2 * π * √(1 - ρ ^ 2))⁻¹
    refine hG'.congr_deriv ?_
    simp only [F', gaussianPDFReal_std_eq]
    have h32 : (1 - ρ ^ 2) ^ (3 / 2 : ℝ) = (1 - ρ ^ 2) * √(1 - ρ ^ 2) := by
      rw [Real.sqrt_eq_rpow, mul_comm, ← Real.rpow_add_one hρ1.ne']
      congr 1; norm_num
    have hmul_sqrt : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hexp_eq : Real.exp (-u ^ 2 / 2) * Real.exp (-((t - ρ * u) / √(1 - ρ ^ 2)) ^ 2 / 2) =
        Real.exp (-(u ^ 2 - 2 * ρ * u * t + t ^ 2) / (2 * (1 - ρ ^ 2))) := by
      rw [← Real.exp_add]
      congr 1
      rw [div_pow, Real.sq_sqrt hρ1.le]
      field_simp [hρ1.ne']
      ring
    rw [h32]
    symm
    calc (√(2 * π))⁻¹ * Real.exp (-u ^ 2 / 2) *
            ((√(2 * π))⁻¹ * Real.exp (-((t - ρ * u) / √(1 - ρ ^ 2)) ^ 2 / 2)) *
            ((ρ * t - u) / ((1 - ρ ^ 2) * √(1 - ρ ^ 2)))
        = ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) *
            (Real.exp (-u ^ 2 / 2) * Real.exp (-((t - ρ * u) / √(1 - ρ ^ 2)) ^ 2 / 2)) *
            ((ρ * t - u) / ((1 - ρ ^ 2) * √(1 - ρ ^ 2))) := by ring
      _ = (2 * π * √(1 - ρ ^ 2))⁻¹ *
            (Real.exp (-(u ^ 2 - 2 * ρ * u * t + t ^ 2) / (2 * (1 - ρ ^ 2))) *
              ((ρ * t - u) / (1 - ρ ^ 2))) := by
          rw [hmul_sqrt, hexp_eq]
          field_simp [hρ1.ne', (Real.sqrt_pos.2 hρ1).ne', Real.pi_ne_zero]
  have hG_tendsto : Tendsto G atBot (𝓝 0) := by
    have hcomp : Tendsto (fun u : ℝ ↦ -(u ^ 2 - 2 * ρ * u * t + t ^ 2) / (2 * (1 - ρ ^ 2)))
        atBot atBot := by
      refine Filter.tendsto_atBot_mono (f := fun u : ℝ ↦ -(1 / 2) * u ^ 2) ?_ ?_
      · intro u
        have hquad : (1 - ρ ^ 2) * u ^ 2 ≤ u ^ 2 - 2 * ρ * u * t + t ^ 2 := by
          nlinarith [sq_nonneg (ρ * u - t)]
        have : -((u ^ 2 - 2 * ρ * u * t + t ^ 2) / (2 * (1 - ρ ^ 2))) ≤
            -((1 - ρ ^ 2) * u ^ 2 / (2 * (1 - ρ ^ 2))) :=
          neg_le_neg (div_le_div_of_nonneg_right hquad (by positivity))
        rw [neg_div]
        refine this.trans_eq ?_
        field_simp [hρ1.ne']
      · have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atBot atTop := by
          have h1 : Tendsto (fun u : ℝ ↦ |u| ^ 2) atBot atTop :=
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Filter.tendsto_abs_atBot_atTop
          exact h1.congr fun u ↦ sq_abs u
        have hhalf := hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        have hneg : Tendsto (fun u : ℝ ↦ -(1 / 2 * u ^ 2)) atBot atBot :=
          Filter.tendsto_neg_atTop_atBot.comp hhalf
        simpa only [neg_mul] using hneg
    simpa [G] using (Real.tendsto_exp_atBot.comp hcomp).const_mul (2 * π * √(1 - ρ ^ 2))⁻¹
  have hF'_int : IntegrableOn (F' ρ) (Iic s) volume :=
    hbound_int.mono' hF'_meas (ae_of_all _ fun u ↦ h_le u ρ ⟨by linarith, by linarith⟩)
  have hint_eq : ∫ u in Iic s, F' ρ u = G s := by
    have hftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' (a := s)
      (fun u _ ↦ hG_deriv u) hF'_int hG_tendsto
    simpa using hftc
  rw [hint_eq] at hparam
  refine hparam.congr_of_eventuallyEq ?_
  filter_upwards [hρ_nhds] with r hr
  have hr_abs : |r| < 1 := abs_lt.2 (hIcc_sub hr)
  conv_lhs => rw [← cdf_gaussianQuantile hx, ← cdf_gaussianQuantile hy]
  rw [gaussianQuadrant_cdf_cdf, measureReal_correlatedGaussian_setOf_le_and_le hr_abs]

/-- For any `|ρ| < 1` and `x, y ∈ (0, 1)`,
`|∂J_ρ(x, y) / ∂ρ| ≤ (1 - ρ²) ^ (-3 / 2)`. -/
theorem abs_deriv_gaussianQuadrant_rho_le {ρ : ℝ} (hρ : |ρ| < 1) {x y : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    |deriv (fun r ↦ gaussianQuadrant r x y) ρ| ≤ (1 - ρ ^ 2) ^ (-(3 : ℝ) / 2) := by
  rw [(hasDerivAt_gaussianQuadrant_rho hρ hx hy).deriv]
  set s := gaussianQuantile x
  set t := gaussianQuantile y
  have hρ1 : 0 < 1 - ρ ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)
  have hρ1le : 1 - ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
  rw [abs_of_pos (by positivity)]
  have hquad : 0 ≤ s ^ 2 - 2 * ρ * s * t + t ^ 2 := by
    nlinarith [sq_nonneg (s - ρ * t), hρ1, sq_nonneg t]
  have hexp : Real.exp (-(s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2))) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hquad) (by positivity))
  have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  calc (2 * π * √(1 - ρ ^ 2))⁻¹ *
          Real.exp (-(s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2)))
      ≤ (1 * √(1 - ρ ^ 2))⁻¹ * 1 := by
        gcongr
    _ = (1 - ρ ^ 2) ^ (-(1 : ℝ) / 2) := by
        rw [one_mul, mul_one, Real.sqrt_eq_rpow, ← Real.rpow_neg hρ1.le]
        congr 1; ring
    _ ≤ (1 - ρ ^ 2) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hρ1 hρ1le (by norm_num)

/-! ### Continuous bound `γ(ρ, ε)` on partial derivatives of orders 1 to 3 -/

/-- Explicit continuous bound `γ(ρ, ε)` on `(-1, 1) × (0, 1 / 2)` for derivatives of orders 1–3. -/
noncomputable def quadrantDerivBound (ρ ε : ℝ) : ℝ :=
  1 + (√(2 * π) * Real.exp 1) / (√(1 - ρ ^ 2) * ε ^ 2) +
    quadrantThirdDerivBound ρ * (ε ^ 4) ^ (-quadrantThirdDerivBound ρ)

/-- Closed-form formula for `quadrantDerivBound ρ ε`. -/
theorem quadrantDerivBound_eq (ρ ε : ℝ) :
    quadrantDerivBound ρ ε =
      1 + (√(2 * π) * Real.exp 1) / (√(1 - ρ ^ 2) * ε ^ 2) +
        quadrantThirdDerivBound ρ * (ε ^ 4) ^ (-quadrantThirdDerivBound ρ) := by rfl

/-- `quadrantDerivBound` is continuous on `(-1, 1) × (0, 1 / 2)`. -/
theorem continuousOn_quadrantDerivBound :
    ContinuousOn (Function.uncurry quadrantDerivBound) (Ioo (-1) 1 ×ˢ Ioo 0 (1 / 2)) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ √(1 - p.1 ^ 2) * p.2 ^ 2)
      (Ioo (-1) 1 ×ˢ Ioo 0 (1 / 2)) := by fun_prop
  have h1ne : ∀ p ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (1 / 2), √(1 - p.1 ^ 2) * p.2 ^ 2 ≠ 0 := by
    intro p hp
    have := sqrt_one_sub_sq_pos (abs_lt.2 hp.1)
    have := hp.2.1
    positivity
  have hC : ContinuousOn (fun p : ℝ × ℝ ↦ quadrantThirdDerivBound p.1)
      (Ioo (-1) 1 ×ˢ Ioo 0 (1 / 2)) :=
    continuousOn_quadrantThirdDerivBound.comp continuousOn_fst fun p hp ↦ hp.1
  have hpow : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 ^ 4) ^ (-quadrantThirdDerivBound p.1))
      (Ioo (-1) 1 ×ˢ Ioo 0 (1 / 2)) :=
    ContinuousOn.rpow (by fun_prop) hC.neg fun p hp ↦ Or.inl (pow_pos hp.2.1 4).ne'
  exact (continuousOn_const.add (continuousOn_const.div h1 h1ne)).add (hC.mul hpow)

/-- `quadrantDerivBound ρ ε ≥ 0` for `|ρ| < 1` and `ε ∈ (0, 1 / 2)`. -/
theorem quadrantDerivBound_nonneg {ρ ε : ℝ} (hρ : |ρ| < 1) (hε0 : 0 < ε) (_hε1 : ε < 1 / 2) :
    0 ≤ quadrantDerivBound ρ ε := by
  have hC : 0 < quadrantThirdDerivBound ρ := quadrantThirdDerivBound_pos hρ
  have hr : 0 < √(1 - ρ ^ 2) := sqrt_one_sub_sq_pos hρ
  rw [quadrantDerivBound]
  positivity

/-- On `[ε, 1 - ε]²` (with `ε ∈ (0, 1 / 2)`, `|ρ| < 1`), every partial derivative
of `J_ρ` of order `1`, `2`, or `3` is bounded in absolute value by `γ(ρ, ε)`. -/
theorem abs_partial_gaussianQuadrant_le {ρ ε : ℝ} (hρ : |ρ| < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {x y : ℝ} (hx : x ∈ Icc ε (1 - ε)) (hy : y ∈ Icc ε (1 - ε)) :
    |deriv (fun u ↦ gaussianQuadrant ρ u y) x| ≤ quadrantDerivBound ρ ε ∧
    |deriv (fun v ↦ gaussianQuadrant ρ x v) y| ≤ quadrantDerivBound ρ ε ∧
    |deriv (fun u ↦ deriv (fun u ↦ gaussianQuadrant ρ u y) u) x| ≤ quadrantDerivBound ρ ε ∧
    |deriv (fun u ↦ deriv (fun v ↦ gaussianQuadrant ρ u v) y) x| ≤ quadrantDerivBound ρ ε ∧
    |deriv (fun v ↦ deriv (fun v ↦ gaussianQuadrant ρ x v) v) y| ≤ quadrantDerivBound ρ ε ∧
    |deriv (fun u ↦ deriv (fun u ↦ deriv (fun u ↦ gaussianQuadrant ρ u y) u) u) x| ≤
      quadrantDerivBound ρ ε ∧
    |deriv (fun v ↦ deriv (fun u ↦ deriv (fun u ↦ gaussianQuadrant ρ u v) u) x) y| ≤
      quadrantDerivBound ρ ε ∧
    |deriv (fun u ↦ deriv (fun v ↦ deriv (fun v ↦ gaussianQuadrant ρ u v) v) y) x| ≤
      quadrantDerivBound ρ ε ∧
    |deriv (fun v ↦ deriv (fun v ↦ deriv (fun v ↦ gaussianQuadrant ρ x v) v) v) y| ≤
      quadrantDerivBound ρ ε := by
  have hxoo : x ∈ Ioo 0 1 := ⟨lt_of_lt_of_le hε0 hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩
  have hyoo : y ∈ Ioo 0 1 := ⟨lt_of_lt_of_le hε0 hy.1, lt_of_le_of_lt hy.2 (by linarith)⟩
  have h1 : 0 < 1 - ρ ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)
  have hrpos : 0 < √(1 - ρ ^ 2) := sqrt_one_sub_sq_pos hρ
  have hCpos : 0 < quadrantThirdDerivBound ρ := quadrantThirdDerivBound_pos hρ
  have hT2_nonneg : 0 ≤ (√(2 * π) * Real.exp 1) / (√(1 - ρ ^ 2) * ε ^ 2) := by positivity
  have hT3_nonneg : 0 ≤ quadrantThirdDerivBound ρ * (ε ^ 4) ^ (-quadrantThirdDerivBound ρ) := by
    positivity
  have hε2_le_x : ε ^ 2 ≤ x * (1 - x) := by nlinarith [hx.1, hx.2, hε0]
  have hε2_le_y : ε ^ 2 ≤ y * (1 - y) := by nlinarith [hy.1, hy.2, hε0]
  have hε4_le : ε ^ 4 ≤ x * y * (1 - x) * (1 - y) := by
    have : x * y * (1 - x) * (1 - y) = (x * (1 - x)) * (y * (1 - y)) := by ring
    rw [this]; nlinarith [sq_nonneg ε]
  have hthird_le : quadrantThirdDerivBound ρ *
      (x * y * (1 - x) * (1 - y)) ^ (-quadrantThirdDerivBound ρ) ≤ quadrantDerivBound ρ ε := by
    have hrpow : (x * y * (1 - x) * (1 - y)) ^ (-quadrantThirdDerivBound ρ) ≤
        (ε ^ 4) ^ (-quadrantThirdDerivBound ρ) :=
      Real.rpow_le_rpow_of_nonpos (pow_pos hε0 4) hε4_le (neg_nonpos.2 hCpos.le)
    have hmul := mul_le_mul_of_nonneg_left hrpow hCpos.le
    rw [quadrantDerivBound]; linarith
  have hsecond_aux : ∀ z ∈ Icc ε (1 - ε), ∀ w : ℝ,
      (√(1 - ρ ^ 2))⁻¹ * (φ (gaussianQuantile z))⁻¹ * φ w ≤ quadrantDerivBound ρ ε := by
    intro z hz w
    have hzoo : z ∈ Ioo 0 1 := ⟨lt_of_lt_of_le hε0 hz.1, lt_of_le_of_lt hz.2 (by linarith)⟩
    have hφinv : (φ (gaussianQuantile z))⁻¹ * φ w ≤ Real.exp (gaussianQuantile z ^ 2 / 2) := by
      rw [gaussianPDFReal_std_eq (gaussianQuantile z), gaussianPDFReal_std_eq w, mul_inv, inv_inv,
        ← Real.exp_neg]
      have h1w : Real.exp (-w ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg w])
      have h2z : -(-gaussianQuantile z ^ 2 / 2) = gaussianQuantile z ^ 2 / 2 := by ring
      rw [h2z]
      calc √(2 * π) * Real.exp (gaussianQuantile z ^ 2 / 2) *
              ((√(2 * π))⁻¹ * Real.exp (-w ^ 2 / 2))
          ≤ √(2 * π) * Real.exp (gaussianQuantile z ^ 2 / 2) * ((√(2 * π))⁻¹ * 1) := by gcongr
        _ = Real.exp (gaussianQuantile z ^ 2 / 2) := by
            field_simp [(Real.sqrt_pos.2 (by positivity : 0 < 2 * π)).ne']
    have hzε : ε ^ 2 ≤ z * (1 - z) := by nlinarith [hz.1, hz.2, hε0]
    have hexp_le : Real.exp (gaussianQuantile z ^ 2 / 2) ≤ √(2 * π) * Real.exp 1 * (ε ^ 2)⁻¹ := by
      have h1' := (exp_half_sq_gaussianQuantile_le hzoo).trans (inv_anti₀ (pow_pos hε0 2) hzε)
      have hge1 : 1 ≤ √(2 * π) * Real.exp 1 := by
        have : (1 : ℝ) ≤ √(2 * π) := by rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
        have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        nlinarith
      exact h1'.trans (le_mul_of_one_le_left (by positivity) hge1)
    calc (√(1 - ρ ^ 2))⁻¹ * (φ (gaussianQuantile z))⁻¹ * φ w
        = (√(1 - ρ ^ 2))⁻¹ * ((φ (gaussianQuantile z))⁻¹ * φ w) := by ring
      _ ≤ (√(1 - ρ ^ 2))⁻¹ * (√(2 * π) * Real.exp 1 * (ε ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (hφinv.trans hexp_le) (by positivity)
      _ = (√(2 * π) * Real.exp 1) / (√(1 - ρ ^ 2) * ε ^ 2) := by
          field_simp [hrpos.ne', hε0.ne']
      _ ≤ quadrantDerivBound ρ ε := by rw [quadrantDerivBound]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [deriv_gaussianQuadrant_left hρ hxoo hyoo, abs_of_nonneg (cdf_nonneg _ _)]
    exact (cdf_le_one _ _).trans (by rw [quadrantDerivBound]; linarith)
  · rw [deriv_gaussianQuadrant_right hρ hxoo hyoo, abs_of_nonneg (cdf_nonneg _ _)]
    exact (cdf_le_one _ _).trans (by rw [quadrantDerivBound]; linarith)
  · have hφx := gaussianPDFReal_pos 0 1 (gaussianQuantile x) one_ne_zero
    have hφw := gaussianPDFReal_pos 0 1
      ((gaussianQuantile y - ρ * gaussianQuantile x) / √(1 - ρ ^ 2)) one_ne_zero
    rw [(hasDerivAt_gaussianQuadrant_left_left hρ hxoo hyoo).deriv, abs_mul, abs_mul, abs_neg,
      abs_div, abs_of_pos hrpos, abs_of_pos (inv_pos.2 hφx), abs_of_pos hφw]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hρ.le hrpos.le) (by positivity))
      hφw.le).trans ?_
    simpa [one_div] using
      hsecond_aux x hx ((gaussianQuantile y - ρ * gaussianQuantile x) / √(1 - ρ ^ 2))
  · have hφx := gaussianPDFReal_pos 0 1 (gaussianQuantile x) one_ne_zero
    have hφw := gaussianPDFReal_pos 0 1
      ((gaussianQuantile x - ρ * gaussianQuantile y) / √(1 - ρ ^ 2)) one_ne_zero
    have hpos : 0 < (√(1 - ρ ^ 2))⁻¹ * (φ (gaussianQuantile x))⁻¹ *
        φ ((gaussianQuantile x - ρ * gaussianQuantile y) / √(1 - ρ ^ 2)) := by positivity
    rw [(hasDerivAt_gaussianQuadrant_right_left hρ hxoo hyoo).deriv, abs_of_pos hpos]
    exact hsecond_aux x hx _
  · have hφy := gaussianPDFReal_pos 0 1 (gaussianQuantile y) one_ne_zero
    have hφw := gaussianPDFReal_pos 0 1
      ((gaussianQuantile x - ρ * gaussianQuantile y) / √(1 - ρ ^ 2)) one_ne_zero
    rw [(hasDerivAt_gaussianQuadrant_right_right hρ hxoo hyoo).deriv, abs_mul, abs_mul, abs_neg,
      abs_div, abs_of_pos hrpos, abs_of_pos (inv_pos.2 hφy), abs_of_pos hφw]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hρ.le hrpos.le) (by positivity))
      hφw.le).trans ?_
    simpa [one_div] using
      hsecond_aux y hy ((gaussianQuantile x - ρ * gaussianQuantile y) / √(1 - ρ ^ 2))
  · exact (abs_deriv_xxx_gaussianQuadrant_le hρ hxoo hyoo).trans hthird_le
  · exact (abs_deriv_xxy_gaussianQuadrant_le hρ hxoo hyoo).trans hthird_le
  · exact (abs_deriv_xyy_gaussianQuadrant_le hρ hxoo hyoo).trans hthird_le
  · exact (abs_deriv_yyy_gaussianQuadrant_le hρ hxoo hyoo).trans hthird_le

/-! ### Convexity of `a ↦ J_ρ(a, a)` for `ρ ∈ (-1, 0)` -/

/-- The first derivative of the diagonal `a ↦ J_ρ(a, a)` on `(0, 1)`. -/
theorem hasDerivAt_gaussianQuadrant_diag {ρ : ℝ} (hρ : |ρ| < 1) {a : ℝ} (ha : a ∈ Ioo 0 1) :
    HasDerivAt (fun x ↦ gaussianQuadrant ρ x x)
      (2 * Φ (((1 - ρ) / √(1 - ρ ^ 2)) * gaussianQuantile a)) a := by
  have hpair : HasDerivAt (fun x : ℝ ↦ (x, x)) ((1 : ℝ), (1 : ℝ)) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_id a)
  have hf := HasFDerivAt.comp_hasDerivAt (l := Function.uncurry (gaussianQuadrant ρ))
    (f := fun x : ℝ ↦ (x, x)) a (hasFDerivAt_gaussianQuadrant hρ ha ha) hpair
  refine hf.congr_deriv ?_
  have heq : (gaussianQuantile a - ρ * gaussianQuantile a) / √(1 - ρ ^ 2) =
      ((1 - ρ) / √(1 - ρ ^ 2)) * gaussianQuantile a := by ring
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, heq]
  ring

/-- For `ρ ∈ (-1, 0)` and `a ∈ [0, 1]`,
`J_ρ(a, a) + J_ρ(1 - a, 1 - a) ≥ 2 J_ρ(1/2, 1/2) = 1 - arccos ρ / π`. -/
theorem gaussianQuadrant_diag_add_one_sub_ge {ρ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ < 0)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    1 - Real.arccos ρ / π ≤ gaussianQuadrant ρ a a + gaussianQuadrant ρ (1 - a) (1 - a) := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨hρ0, by linarith⟩
  have hrpos : 0 < √(1 - ρ ^ 2) := sqrt_one_sub_sq_pos hρ
  have hhalf : 2 * gaussianQuadrant ρ (1 / 2) (1 / 2) = 1 - Real.arccos ρ / π := by
    rw [gaussianQuadrant_half_half hρ.le]; ring
  rw [← hhalf]
  -- `a ↦ J_ρ(a, a)` has increasing derivative on `(0, 1)` since `(1 - ρ) / √(1 - ρ²) > 0`.
  have hderiv_mono :
      MonotoneOn (deriv fun x ↦ gaussianQuadrant ρ x x) (interior (Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hasDerivAt_gaussianQuadrant_diag hρ hx).deriv,
      (hasDerivAt_gaussianQuadrant_diag hρ hy).deriv]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine monotone_cdf _ (mul_le_mul_of_nonneg_left
      (strictMonoOn_gaussianQuantile.monotoneOn hx hy hxy) (div_nonneg (by linarith) hrpos.le))
  have hconv : ConvexOn ℝ (Icc 0 1) (fun x ↦ gaussianQuadrant ρ x x) :=
    hderiv_mono.convexOn_of_deriv (convex_Icc 0 1)
      ((continuous_gaussianQuadrant hρ.le).comp (continuous_id.prodMk continuous_id)).continuousOn
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hasDerivAt_gaussianQuadrant_diag hρ hx).differentiableAt.differentiableWithinAt)
  have hmid := hconv.2 ⟨ha0, ha1⟩ ⟨sub_nonneg.2 ha1, sub_le_self 1 ha0⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have harg : (1 / 2 : ℝ) * a + 1 / 2 * (1 - a) = 1 / 2 := by ring
  rw [harg] at hmid
  linarith

end CslibFrontier.Foundations.Probability.Gaussian
