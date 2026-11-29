/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
public import CslibFrontier.Foundations.Probability.Reasonable
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
import CslibFrontier.Foundations.BooleanAnalysis.Bonami
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeMoments
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.PolynomialDense
import CslibFrontier.Foundations.Probability.InvarianceSums
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.UniformOn

/-!
# Hypercontractive moment bounds for multivariate Gaussian polynomials

For a multivariate real polynomial `p` of total degree at most `d` evaluated under the standard
Gaussian product measure `γⁿ = Measure.pi fun _ : ι => gaussianReal 0 1`, this module establishes
dimension-free `L_p`-to-`L_2` moment comparison inequalities and their consequences:

* **Finite moments of all orders** (`ProbabilityTheory.memLp_eval_pi_gaussianReal_of_ne_top`,
  `ProbabilityTheory.integrable_abs_eval_rpow_pi_gaussianReal`): every multivariate polynomial lies
  in `L^q(γⁿ)` for every `q ≠ ∞`.
* **Gaussian hypercontractivity for `q ≥ 2`**
  (`ProbabilityTheory.rpow_integral_abs_eval_rpow_le_pi_gaussianReal`):
  `(∫ |p| ^ q dγⁿ) ^ (1 / q) ≤ √(q - 1) ^ d * √(∫ p ^ 2 dγⁿ)`.
* **Gaussian Bonami inequality and reasonableness**
  (`ProbabilityTheory.integral_eval_pow_four_le_pi_gaussianReal`,
  `ProbabilityTheory.isReasonable_eval_pi_gaussianReal`): every degree-`d` polynomial is
  `9 ^ d`-reasonable under `γⁿ`.
* **Reverse `L_2`-to-`L_r` moment comparison for `0 < r ≤ 2`**
  (`ProbabilityTheory.sqrt_integral_eval_sq_le_exp_mul_rpow_pi_gaussianReal`):
  `√(∫ p ^ 2 dγⁿ) ≤ exp (d * (2 / r - 1)) * (∫ |p| ^ r dγⁿ) ^ (1 / r)`, and the combined
  `L_q`-to-`L_r` comparison for `0 < r ≤ 2 ≤ q`.
* **Low-degree Gaussian tail bound**
  (`ProbabilityTheory.measureReal_abs_eval_ge_le_exp_pi_gaussianReal`):
  for `t ≥ √(2 * exp 1) ^ d`, `Pr[|p| ≥ t ‖p‖_2] ≤ exp (-(d / (2 * exp 1)) * t ^ (2 / d))`.
* **Paley–Zygmund anti-concentration**
  (`ProbabilityTheory.sq_one_sub_sq_div_le_measureReal_gt_of_isReasonable`,
  `ProbabilityTheory.sq_one_sub_sq_div_nine_pow_le_measureReal_abs_eval_sub_gt_pi_gaussianReal`):
  for `t ∈ [0, 1]`, `(1 - t ^ 2) ^ 2 / 9 ^ d ≤ Pr[|p - E[p]| > t √(Var p)]`.

Hypercontractivity for `q ≥ 2` is derived from Boolean hypercontractivity on the discrete cube by
approximating each standard Gaussian coordinate with a normalized Rademacher sum of `m` i.i.d.
`±1` signs and passing `m → ∞` using the invariance principle for sums of random variables,
coordinate-wise hybrid telescoping, and Khintchine moment bounds to control the truncation tails.

## Main definitions

* `ProbabilityTheory.IsHypercontractive`: a real random variable `X` on `(Ω, μ)` is
  `d`-hypercontractive when it has finite `L^q` moments for every `q ≠ ∞` and satisfies
  `(∫ |X| ^ q ∂μ) ^ (1 / q) ≤ √(q - 1) ^ d * √(∫ X ^ 2 ∂μ)` for all `q ≥ 2`.

## Main results

* `ProbabilityTheory.IsHypercontractive.isReasonable`,
  `ProbabilityTheory.IsHypercontractive.sqrt_integral_sq_le_exp_mul_rpow`,
  `ProbabilityTheory.IsHypercontractive.measureReal_abs_ge_le_exp`: `9 ^ d`-reasonableness,
  reverse `L_2`-to-`L_r` moment comparison, and stretched-exponential tail bounds for arbitrary
  `d`-hypercontractive random variables.
* `ProbabilityTheory.memLp_eval_pi_gaussianReal_of_ne_top`: polynomials lie in `L^q(γⁿ)` for
  `q ≠ ∞`.
* `ProbabilityTheory.rpow_integral_abs_eval_rpow_le_pi_gaussianReal`,
  `ProbabilityTheory.isHypercontractive_eval_pi_gaussianReal`,
  `ProbabilityTheory.isHypercontractive_eval_stdGaussian`: Gaussian hypercontractivity for
  degree-`d` polynomials under `γⁿ` and `stdGaussian`.
* `ProbabilityTheory.isReasonable_eval_pi_gaussianReal`: degree-`d` Gaussian polynomials are
  `9 ^ d`-reasonable.
* `ProbabilityTheory.sqrt_integral_eval_sq_le_exp_mul_rpow_pi_gaussianReal`: reverse `L_2`-to-`L_r`
  moment comparison for `0 < r ≤ 2`.
* `ProbabilityTheory.rpow_integral_abs_eval_rpow_le_of_le_two_le_pi_gaussianReal`: general
  `L_q`-to-`L_r` moment comparison for `0 < r ≤ 2 ≤ q`.
* `ProbabilityTheory.measureReal_abs_eval_ge_le_exp_pi_gaussianReal`: stretched-exponential tail
  bound for degree-`d` Gaussian polynomials.
* `ProbabilityTheory.sq_one_sub_sq_div_nine_pow_le_measureReal_abs_eval_sub_gt_pi_gaussianReal`:
  variance-normalized Paley–Zygmund anti-concentration under `γⁿ`.
-/

public section

open MeasureTheory Real Finset Filter
open scoped ENNReal NNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### Hypercontractive random variables -/

section HypercontractiveRandomVariable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d d₁ d₂ : ℕ} {X : Ω → ℝ}

/-- A real random variable `X` on `(Ω, μ)` is **`d`-hypercontractive** (in the Bonami–Beckner
sense) when it belongs to `L^q(μ)` for every finite exponent `q ≠ ∞` and satisfies the moment
comparison
`(∫ |X| ^ q ∂μ) ^ (1 / q) ≤ √(q - 1) ^ d * √(∫ X ^ 2 ∂μ)`
for every real `q ≥ 2`. This generalizes `IsReasonable` (at `q = 4`, with constant `9 ^ d`) to
all moments and implies reverse `L²`-to-`L^r` moment bounds (`0 < r ≤ 2`), general `L^q`-to-`L^r`
comparisons, and stretched-exponential tail bounds. -/
structure IsHypercontractive (d : ℕ) (X : Ω → ℝ) (μ : Measure Ω) : Prop where
  /-- Every finite moment of `X` exists. -/
  memLp : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp X q μ
  /-- Hypercontractive `L^q`-to-`L^2` moment comparison for all `q ≥ 2`. -/
  rpow_integral_abs_rpow_le : ∀ {q : ℝ}, 2 ≤ q →
    (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤ √(q - 1) ^ d * √(∫ ω, X ω ^ 2 ∂μ)

/-- A `d₁`-hypercontractive random variable is `d₂`-hypercontractive for every `d₁ ≤ d₂`. -/
theorem IsHypercontractive.mono (hX : IsHypercontractive d₁ X μ) (hd : d₁ ≤ d₂) :
    IsHypercontractive d₂ X μ := by
  refine ⟨hX.memLp, fun {q} hq => (hX.rpow_integral_abs_rpow_le hq).trans ?_⟩
  have h1 : (1 : ℝ) ≤ √(q - 1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ q - 1)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hd) (Real.sqrt_nonneg _)

/-- Hypercontractivity is invariant under scalar multiplication. -/
theorem IsHypercontractive.const_mul (hX : IsHypercontractive d X μ) (c : ℝ) :
    IsHypercontractive d (fun ω => c * X ω) μ := by
  refine ⟨fun q hq => (hX.memLp q hq).const_mul c, fun {q} hq => ?_⟩
  have hq0 : 0 < q := by linarith
  have hL : (∫ ω, |c * X ω| ^ q ∂μ) ^ (1 / q) = |c| * (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) := by
    have heq : (fun ω => |c * X ω| ^ q) = fun ω => |c| ^ q * |X ω| ^ q := by
      funext ω; rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (X ω))]
    rw [heq, integral_const_mul,
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) q)
        (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) q),
      ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hR : √(∫ ω, (c * X ω) ^ 2 ∂μ) = |c| * √(∫ ω, X ω ^ 2 ∂μ) := by
    have heq : (fun ω => (c * X ω) ^ 2) = fun ω => c ^ 2 * X ω ^ 2 := by
      funext ω; ring
    rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  rw [hL, hR]
  calc |c| * (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q)
      ≤ |c| * (√(q - 1) ^ d * √(∫ ω, X ω ^ 2 ∂μ)) :=
        mul_le_mul_of_nonneg_left (hX.rpow_integral_abs_rpow_le hq) (abs_nonneg c)
    _ = √(q - 1) ^ d * (|c| * √(∫ ω, X ω ^ 2 ∂μ)) := by ring

/-- Hypercontractivity depends only on the law of a random variable. -/
theorem HasLaw.isHypercontractive_iff {ν : Measure ℝ} (hX : HasLaw X ν μ) :
    IsHypercontractive d X μ ↔ IsHypercontractive d id ν := by
  have hmem : ∀ q : ℝ≥0∞, MemLp X q μ ↔ MemLp id q ν := fun q =>
    hX.map_eq ▸ (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).symm
  have h2 : ∫ ω, X ω ^ 2 ∂μ = ∫ x, x ^ 2 ∂ν :=
    hX.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
  have hq_int : ∀ {q : ℝ}, 2 ≤ q → ∫ ω, |X ω| ^ q ∂μ = ∫ x, |x| ^ q ∂ν := fun {q} hq =>
    hX.integral_comp (f := fun x : ℝ => |x| ^ q)
      (continuous_abs.rpow_const fun _ => Or.inr (by linarith)).aestronglyMeasurable
  refine ⟨fun h => ⟨fun q hq => (hmem q).1 (h.memLp q hq), fun {q} hq => ?_⟩,
    fun h => ⟨fun q hq => (hmem q).2 (h.memLp q hq), fun {q} hq => ?_⟩⟩
  · simpa only [id_eq, ← hq_int hq, ← h2] using h.rpow_integral_abs_rpow_le hq
  · simpa only [id_eq, hq_int hq, h2] using h.rpow_integral_abs_rpow_le hq

/-- Every `d`-hypercontractive random variable on a finite measure space has integrable `|X| ^ q`
for every real `q ≥ 0`. -/
theorem IsHypercontractive.integrable_abs_rpow [IsFiniteMeasure μ]
    (hX : IsHypercontractive d X μ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun ω => |X ω| ^ q) μ := by
  set k : ℕ := Nat.ceil q + 1
  have hmem := hX.memLp (k : ℝ≥0∞) (ENNReal.natCast_ne_top k)
  have hpow : Integrable (fun ω => ‖X ω‖ ^ k) μ :=
    hmem.integrable_norm_pow (Nat.succ_ne_zero _)
  have hqk : q ≤ (k : ℝ) := by
    have := Nat.le_ceil q
    push_cast [k]
    linarith
  refine ((integrable_const (1 : ℝ)).add hpow).mono'
    ((continuous_abs.rpow_const fun _ => Or.inr hq).comp_aestronglyMeasurable
      hmem.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
  by_cases hle : |X ω| ≤ 1
  · exact (Real.rpow_le_one (abs_nonneg _) hle hq).trans
      (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) k))
  · have hlt : 1 < |X ω| := not_le.1 hle
    have h1 : |X ω| ^ q ≤ |X ω| ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hlt.le hqk
    rw [Real.rpow_natCast, ← Real.norm_eq_abs] at h1
    exact h1.trans (le_add_of_nonneg_left zero_le_one)

/-- Every `d`-hypercontractive random variable satisfies the fourth-moment Bonami inequality
`∫ X ^ 4 ∂μ ≤ 9 ^ d * (∫ X ^ 2 ∂μ) ^ 2`. -/
theorem IsHypercontractive.integral_pow_four_le (hX : IsHypercontractive d X μ) :
    ∫ ω, X ω ^ 4 ∂μ ≤ 9 ^ d * (∫ ω, X ω ^ 2 ∂μ) ^ 2 := by
  have h := hX.rpow_integral_abs_rpow_le (q := 4) (by norm_num)
  have h4 := pow_le_pow_left₀ (Real.rpow_nonneg
    (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _) h 4
  have hL : ((∫ ω, |X ω| ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ)) ^ 4 = ∫ ω, X ω ^ 4 ∂μ := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        (by norm_num)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Even.pow_abs (by decide : Even 4)]
  have h9 : (√(4 - 1 : ℝ) ^ d) ^ 4 = (9 : ℝ) ^ d := by
    rw [← pow_mul, mul_comm, pow_mul, show (4 : ℝ) - 1 = 3 by norm_num,
      show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  have hR : (√(∫ ω, X ω ^ 2 ∂μ)) ^ 4 = (∫ ω, X ω ^ 2 ∂μ) ^ 2 := by
    rw [show √(∫ ω, X ω ^ 2 ∂μ) ^ 4 = (√(∫ ω, X ω ^ 2 ∂μ) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  rw [hL, mul_pow, h9, hR] at h4
  exact h4

/-- Every `d`-hypercontractive random variable is `9 ^ d`-reasonable. -/
theorem IsHypercontractive.isReasonable (hX : IsHypercontractive d X μ) :
    IsReasonable (9 ^ d) X μ :=
  ⟨hX.memLp 4 (by norm_num), hX.integral_pow_four_le⟩

end HypercontractiveRandomVariable

/-! ### Finite moments of multivariate polynomials under the standard Gaussian measure -/

section PolynomialMoments

variable {ι : Type*} [Fintype ι]

/-- Evaluation of a multivariate real polynomial is continuous on `ι → ℝ`. -/
private lemma continuous_eval_mvPolynomial {ι : Type*} [Finite ι] (p : MvPolynomial ι ℝ) :
    Continuous fun z : ι → ℝ => MvPolynomial.eval z p := by
  have := Fintype.ofFinite ι
  simp only [MvPolynomial.eval_eq']
  refine continuous_finsetSum _ fun m _ => continuous_const.mul ?_
  exact continuous_finsetProd _ fun i _ => (continuous_apply i).pow _

/-- Every multivariate polynomial lies in `L^q` of the standard Gaussian product measure for every
finite exponent `q ≠ ∞`. -/
theorem memLp_eval_pi_gaussianReal_of_ne_top (p : MvPolynomial ι ℝ) {q : ℝ≥0∞} (hq : q ≠ ∞) :
    MemLp (fun z : ι → ℝ => MvPolynomial.eval z p) q
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  set k : ℕ := Nat.ceil q.toReal + 1
  have h2k_ge : q ≤ ((2 * k : ℕ) : ℝ≥0∞) := by
    have hq_eq : q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hq).symm
    rw [hq_eq]
    have hk : q.toReal ≤ (2 * k : ℕ) := by
      have h1 : q.toReal ≤ (Nat.ceil q.toReal : ℝ) := Nat.le_ceil _
      push_cast [k]
      linarith
    exact (ENNReal.ofReal_le_ofReal hk).trans_eq (by simp)
  have hmem2k : MemLp (fun z : ι → ℝ => MvPolynomial.eval z p) ((2 * k : ℕ) : ℝ≥0∞) γ := by
    have hpow2 : MemLp (fun z : ι → ℝ => MvPolynomial.eval z (p ^ k)) 2 γ :=
      memLp_eval_pi_gaussianReal (p ^ k)
    have hint : Integrable (fun z : ι → ℝ => ‖MvPolynomial.eval z p‖ ^ (2 * k)) γ := by
      have hsq : Integrable (fun z : ι → ℝ => MvPolynomial.eval z (p ^ k) ^ 2) γ :=
        hpow2.integrable_sq
      refine hsq.congr (ae_of_all _ fun z => ?_)
      dsimp only
      rw [map_pow, Real.norm_eq_abs, ← pow_mul, mul_comm k 2]
      exact (Even.pow_abs (even_two_mul k) (MvPolynomial.eval z p)).symm
    have hmeas : AEStronglyMeasurable (fun z : ι → ℝ => MvPolynomial.eval z p) γ :=
      (memLp_eval_pi_gaussianReal p).aestronglyMeasurable
    have h2k_ne0 : ((2 * k : ℕ) : ℝ≥0∞) ≠ 0 := by
      have : 0 < 2 * k := by omega
      exact_mod_cast this.ne'
    have h2k_top : ((2 * k : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    rw [memLp_iff, eLpNorm_eq_eLpNorm' h2k_ne0 h2k_top hmeas, eLpNorm']
    have htoReal : (((2 * k : ℕ) : ℝ≥0∞)).toReal = ((2 * k : ℕ) : ℝ) := by simp
    rw [htoReal]
    have hlint : ∫⁻ z, ‖MvPolynomial.eval z p‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂γ < ∞ := by
      have hfin := hint.hasFiniteIntegral
      rw [HasFiniteIntegral] at hfin
      refine lt_of_eq_of_lt ?_ hfin
      refine lintegral_congr fun z => ?_
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal (pow_nonneg (norm_nonneg _) _),
        Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (Nat.cast_nonneg _),
        Real.rpow_natCast]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlint.ne
  exact hmem2k.mono_exponent h2k_ge

/-- For every multivariate polynomial `p` and real `q ≥ 0`, `z ↦ |p(z)| ^ q` is integrable under
the standard Gaussian product measure. -/
theorem integrable_abs_eval_rpow_pi_gaussianReal (p : MvPolynomial ι ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun z : ι → ℝ => |MvPolynomial.eval z p| ^ q)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  set k : ℕ := Nat.ceil (q / 2) + 1
  have h2k : q ≤ (2 * k : ℝ) := by
    have h1 : q / 2 ≤ (Nat.ceil (q / 2) : ℝ) := Nat.le_ceil _
    push_cast [k]
    linarith
  have hpow : Integrable (fun z : ι → ℝ => MvPolynomial.eval z p ^ (2 * k)) γ := by
    have hsq := (memLp_eval_pi_gaussianReal (p ^ k)).integrable_sq
    refine hsq.congr (ae_of_all _ fun z => ?_)
    dsimp only
    rw [map_pow, ← pow_mul, mul_comm k 2]
  have hdom : Integrable (fun z : ι → ℝ => 1 + MvPolynomial.eval z p ^ (2 * k)) γ :=
    (integrable_const (1 : ℝ)).add hpow
  have hmeas : AEStronglyMeasurable (fun z : ι → ℝ => |MvPolynomial.eval z p| ^ q) γ :=
    ((continuous_eval_mvPolynomial p).abs.rpow_const fun _ => Or.inr hq).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  by_cases h1 : |MvPolynomial.eval z p| ≤ 1
  · have hle : |MvPolynomial.eval z p| ^ q ≤ 1 := Real.rpow_le_one (abs_nonneg _) h1 hq
    have hnn : 0 ≤ MvPolynomial.eval z p ^ (2 * k) := Even.pow_nonneg (even_two_mul k) _
    linarith
  · push Not at h1
    have hle : |MvPolynomial.eval z p| ^ q ≤ |MvPolynomial.eval z p| ^ ((2 * k : ℕ) : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le h1.le ?_
      simpa using h2k
    rw [Real.rpow_natCast, Even.pow_abs (even_two_mul k)] at hle
    linarith

/-- For every multivariate polynomial `p`, `z ↦ p(z) ^ 2` is integrable under the standard Gaussian
product measure. -/
theorem integrable_eval_sq_pi_gaussianReal (p : MvPolynomial ι ℝ) :
    Integrable (fun z : ι → ℝ => MvPolynomial.eval z p ^ 2)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
  (memLp_eval_pi_gaussianReal p).integrable_sq

/-- Every multivariate polynomial `p` is integrable under the standard Gaussian product measure. -/
theorem integrable_eval_pi_gaussianReal (p : MvPolynomial ι ℝ) :
    Integrable (fun z : ι → ℝ => MvPolynomial.eval z p)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
  (memLp_eval_pi_gaussianReal p).integrable one_le_two

end PolynomialMoments

/-! ### Rademacher approximation and Gaussian hypercontractivity (`q ≥ 2`) -/

section RademacherApproximation

/-- Normalized Rademacher average of `m` independent `±1` signs:
`(√m)⁻¹ * ∑ j : Fin m, signVal (x j)`. -/
private noncomputable def rademacherAvg (m : ℕ) (x : Fin m → Bool) : ℝ :=
  (√(m : ℝ))⁻¹ * ∑ j : Fin m, Cslib.BitString.signVal (x j)

/-- The law of `rademacherAvg m` under the uniform distribution on `Fin m → Bool`. -/
private noncomputable def rademacherLaw (m : ℕ) : Measure ℝ :=
  (uniformOn (Set.univ : Set (Fin m → Bool))).map (rademacherAvg m)

private lemma isProbabilityMeasure_uniformOn_univ (α : Type*) [Finite α] [Nonempty α]
    [MeasurableSpace α] :
    IsProbabilityMeasure (uniformOn (Set.univ : Set α)) := by
  have := Fintype.ofFinite α
  refine ⟨?_⟩
  rw [uniformOn_univ, Measure.count_univ, ENat.card_eq_coe_fintype_card]
  simp only [ENat.toENNReal_coe]
  exact ENNReal.div_self (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := α)))
    (ENNReal.natCast_ne_top _)

private lemma isProbabilityMeasure_map_of_aemeasurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma isProbabilityMeasure_rademacherLaw (m : ℕ) :
    IsProbabilityMeasure (rademacherLaw m) := by
  have := isProbabilityMeasure_uniformOn_univ (Fin m → Bool)
  exact isProbabilityMeasure_map_of_aemeasurable (measurable_of_finite _).aemeasurable

/-- Every bijection between finite discrete types pushes `uniformOn univ` to `uniformOn univ`. -/
private lemma map_uniformOn_univ_equiv {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] (e : α ≃ β) :
    (uniformOn (Set.univ : Set α)).map e = uniformOn (Set.univ : Set β) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  refine Measure.ext_of_singleton fun y => ?_
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton y)]
  have hpre : e ⁻¹' {y} = {e.symm y} := by
    ext x; simp [Equiv.eq_symm_apply]
  rw [hpre, uniformOn_univ, uniformOn_univ]
  simp [Fintype.card_congr e]

/-- A finite product of uniform distributions on finite discrete types is the uniform distribution
on the product type. -/
private lemma pi_uniformOn_univ {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, DiscreteMeasurableSpace (α i)] :
    Measure.pi (fun i => uniformOn (Set.univ : Set (α i))) =
      uniformOn (Set.univ : Set (∀ i, α i)) := by
  classical
  have : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  have : ∀ i, IsProbabilityMeasure (uniformOn (Set.univ : Set (α i))) := fun i =>
    isProbabilityMeasure_uniformOn_univ (α i)
  refine Measure.ext_of_singleton fun g => ?_
  have hsing : ({g} : Set (∀ i, α i)) = Set.univ.pi (fun i => {g i}) := by
    ext h; simp [funext_iff]
  rw [hsing, Measure.pi_pi]
  simp only [uniformOn_univ, Measure.count_singleton, ← hsing, one_div]
  rw [← ENNReal.prod_inv_distrib fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _)]
  congr 1
  rw [← Nat.cast_prod, Fintype.card_pi]

/-- Integral against a finite product of `rademacherLaw m` equals the uniform average over
`ι × Fin m → Bool`. -/
private lemma integral_pi_rademacherLaw {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ)
    {F : (ι → ℝ) → ℝ} (hF : Measurable F) :
    ∫ z, F z ∂Measure.pi (fun _ : ι => rademacherLaw m) =
      𝔼 (b : ι × Fin m → Bool), F (fun i => rademacherAvg m (fun j => b (i, j))) := by
  have : IsProbabilityMeasure (rademacherLaw m) := isProbabilityMeasure_rademacherLaw m
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin m → Bool))) :=
    isProbabilityMeasure_uniformOn_univ _
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (ι × Fin m → Bool))) :=
    isProbabilityMeasure_uniformOn_univ _
  have hmap : Measure.pi (fun _ : ι => rademacherLaw m) =
      (uniformOn (Set.univ : Set (ι × Fin m → Bool))).map
        (fun b i => rademacherAvg m (fun j => b (i, j))) := by
    have h1 : Measure.pi (fun _ : ι => rademacherLaw m) =
        (Measure.pi (fun _ : ι => uniformOn (Set.univ : Set (Fin m → Bool)))).map
          (fun g i => rademacherAvg m (g i)) := by
      simpa [rademacherLaw] using
        (Measure.pi_map_pi (μ := fun _ : ι => uniformOn (Set.univ : Set (Fin m → Bool)))
          (f := fun _ : ι => rademacherAvg m)
          (fun _ => (measurable_of_finite _).aemeasurable)).symm
    rw [h1, pi_uniformOn_univ]
    have hcurry := map_uniformOn_univ_equiv (Equiv.curry ι (Fin m) Bool)
    rw [← hcurry, Measure.map_map (by fun_prop) (measurable_of_finite _)]
    rfl
  rw [hmap, integral_map (measurable_of_finite _).aemeasurable hF.aestronglyMeasurable,
    integral_uniformOn_univ]

/-- The `rademacherLaw m` is the law of the sum of `m` i.i.d. scaled `±1` signs. -/
private lemma map_sum_pi_scaled_sign_eq_rademacherLaw (m : ℕ) :
    (Measure.pi fun _ : Fin m =>
      (uniformOn (Set.univ : Set Bool)).map
        (fun b => (√(m : ℝ))⁻¹ * Cslib.BitString.signVal b)).map (fun z : Fin m → ℝ => ∑ j, z j) =
      rademacherLaw m := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)) :=
    isProbabilityMeasure_uniformOn_univ Bool
  rw [← Measure.pi_map_pi fun _ => (measurable_of_finite _).aemeasurable,
    pi_uniformOn_univ, Measure.map_map (by fun_prop) (measurable_of_finite _)]
  congr 1
  funext x
  simp only [Function.comp_apply, rademacherAvg, Finset.mul_sum]

/-- The sum of `m` i.i.d. centered Gaussians scaled by `(√m)⁻¹` has standard Gaussian law for
`1 ≤ m`. -/
private lemma map_sum_pi_scaled_gaussian_eq_gaussianReal {m : ℕ} (hm : 1 ≤ m) :
    (Measure.pi fun _ : Fin m =>
      (gaussianReal 0 1).map (fun s => (√(m : ℝ))⁻¹ * s)).map (fun z : Fin m → ℝ => ∑ j, z j) =
      gaussianReal 0 1 := by
  rw [← Measure.pi_map_pi fun _ => (measurable_const_mul _).aemeasurable,
    Measure.map_map (by fun_prop) (by fun_prop)]
  set σ : Fin m → ℝ := fun _ => (√(m : ℝ))⁻¹
  have he : ((fun z : Fin m → ℝ => ∑ j, z j) ∘ fun z j => σ j * z j) = (σ ⬝ᵥ ·) :=
    funext fun _ => by simp [dotProduct]
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hσσ : σ ⬝ᵥ σ = 1 := by
    simp only [dotProduct, σ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← sq, inv_pow, Real.sq_sqrt hmpos.le, mul_inv_cancel₀ hmpos.ne']
  rw [he, pi_gaussianReal_map_dotProduct_eq_map_const_mul, hσσ, Real.sqrt_one]
  simp

/-- One-dimensional Lipschitz comparison between `rademacherLaw m` and `gaussianReal 0 1`,
via the invariance principle for sums of random variables. -/
private lemma abs_integral_rademacherLaw_sub_gaussianReal_le {m : ℕ} (hm : 1 ≤ m)
    {ψ : ℝ → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ) :
    |∫ s, ψ s ∂rademacherLaw m - ∫ s, ψ s ∂gaussianReal 0 1| ≤
      6 * K * (3 / √(m : ℝ)) ^ (1 / 3 : ℝ) := by
  set σ : ℝ := (√(m : ℝ))⁻¹
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hσpos : 0 < σ := inv_pos.2 (Real.sqrt_pos.2 hmpos)
  set μ : Fin m → Measure ℝ := fun _ =>
    (uniformOn (Set.univ : Set Bool)).map (fun b => σ * Cslib.BitString.signVal b)
  set ν : Fin m → Measure ℝ := fun _ => (gaussianReal 0 1).map (fun s => σ * s)
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)) :=
    isProbabilityMeasure_uniformOn_univ Bool
  have hμprob : ∀ j, IsProbabilityMeasure (μ j) := fun _ =>
    isProbabilityMeasure_map_of_aemeasurable (measurable_of_finite _).aemeasurable
  have hνprob : ∀ j, IsProbabilityMeasure (ν j) := fun _ =>
    isProbabilityMeasure_map_of_aemeasurable (measurable_const_mul σ).aemeasurable
  have hμ3 : ∀ j, MemLp id 3 (μ j) := fun _ =>
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_of_finite _).aemeasurable).2
      (.of_discrete)
  have hν3 : ∀ j, MemLp id 3 (ν j) := fun _ =>
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_const_mul σ).aemeasurable).2
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 3).const_mul σ)
  have hμ_int : ∀ (j : Fin m) {g : ℝ → ℝ}, Continuous g →
      ∫ s, g s ∂μ j = (g σ + g (-σ)) / 2 := fun _ g hg => by
    rw [integral_map (measurable_of_finite _).aemeasurable hg.aestronglyMeasurable,
      integral_uniformOn_univ, Finset.expect_eq_sum_div_card]
    simp [Fintype.univ_bool, add_comm]
  have hν_int : ∀ (j : Fin m) {g : ℝ → ℝ}, Continuous g →
      ∫ s, g s ∂ν j = ∫ s, g (σ * s) ∂gaussianReal 0 1 := fun _ g hg =>
    integral_map (measurable_const_mul σ).aemeasurable hg.aestronglyMeasurable
  have h₁ : ∀ j, ∫ s, s ∂μ j = ∫ s, s ∂ν j := fun j => by
    rw [hμ_int j (g := fun s => s) continuous_id, hν_int j (g := fun s => s) continuous_id,
      integral_const_mul, integral_id_gaussianReal, mul_zero]
    ring
  have h₂ : ∀ j, ∫ s, s ^ 2 ∂μ j = ∫ s, s ^ 2 ∂ν j := fun j => by
    rw [hμ_int j (g := fun s => s ^ 2) (continuous_pow 2),
      hν_int j (g := fun s => s ^ 2) (continuous_pow 2)]
    simp only [mul_pow, integral_const_mul, integral_sq_gaussianReal, mul_one]
    ring
  have hinv := abs_integral_comp_sum_sub_le_of_lipschitzWith μ ν hμ3 hν3 h₁ h₂ hψ
  have hLHS : ∫ z, ψ (∑ j, z j) ∂Measure.pi μ = ∫ s, ψ s ∂rademacherLaw m := by
    rw [← map_sum_pi_scaled_sign_eq_rademacherLaw m,
      integral_map (by fun_prop) hψ.continuous.aestronglyMeasurable]
  have hRHS : ∫ z, ψ (∑ j, z j) ∂Measure.pi ν = ∫ s, ψ s ∂gaussianReal 0 1 := by
    rw [← map_sum_pi_scaled_gaussian_eq_gaussianReal hm,
      integral_map (by fun_prop) hψ.continuous.aestronglyMeasurable]
  rw [hLHS, hRHS] at hinv
  have hγ_le : ∑ j : Fin m, (∫ s, |s| ^ 3 ∂μ j + ∫ s, |s| ^ 3 ∂ν j) ≤ 3 / √(m : ℝ) := by
    have hterm : ∀ j : Fin m, ∫ s, |s| ^ 3 ∂μ j + ∫ s, |s| ^ 3 ∂ν j ≤ 3 * σ ^ 3 := fun j => by
      have hm3 : ∫ s, |s| ^ 3 ∂μ j = σ ^ 3 := by
        rw [hμ_int j (g := fun s => |s| ^ 3) (continuous_abs.pow 3)]
        simp only [abs_neg, abs_of_pos hσpos]
        ring
      have hn3 : ∫ s, |s| ^ 3 ∂ν j ≤ 2 * σ ^ 3 := by
        rw [hν_int j (g := fun s => |s| ^ 3) (continuous_abs.pow 3)]
        simp only [abs_mul, abs_of_pos hσpos, mul_pow, integral_const_mul]
        nlinarith [integral_abs_pow_three_gaussianReal_le, pow_nonneg hσpos.le 3]
      linarith
    calc ∑ j : Fin m, (∫ s, |s| ^ 3 ∂μ j + ∫ s, |s| ^ 3 ∂ν j)
        ≤ ∑ _j : Fin m, 3 * σ ^ 3 := Finset.sum_le_sum fun j _ => hterm j
      _ = (m : ℝ) * (3 * σ ^ 3) := by simp
      _ = 3 / √(m : ℝ) := by
          dsimp only [σ]
          have hsq : √(m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hmpos.le
          have hsqrt_ne : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.2 hmpos).ne'
          field_simp [hsqrt_ne]
          nlinarith [hsq]
  have hγ0 : 0 ≤ ∑ j : Fin m, (∫ s, |s| ^ 3 ∂μ j + ∫ s, |s| ^ 3 ∂ν j) :=
    Finset.sum_nonneg fun _ _ => add_nonneg
      (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)
  exact hinv.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hγ0 hγ_le (by norm_num)) (by positivity))

/-- Uniform-in-`m` bound on even moments of `rademacherLaw m`, via Khintchine's inequality. -/
private lemma integral_pow_two_mul_rademacherLaw_le {m : ℕ} (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    ∫ s, s ^ (2 * N) ∂rademacherLaw m ≤ ((2 * N - 1 : ℝ)) ^ N := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hkh := Cslib.BitString.lpNorm_sum_mul_signVal_le
    (q := ((2 * N : ℕ) : ℝ)) (by exact_mod_cast (show 2 ≤ 2 * N by omega))
    (fun _ : Fin m => (√(m : ℝ))⁻¹)
  have hsum_sq : ∑ _j : Fin m, ((√(m : ℝ))⁻¹) ^ 2 = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hmpos.le]
    exact mul_inv_cancel₀ hmpos.ne'
  rw [hsum_sq, Real.sqrt_one, mul_one] at hkh
  have hfun : (fun x : Fin m → Bool => ∑ j : Fin m, (√(m : ℝ))⁻¹ * Cslib.BitString.signVal (x j)) =
      rademacherAvg m := funext fun x => by simp [rademacherAvg, Finset.mul_sum]
  rw [hfun] at hkh
  have hpow := pow_le_pow_left₀ (Cslib.lpNorm_nonneg _ _) hkh (2 * N)
  have h2N_ne : ((2 * N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 2 * N ≠ 0 by omega)
  have hlp_pow : Cslib.lpNorm ((2 * N : ℕ) : ℝ) (rademacherAvg m) ^ (2 * N) =
      𝔼 x : Fin m → Bool, (rademacherAvg m x) ^ (2 * N) := by
    rw [← Real.rpow_natCast, Cslib.lpNorm_rpow h2N_ne]
    exact Finset.expect_congr rfl fun x _ => by
      rw [Real.rpow_natCast, Even.pow_abs (even_two_mul N)]
  have hrhs : (√(((2 * N : ℕ) : ℝ) - 1)) ^ (2 * N) = ((2 * N - 1 : ℝ)) ^ N := by
    have hnn : (0 : ℝ) ≤ (2 * N : ℝ) - 1 := by
      have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
      linarith
    rw [pow_mul, Real.sq_sqrt (by simpa using hnn)]
    push_cast
    rfl
  rw [hlp_pow, hrhs] at hpow
  have hint_eq : ∫ s, s ^ (2 * N) ∂rademacherLaw m =
      𝔼 x : Fin m → Bool, (rademacherAvg m x) ^ (2 * N) := by
    rw [rademacherLaw,
      integral_map (measurable_of_finite _).aemeasurable (continuous_pow _).aestronglyMeasurable,
      integral_uniformOn_univ]
  rwa [hint_eq]

/-- Clamping a real number to `[-R, R]`. -/
private def clamp (R t : ℝ) : ℝ := max (-R) (min R t)

private lemma continuous_clamp (R : ℝ) : Continuous (clamp R) := by
  unfold clamp; fun_prop

private lemma abs_clamp_le {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : |clamp R t| ≤ R := by
  rw [clamp, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_clamp_le_abs {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : |clamp R t| ≤ |t| := by
  rw [clamp, abs_le]
  constructor
  · rcases le_total (-R) t with h1 | h1
    · rcases le_total t R with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1]; exact neg_abs_le t
      · rw [min_eq_left h2, max_eq_right (by linarith)]; linarith [abs_nonneg t]
    · rw [min_eq_right (by linarith), max_eq_left h1]
      linarith [neg_abs_le t]
  · exact max_le (by linarith [abs_nonneg t]) (le_trans (min_le_right _ _) (le_abs_self t))

private lemma clamp_eq_self {R t : ℝ} (ht : |t| ≤ R) : clamp R t = t := by
  rw [abs_le] at ht
  rw [clamp, min_eq_right ht.2, max_eq_right ht.1]

private lemma abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · rw [min_eq_left ha, min_eq_left hb, sub_self]
    exact ⟨by linarith [abs_nonneg (a - b)], abs_nonneg _⟩
  · rw [min_eq_left ha, min_eq_right hb]
    exact ⟨by linarith [abs_nonneg (a - b)], le_trans (by linarith) (le_abs_self (a - b))⟩
  · rw [min_eq_right ha, min_eq_left hb]
    exact ⟨le_trans (neg_abs_le (a - b)) (by linarith), by linarith [abs_nonneg (a - b)]⟩
  · rw [min_eq_right ha, min_eq_right hb]
    exact ⟨neg_abs_le _, le_abs_self _⟩

private lemma abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
    exact ⟨neg_abs_le _, le_abs_self _⟩
  · rw [max_eq_right ha, max_eq_left hb]
    exact ⟨by linarith [abs_nonneg (a - b)], le_trans (by linarith) (le_abs_self (a - b))⟩
  · rw [max_eq_left ha, max_eq_right hb]
    exact ⟨le_trans (neg_abs_le (a - b)) (by linarith), by linarith [abs_nonneg (a - b)]⟩
  · rw [max_eq_left ha, max_eq_left hb, sub_self]
    exact ⟨by linarith [abs_nonneg (a - b)], abs_nonneg _⟩

private lemma abs_clamp_sub_le (R a b : ℝ) : |clamp R a - clamp R b| ≤ |a - b| :=
  (abs_max_sub_max_le (-R) (min R a) (min R b)).trans (abs_min_sub_min_le R a b)

/-- Elementary difference-of-powers Lipschitz bound on `[-R, R]` for `R ≥ 1`. -/
private lemma abs_pow_sub_pow_le {R a b : ℝ} (hR : 1 ≤ R) (ha : |a| ≤ R) (hb : |b| ≤ R) (k : ℕ) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * R ^ k * |a - b| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by ring
    rw [hsplit]
    have h1 : |(a - b) * a ^ k| ≤ R ^ k * |a - b| := by
      rw [abs_mul, abs_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg a) ha k) (abs_nonneg _)
    have h2 : |b * (a ^ k - b ^ k)| ≤ (k : ℝ) * R ^ (k + 1) * |a - b| := by
      rw [abs_mul]
      calc |b| * |a ^ k - b ^ k|
          ≤ R * ((k : ℝ) * R ^ k * |a - b|) :=
            mul_le_mul hb ih (abs_nonneg _) (by positivity)
        _ = (k : ℝ) * R ^ (k + 1) * |a - b| := by rw [pow_succ]; ring
    have hRk : R ^ k ≤ R ^ (k + 1) := by
      rw [pow_succ]
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ R) k]
    calc |(a - b) * a ^ k + b * (a ^ k - b ^ k)|
        ≤ |(a - b) * a ^ k| + |b * (a ^ k - b ^ k)| := abs_add_le _ _
      _ ≤ R ^ k * |a - b| + (k : ℝ) * R ^ (k + 1) * |a - b| := add_le_add h1 h2
      _ ≤ R ^ (k + 1) * |a - b| + (k : ℝ) * R ^ (k + 1) * |a - b| := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) * |a - b| := by push_cast; ring

/-- Lipschitz bound for `x ↦ x ^ q` on `[0, M]` when `1 ≤ q`. -/
private lemma abs_rpow_sub_rpow_le {q M x y : ℝ} (hq : 1 ≤ q)
    (hx0 : 0 ≤ x) (hxM : x ≤ M) (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    |x ^ q - y ^ q| ≤ q * M ^ (q - 1) * |x - y| := by
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) M,
      HasDerivWithinAt (fun u : ℝ => u ^ q) (q * t ^ (q - 1)) (Set.Icc 0 M) t := fun t _ =>
    (Real.hasDerivAt_rpow_const (p := q) (x := t) (Or.inr hq)).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) M, ‖q * t ^ (q - 1)‖ ≤ q * M ^ (q - 1) := fun t ht => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht.1 _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.1 ht.2 (by linarith)) (by linarith)
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => u ^ q) (f' := fun u : ℝ => q * u ^ (q - 1))
    hderiv hbound (convex_Icc 0 M) ⟨hy0, hyM⟩ ⟨hx0, hxM⟩
  simpa [Real.norm_eq_abs] using hlip

/-- Uniform boundedness and one-coordinate Lipschitz constant for
`z ↦ |p.eval (clamp R ∘ z)| ^ q`. -/
private lemma clamped_abs_eval_rpow_bound_and_lipschitz {ι : Type*} [Finite ι] [DecidableEq ι]
    (p : MvPolynomial ι ℝ) {q R : ℝ} (hq : 1 ≤ q) (hR : 1 ≤ R) :
    ∃ (B : ℝ) (K : ℝ≥0), (∀ z : ι → ℝ,
        |MvPolynomial.eval (fun i => clamp R (z i)) p| ^ q ≤ B) ∧
      ∀ (v : ι → ℝ) (t : ι), LipschitzWith K
        (fun s => |MvPolynomial.eval (fun i => clamp R (Function.update v t s i)) p| ^ q) := by
  have := Fintype.ofFinite ι
  set d := p.totalDegree
  set C_p : ℝ := ∑ m ∈ p.support, |p.coeff m|
  set M_p : ℝ := C_p * R ^ d
  set L_p : ℝ := C_p * (d : ℝ) * R ^ d
  have hC0 : 0 ≤ C_p := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM0 : 0 ≤ M_p := mul_nonneg hC0 (pow_nonneg (by positivity) d)
  have hL0 : 0 ≤ L_p :=
    mul_nonneg (mul_nonneg hC0 (Nat.cast_nonneg d)) (pow_nonneg (by positivity) d)
  have hval_le : ∀ z : ι → ℝ, (∀ i, |z i| ≤ R) → |MvPolynomial.eval z p| ≤ M_p := fun z hz => by
    rw [MvPolynomial.eval_eq']
    calc |∑ m ∈ p.support, p.coeff m * ∏ i, z i ^ m i|
        ≤ ∑ m ∈ p.support, |p.coeff m * ∏ i, z i ^ m i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ p.support, |p.coeff m| * R ^ d := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [abs_mul, Finset.abs_prod]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ∏ i, |z i ^ m i|
              ≤ ∏ i, R ^ m i := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
                rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _
            _ = R ^ (∑ i, m i) := by rw [Finset.prod_pow_eq_pow_sum]
            _ ≤ R ^ d := by
                refine pow_le_pow_right₀ hR ?_
                have hdeg : m.sum (fun _ k => k) ≤ d := MvPolynomial.le_totalDegree hm
                rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
      _ = M_p := by rw [← Finset.sum_mul]
  refine ⟨M_p ^ q, ⟨q * M_p ^ (q - 1) * L_p, by positivity⟩, fun z =>
      Real.rpow_le_rpow (abs_nonneg _)
        (hval_le _ fun i => abs_clamp_le (by positivity) (z i)) (by linarith),
    fun v t => ?_⟩
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ => ?_
  simp only [Real.dist_eq]
  set z₁ : ι → ℝ := fun i => clamp R (Function.update v t s₁ i)
  set z₂ : ι → ℝ := fun i => clamp R (Function.update v t s₂ i)
  have hz₁ : ∀ i, |z₁ i| ≤ R := fun i => abs_clamp_le (by positivity) _
  have hz₂ : ∀ i, |z₂ i| ≤ R := fun i => abs_clamp_le (by positivity) _
  have hdiff : |MvPolynomial.eval z₁ p - MvPolynomial.eval z₂ p| ≤ L_p * |s₁ - s₂| := by
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_sub_distrib]
    calc |∑ m ∈ p.support, (p.coeff m * ∏ i, z₁ i ^ m i - p.coeff m * ∏ i, z₂ i ^ m i)|
        ≤ ∑ m ∈ p.support, |p.coeff m * (∏ i, z₁ i ^ m i - ∏ i, z₂ i ^ m i)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun m _ => by rw [mul_sub]
      _ ≤ ∑ m ∈ p.support, |p.coeff m| * ((d : ℝ) * R ^ d * |s₁ - s₂|) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [← Finset.mul_prod_erase Finset.univ (fun i => z₁ i ^ m i) (Finset.mem_univ t),
            ← Finset.mul_prod_erase Finset.univ (fun i => z₂ i ^ m i) (Finset.mem_univ t)]
          have hprod_eq : ∏ i ∈ Finset.univ.erase t, z₁ i ^ m i =
              ∏ i ∈ Finset.univ.erase t, z₂ i ^ m i :=
            Finset.prod_congr rfl fun i hi => by
              have hne : i ≠ t := Finset.ne_of_mem_erase hi
              simp only [z₁, z₂, Function.update_of_ne hne]
          rw [hprod_eq, ← sub_mul, abs_mul, Finset.abs_prod]
          have hrest : ∏ i ∈ Finset.univ.erase t, |z₂ i ^ m i| ≤
              R ^ (∑ i ∈ Finset.univ.erase t, m i) := by
            calc ∏ i ∈ Finset.univ.erase t, |z₂ i ^ m i|
                ≤ ∏ i ∈ Finset.univ.erase t, R ^ m i :=
                  Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
                    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz₂ i) _
              _ = R ^ (∑ i ∈ Finset.univ.erase t, m i) := by rw [Finset.prod_pow_eq_pow_sum]
          have hpowt : |z₁ t ^ m t - z₂ t ^ m t| ≤ (m t : ℝ) * R ^ m t * |s₁ - s₂| := by
            have h1 := abs_pow_sub_pow_le hR (hz₁ t) (hz₂ t) (m t)
            have h2 : |z₁ t - z₂ t| ≤ |s₁ - s₂| := by
              simpa only [z₁, z₂, Function.update_self] using abs_clamp_sub_le R s₁ s₂
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          have hsum_le : m t + ∑ i ∈ Finset.univ.erase t, m i ≤ d := by
            rw [Finset.add_sum_erase Finset.univ (fun i => m i) (Finset.mem_univ t)]
            have hdeg : m.sum (fun _ k => k) ≤ d := MvPolynomial.le_totalDegree hm
            rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
          have hmt_le : (m t : ℝ) ≤ d := Nat.cast_le.2 (by omega)
          calc |z₁ t ^ m t - z₂ t ^ m t| * ∏ i ∈ Finset.univ.erase t, |z₂ i ^ m i|
              ≤ ((m t : ℝ) * R ^ m t * |s₁ - s₂|) * R ^ (∑ i ∈ Finset.univ.erase t, m i) :=
                mul_le_mul hpowt hrest (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
            _ = (m t : ℝ) * R ^ (m t + ∑ i ∈ Finset.univ.erase t, m i) * |s₁ - s₂| := by
                rw [pow_add]; ring
            _ ≤ (d : ℝ) * R ^ d * |s₁ - s₂| := by
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                exact mul_le_mul hmt_le (pow_le_pow_right₀ hR hsum_le) (by positivity)
                  (Nat.cast_nonneg d)
      _ = L_p * |s₁ - s₂| := by
          rw [← Finset.sum_mul]; dsimp only [L_p]; ring
  calc |(|MvPolynomial.eval z₁ p| ^ q - |MvPolynomial.eval z₂ p| ^ q)|
      ≤ q * M_p ^ (q - 1) * |(|MvPolynomial.eval z₁ p| - |MvPolynomial.eval z₂ p|)| :=
        abs_rpow_sub_rpow_le hq (abs_nonneg _) (hval_le z₁ hz₁) (abs_nonneg _) (hval_le z₂ hz₂)
    _ ≤ q * M_p ^ (q - 1) * |MvPolynomial.eval z₁ p - MvPolynomial.eval z₂ p| :=
        mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (by positivity)
    _ ≤ q * M_p ^ (q - 1) * (L_p * |s₁ - s₂|) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = q * M_p ^ (q - 1) * L_p * |s₁ - s₂| := by ring

/-- Elementary sum-of-powers inequality:
`(1 + ∑ i, a i) ^ N ≤ (card ι + 1) ^ N * (1 + ∑ i, a i ^ N)` for nonnegative `a`. -/
private lemma one_add_sum_pow_le {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (N : ℕ) :
    (1 + ∑ i, a i) ^ N ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ N * (1 + ∑ i, a i ^ N) := by
  classical
  set S : Finset (Option ι) := Finset.univ
  let b : Option ι → ℝ := fun o => Option.elim o 1 a
  have hb : ∀ o, 0 ≤ b o := fun o => by cases o <;> simp [b, ha]
  have hsum : 1 + ∑ i, a i = ∑ o ∈ S, b o := by
    simp [S, b, Fintype.sum_option]
  have hsumN : 1 + ∑ i, a i ^ N = ∑ o ∈ S, b o ^ N := by
    simp [S, b, Fintype.sum_option]
  have hcard : S.card = Fintype.card ι + 1 := by
    simp [S, Fintype.card_option]
  rw [hsum, hsumN, ← hcard]
  obtain ⟨o₀, -, ho₀⟩ := Finset.exists_max_image S b ⟨none, Finset.mem_univ _⟩
  have hle : ∑ o ∈ S, b o ≤ (S.card : ℝ) * b o₀ := by
    calc ∑ o ∈ S, b o ≤ ∑ _o ∈ S, b o₀ := Finset.sum_le_sum fun o ho => ho₀ o ho
      _ = (S.card : ℝ) * b o₀ := by simp
  calc (∑ o ∈ S, b o) ^ N
      ≤ ((S.card : ℝ) * b o₀) ^ N :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun o _ => hb o) hle N
    _ = (S.card : ℝ) ^ N * b o₀ ^ N := mul_pow _ _ _
    _ ≤ (S.card : ℝ) ^ N * ∑ o ∈ S, b o ^ N := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.single_le_sum (fun o _ => pow_nonneg (hb o) N) (Finset.mem_univ o₀)

/-- Pointwise truncation error bound between `|p(z)| ^ q` and `|p(clamp R ∘ z)| ^ q`, with
exponent `N` and constant `C` independent of `R ≥ 1`. -/
private lemma abs_eval_rpow_sub_clamped_le {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ)
    {q : ℝ} (hq : 2 ≤ q) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ N ∧ 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : ι → ℝ,
      |(|MvPolynomial.eval z p| ^ q -
          |MvPolynomial.eval (fun i => clamp R (z i)) p| ^ q)| ≤
        (C / R ^ 2) * (1 + ∑ i, z i ^ (2 * N)) := by
  set d := p.totalDegree
  set C_p : ℝ := ∑ m ∈ p.support, |p.coeff m|
  set k : ℕ := Nat.ceil (q / 2) + 1
  set N : ℕ := 2 * k * d + 1
  have hN : 1 ≤ N := by omega
  have hC_p0 : 0 ≤ C_p := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hq_le_2k : q ≤ (2 * k : ℝ) := by
    have h1 : q / 2 ≤ (Nat.ceil (q / 2) : ℝ) := Nat.le_ceil _
    push_cast [k]
    linarith
  set A : ℝ := (C_p + 1) ^ (2 * k)
  set C : ℝ := A * ((Fintype.card ι + 1 : ℕ) : ℝ) ^ N
  refine ⟨N, C, hN, by positivity, fun R hR z => ?_⟩
  by_cases hall : ∀ i, |z i| ≤ R
  · have hcz : (fun i => clamp R (z i)) = z := funext fun i => clamp_eq_self (hall i)
    rw [hcz, sub_self, abs_zero]
    have hsum_nn : 0 ≤ 1 + ∑ i, z i ^ (2 * N) := by
      have hterm_nn : ∀ i : ι, 0 ≤ z i ^ (2 * N) := fun i => Even.pow_nonneg (even_two_mul N) (z i)
      linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => hterm_nn i]
    exact mul_nonneg (by positivity) hsum_nn
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    set S : ℝ := 1 + ∑ i, z i ^ 2
    have hS1 : 1 ≤ S := by
      have : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (z i)
      linarith
    have hR2_le_S : R ^ 2 ≤ S := by
      have h1 : R ^ 2 ≤ z i₀ ^ 2 := by
        rw [← sq_abs (z i₀)]
        exact pow_le_pow_left₀ (by positivity) hi₀.le 2
      have h2 : z i₀ ^ 2 ≤ ∑ i, z i ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ i₀)
      linarith
    have hbound : ∀ w : ι → ℝ, (∀ i, |w i| ≤ |z i|) →
        |MvPolynomial.eval w p| ^ q ≤ A * S ^ (2 * k * d) := fun w hw => by
      have hwi : ∀ i, |w i| ≤ S := fun i => by
        have hsq : z i ^ 2 ≤ ∑ j, z j ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
        have h1 : |z i| ≤ 1 + z i ^ 2 := by
          have : 0 ≤ (|z i| - 1) ^ 2 := sq_nonneg _
          rw [sub_sq, sq_abs] at this
          linarith [abs_nonneg (z i)]
        exact (hw i).trans (by linarith)
      have heval : |MvPolynomial.eval w p| ≤ (C_p + 1) * S ^ d := by
        rw [MvPolynomial.eval_eq']
        calc |∑ m ∈ p.support, p.coeff m * ∏ i, w i ^ m i|
            ≤ ∑ m ∈ p.support, |p.coeff m * ∏ i, w i ^ m i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ p.support, |p.coeff m| * S ^ d := by
              refine Finset.sum_le_sum fun m hm => ?_
              rw [abs_mul, Finset.abs_prod]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              calc ∏ i, |w i ^ m i|
                  ≤ ∏ i, S ^ m i := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
                    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hwi i) _
                _ = S ^ (∑ i, m i) := by rw [Finset.prod_pow_eq_pow_sum]
                _ ≤ S ^ d := by
                    refine pow_le_pow_right₀ hS1 ?_
                    have hdeg : m.sum (fun _ r => r) ≤ d := MvPolynomial.le_totalDegree hm
                    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
          _ = C_p * S ^ d := by rw [← Finset.sum_mul]
          _ ≤ (C_p + 1) * S ^ d := by nlinarith [pow_nonneg (by linarith : 0 ≤ S) d]
      have hbase1 : 1 ≤ (C_p + 1) * S ^ d := by
        nlinarith [one_le_pow₀ hS1 (n := d)]
      calc |MvPolynomial.eval w p| ^ q
          ≤ ((C_p + 1) * S ^ d) ^ q := Real.rpow_le_rpow (abs_nonneg _) heval (by linarith)
        _ ≤ ((C_p + 1) * S ^ d) ^ ((2 * k : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase1 (by simpa using hq_le_2k)
        _ = A * S ^ (2 * k * d) := by
            rw [Real.rpow_natCast, mul_pow, ← pow_mul, mul_comm d (2 * k)]
    have h1 := hbound z (fun _ => le_rfl)
    have h2 := hbound (fun i => clamp R (z i)) (fun i => abs_clamp_le_abs (by positivity) (z i))
    have hdiff_le : |(|MvPolynomial.eval z p| ^ q -
        |MvPolynomial.eval (fun i => clamp R (z i)) p| ^ q)| ≤ A * S ^ (2 * k * d) := by
      rw [abs_le]
      constructor <;> linarith [Real.rpow_nonneg (abs_nonneg (MvPolynomial.eval z p)) q,
        Real.rpow_nonneg (abs_nonneg (MvPolynomial.eval (fun i => clamp R (z i)) p)) q]
    have hS_pow : S ^ N ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ N * (1 + ∑ i, z i ^ (2 * N)) := by
      have h := one_add_sum_pow_le (a := fun i => z i ^ 2) (fun i => sq_nonneg _) N
      simpa only [← pow_mul] using h
    calc |(|MvPolynomial.eval z p| ^ q -
          |MvPolynomial.eval (fun i => clamp R (z i)) p| ^ q)|
        ≤ A * S ^ (2 * k * d) := hdiff_le
      _ ≤ (A / R ^ 2) * S ^ N := by
          have hdiv : 1 ≤ S / R ^ 2 := (one_le_div (by positivity)).2 hR2_le_S
          calc A * S ^ (2 * k * d)
              ≤ (A * S ^ (2 * k * d)) * (S / R ^ 2) :=
                le_mul_of_one_le_right (by positivity) hdiv
            _ = (A / R ^ 2) * S ^ N := by dsimp only [N]; rw [pow_succ]; ring
      _ ≤ (A / R ^ 2) * (((Fintype.card ι + 1 : ℕ) : ℝ) ^ N * (1 + ∑ i, z i ^ (2 * N))) :=
          mul_le_mul_of_nonneg_left hS_pow (by positivity)
      _ = (C / R ^ 2) * (1 + ∑ i, z i ^ (2 * N)) := by dsimp only [C]; ring

/-- Convergence of `q`-th absolute moments of any multivariate polynomial under the Rademacher
product approximation to its Gaussian `q`-th absolute moment (`q ≥ 2`). -/
private lemma tendsto_integral_abs_eval_rpow_rademacherLaw {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) {q : ℝ} (hq : 2 ≤ q) :
    Tendsto
      (fun m : ℕ => ∫ z, |MvPolynomial.eval z p| ^ q ∂Measure.pi fun _ : ι => rademacherLaw m)
      atTop
      (nhds (∫ z, |MvPolynomial.eval z p| ^ q ∂Measure.pi fun _ : ι => gaussianReal 0 1)) := by
  classical
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  have hcont_eval : Continuous fun z : ι → ℝ => MvPolynomial.eval z p :=
    continuous_eval_mvPolynomial p
  have hcont_p : Continuous fun z : ι → ℝ => |MvPolynomial.eval z p| ^ q :=
    (hcont_eval.abs).rpow_const fun _ => Or.inr (by linarith)
  have hgauss_int : Integrable (fun z => |MvPolynomial.eval z p| ^ q) γ :=
    integrable_abs_eval_rpow_pi_gaussianReal p (by linarith)
  obtain ⟨N, C, hN, hC0, htrunc_pt⟩ := abs_eval_rpow_sub_clamped_le p hq
  have hgauss_2N_int : Integrable (fun s : ℝ => s ^ (2 * N)) (gaussianReal 0 1) :=
    integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x)
      (μ := gaussianReal 0 1) (by simp) (2 * N)
  set B_N : ℝ := max (((2 * N - 1 : ℝ)) ^ N) (∫ s : ℝ, s ^ (2 * N) ∂gaussianReal 0 1)
  have hBN0 : 0 ≤ B_N := le_trans (integral_nonneg fun s => Even.pow_nonneg (even_two_mul N) s)
    (le_max_right _ _)
  set M_mom : ℝ := 1 + (Fintype.card ι : ℝ) * B_N
  have hM_mom0 : 0 ≤ M_mom := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := max 1 (√(6 * (C * M_mom + 1) / ε))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_err : (C / R ^ 2) * M_mom ≤ ε / 6 := by
    have hR2 : 6 * (C * M_mom + 1) / ε ≤ R ^ 2 := by
      have h1 : √(6 * (C * M_mom + 1) / ε) ≤ R := le_max_right _ _
      calc 6 * (C * M_mom + 1) / ε
          = √(6 * (C * M_mom + 1) / ε) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have hR2_pos : 0 < R ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hR2_pos (by norm_num : (0 : ℝ) < 6)]
    have h6 : 6 * (C * M_mom + 1) ≤ R ^ 2 * ε := (div_le_iff₀ hε).1 hR2
    linarith
  set F_R : (ι → ℝ) → ℝ := fun z => |MvPolynomial.eval (fun i => clamp R (z i)) p| ^ q
  have hcont_FR : Continuous F_R := by
    have hclamp_cont : Continuous fun z : ι → ℝ => fun i => clamp R (z i) :=
      continuous_pi fun i => (continuous_clamp R).comp (continuous_apply i)
    exact ((hcont_eval.comp hclamp_cont).abs).rpow_const fun _ => Or.inr (by linarith)
  obtain ⟨B_FR, K, hFR_le, hFR_lip⟩ :=
    clamped_abs_eval_rpow_bound_and_lipschitz p (by linarith : 1 ≤ q) hR1
  have hFR_int_any : ∀ (P : Measure (ι → ℝ)) [IsProbabilityMeasure P], Integrable F_R P := by
    intro P _
    refine Integrable.of_bound hcont_FR.aestronglyMeasurable B_FR (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hFR_le z
  have hmom_bound : ∀ (ν₁ : Measure ℝ) [IsProbabilityMeasure ν₁],
      Integrable (fun s : ℝ => s ^ (2 * N)) ν₁ → (∫ s : ℝ, s ^ (2 * N) ∂ν₁ ≤ B_N) →
      Integrable (fun z : ι → ℝ => 1 + ∑ i, z i ^ (2 * N)) (Measure.pi fun _ : ι => ν₁) ∧
      ∫ z, (1 + ∑ i, z i ^ (2 * N)) ∂Measure.pi (fun _ : ι => ν₁) ≤ M_mom := by
    intro ν₁ _ hν₁_int hν₁_le
    have hcoord_int : ∀ i : ι, Integrable (fun z : ι → ℝ => z i ^ (2 * N))
        (Measure.pi fun _ : ι => ν₁) := fun i =>
      (measurePreserving_eval (fun _ : ι => ν₁) i).integrable_comp_of_integrable hν₁_int
    have hsum_int : Integrable (fun z : ι → ℝ => ∑ i, z i ^ (2 * N))
        (Measure.pi fun _ : ι => ν₁) :=
      integrable_finsetSum _ fun i _ => hcoord_int i
    refine ⟨(integrable_const (1 : ℝ)).add hsum_int, ?_⟩
    rw [integral_add (integrable_const (1 : ℝ)) hsum_int, integral_const, probReal_univ,
      smul_eq_mul, mul_one, integral_finsetSum _ fun i _ => hcoord_int i]
    have hterm : ∀ i : ι, ∫ z, z i ^ (2 * N) ∂Measure.pi (fun _ : ι => ν₁) =
        ∫ s, s ^ (2 * N) ∂ν₁ := fun i => by
      have hmp := measurePreserving_eval (fun _ : ι => ν₁) i
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable
        (continuous_pow _).aestronglyMeasurable).symm
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [M_mom]
    gcongr
  have htrunc_γ : |∫ z, |MvPolynomial.eval z p| ^ q ∂γ - ∫ z, F_R z ∂γ| ≤ ε / 6 := by
    have ⟨hdom_int, hdom_le⟩ := hmom_bound (gaussianReal 0 1) hgauss_2N_int (le_max_right _ _)
    rw [← integral_sub hgauss_int (hFR_int_any γ)]
    calc |∫ z, (|MvPolynomial.eval z p| ^ q - F_R z) ∂γ|
        ≤ ∫ z, |(|MvPolynomial.eval z p| ^ q - F_R z)| ∂γ := abs_integral_le_integral_abs
      _ ≤ ∫ z, (C / R ^ 2) * (1 + ∑ i, z i ^ (2 * N)) ∂γ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (hdom_int.const_mul _) (ae_of_all _ fun z => htrunc_pt R hR1 z)
      _ = (C / R ^ 2) * ∫ z, (1 + ∑ i, z i ^ (2 * N)) ∂γ := integral_const_mul _ _
      _ ≤ (C / R ^ 2) * M_mom := mul_le_mul_of_nonneg_left hdom_le (by positivity)
      _ ≤ ε / 6 := hR_err
  set L_hyb : ℝ := (Fintype.card ι : ℝ) * (6 * (K : ℝ))
  have hL_hyb0 : 0 ≤ L_hyb := by positivity
  set M₀ : ℕ := max 1 (Nat.ceil ((3 * ((2 * L_hyb + 1) / ε) ^ 3) ^ 2) + 1)
  refine ⟨M₀, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm_big : (3 * ((2 * L_hyb + 1) / ε) ^ 3) ^ 2 < (m : ℝ) := by
    have h1 : Nat.ceil ((3 * ((2 * L_hyb + 1) / ε) ^ 3) ^ 2) + 1 ≤ m :=
      le_trans (le_max_right _ _) hm
    have h2 : (3 * ((2 * L_hyb + 1) / ε) ^ 3) ^ 2 ≤
        (Nat.ceil ((3 * ((2 * L_hyb + 1) / ε) ^ 3) ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil ((3 * ((2 * L_hyb + 1) / ε) ^ 3) ^ 2) : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast h1
    linarith
  have : IsProbabilityMeasure (rademacherLaw m) := isProbabilityMeasure_rademacherLaw m
  set P_m : Measure (ι → ℝ) := Measure.pi fun _ : ι => rademacherLaw m
  have hrad_2N_int : Integrable (fun s : ℝ => s ^ (2 * N)) (rademacherLaw m) := by
    rw [rademacherLaw]
    exact (integrable_map_measure (continuous_pow _).aestronglyMeasurable
      (measurable_of_finite _).aemeasurable).2 (.of_finite)
  have hPm_int : Integrable (fun z => |MvPolynomial.eval z p| ^ q) P_m := by
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin m → Bool))) :=
      isProbabilityMeasure_uniformOn_univ _
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set (ι × Fin m → Bool))) :=
      isProbabilityMeasure_uniformOn_univ _
    have hmap : P_m = (uniformOn (Set.univ : Set (ι × Fin m → Bool))).map
        (fun b i => rademacherAvg m (fun j => b (i, j))) := by
      have h1 : P_m = (Measure.pi (fun _ : ι => uniformOn (Set.univ : Set (Fin m → Bool)))).map
          (fun g i => rademacherAvg m (g i)) := by
        simpa [P_m, rademacherLaw] using
          (Measure.pi_map_pi (μ := fun _ : ι => uniformOn (Set.univ : Set (Fin m → Bool)))
            (f := fun _ : ι => rademacherAvg m)
            (fun _ => (measurable_of_finite _).aemeasurable)).symm
      rw [h1, pi_uniformOn_univ]
      have hcurry := map_uniformOn_univ_equiv (Equiv.curry ι (Fin m) Bool)
      rw [← hcurry, Measure.map_map (by fun_prop) (measurable_of_finite _)]
      rfl
    rw [hmap]
    exact (integrable_map_measure hcont_p.aestronglyMeasurable
      (measurable_of_finite _).aemeasurable).2 (.of_finite)
  have htrunc_m : |∫ z, |MvPolynomial.eval z p| ^ q ∂P_m - ∫ z, F_R z ∂P_m| ≤ ε / 6 := by
    have ⟨hdom_int, hdom_le⟩ := hmom_bound (rademacherLaw m) hrad_2N_int
      ((integral_pow_two_mul_rademacherLaw_le hm1 hN).trans (le_max_left _ _))
    rw [← integral_sub hPm_int (hFR_int_any P_m)]
    calc |∫ z, (|MvPolynomial.eval z p| ^ q - F_R z) ∂P_m|
        ≤ ∫ z, |(|MvPolynomial.eval z p| ^ q - F_R z)| ∂P_m := abs_integral_le_integral_abs
      _ ≤ ∫ z, (C / R ^ 2) * (1 + ∑ i, z i ^ (2 * N)) ∂P_m :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (hdom_int.const_mul _) (ae_of_all _ fun z => htrunc_pt R hR1 z)
      _ = (C / R ^ 2) * ∫ z, (1 + ∑ i, z i ^ (2 * N)) ∂P_m := integral_const_mul _ _
      _ ≤ (C / R ^ 2) * M_mom := mul_le_mul_of_nonneg_left hdom_le (by positivity)
      _ ≤ ε / 6 := hR_err
  have hhyb : |∫ z, F_R z ∂P_m - ∫ z, F_R z ∂γ| < ε / 2 := by
    have hstep : |∫ z, F_R z ∂P_m - ∫ z, F_R z ∂γ| ≤
        L_hyb * (3 / √(m : ℝ)) ^ (1 / 3 : ℝ) := by
      have hsum := abs_integral_pi_sub_le_sum (fun _ : ι => rademacherLaw m)
        (fun _ : ι => gaussianReal 0 1) (F := F_R)
        (fun _ => 6 * (K : ℝ) * (3 / √(m : ℝ)) ^ (1 / 3 : ℝ)) fun s t ht => ?_
      · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, L_hyb, mul_assoc] using hsum
      · have := isProbabilityMeasure_piecewise (fun _ : ι => rademacherLaw m)
          (fun _ : ι => gaussianReal 0 1) s
        have hint : ∀ u : Finset ι, Integrable F_R
            (Measure.pi (u.piecewise (fun _ : ι => gaussianReal 0 1)
              (fun _ : ι => rademacherLaw m))) := fun u => by
          have := isProbabilityMeasure_piecewise (fun _ : ι => rademacherLaw m)
            (fun _ : ι => gaussianReal 0 1) u
          exact hFR_int_any _
        rw [integral_pi_piecewise_insert_sub _ _ ht hint, ← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun v => ?_)).trans_eq
          (by rw [probReal_univ, mul_one])
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact abs_integral_rademacherLaw_sub_gaussianReal_le hm1 (hFR_lip v t)
    have hsqrt_m : 3 * ((2 * L_hyb + 1) / ε) ^ 3 < √(m : ℝ) := by
      have hnn : 0 ≤ 3 * ((2 * L_hyb + 1) / ε) ^ 3 := by positivity
      exact (Real.lt_sqrt hnn).2 hm_big
    have hdiv_lt : 3 / √(m : ℝ) < (ε / (2 * L_hyb + 1)) ^ 3 := by
      have hsqrt_pos : 0 < √(m : ℝ) := by positivity
      have hinv : 3 / √(m : ℝ) < (((2 * L_hyb + 1) / ε) ^ 3)⁻¹ := by
        rw [div_lt_iff₀ hsqrt_pos, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
        linarith
      refine hinv.trans_eq ?_
      rw [← inv_pow, inv_div]
    have hrpow_lt : (3 / √(m : ℝ)) ^ (1 / 3 : ℝ) < ε / (2 * L_hyb + 1) := by
      have h1 : (3 / √(m : ℝ)) ^ (1 / 3 : ℝ) < ((ε / (2 * L_hyb + 1)) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) hdiv_lt (by norm_num)
      refine h1.trans_eq ?_
      rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    calc |∫ z, F_R z ∂P_m - ∫ z, F_R z ∂γ|
        ≤ L_hyb * (3 / √(m : ℝ)) ^ (1 / 3 : ℝ) := hstep
      _ ≤ (L_hyb + 1 / 2) * (3 / √(m : ℝ)) ^ (1 / 3 : ℝ) := by
          have : 0 ≤ (3 / √(m : ℝ)) ^ (1 / 3 : ℝ) := by positivity
          nlinarith
      _ < (L_hyb + 1 / 2) * (ε / (2 * L_hyb + 1)) :=
          mul_lt_mul_of_pos_left hrpow_lt (by linarith)
      _ = ε / 2 := by
          have hne : 2 * L_hyb + 1 ≠ 0 := by linarith
          field_simp [hne]
  rw [Real.dist_eq]
  have htri : |∫ z, |MvPolynomial.eval z p| ^ q ∂P_m - ∫ z, |MvPolynomial.eval z p| ^ q ∂γ| ≤
      |∫ z, |MvPolynomial.eval z p| ^ q ∂P_m - ∫ z, F_R z ∂P_m| +
      |∫ z, F_R z ∂P_m - ∫ z, F_R z ∂γ| +
      |∫ z, |MvPolynomial.eval z p| ^ q ∂γ - ∫ z, F_R z ∂γ| := by
    have h1 := abs_sub_le (∫ z, |MvPolynomial.eval z p| ^ q ∂P_m) (∫ z, F_R z ∂P_m)
      (∫ z, |MvPolynomial.eval z p| ^ q ∂γ)
    have h2 := abs_sub_le (∫ z, F_R z ∂P_m) (∫ z, F_R z ∂γ) (∫ z, |MvPolynomial.eval z p| ^ q ∂γ)
    rw [abs_sub_comm (∫ z, F_R z ∂γ)] at h2
    linarith
  linarith

/-- Evaluating a degree-`d` polynomial on `ι` normalized Rademacher averages yields a function of
Boolean degree at most `d` on `ι × Fin m → Bool`. -/
private lemma eval_rademacherAvg_mem_lowDegree {ι : Type*} [Finite ι]
    {d : ℕ} {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d) (m : ℕ) :
    (fun b : ι × Fin m → Bool =>
      MvPolynomial.eval (fun i => rademacherAvg m (fun j => b (i, j))) p) ∈
      Cslib.BitString.lowDegree ℝ (ι × Fin m) d := by
  classical
  have := Fintype.ofFinite ι
  have hcoord : ∀ i : ι, (fun b : ι × Fin m → Bool => rademacherAvg m (fun j => b (i, j))) ∈
      Cslib.BitString.lowDegree ℝ (ι × Fin m) 1 := fun i => by
    have hfun : (fun b : ι × Fin m → Bool => rademacherAvg m (fun j => b (i, j))) =
        (√(m : ℝ))⁻¹ • ∑ j : Fin m,
          ((1 : (ι × Fin m → Bool) → ℝ) -
            (2 : ℝ) • fun b : ι × Fin m → Bool => Cslib.BitString.bitVal ℝ (b (i, j))) := by
      funext b
      simp only [rademacherAvg, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, Pi.one_apply,
        smul_eq_mul, Cslib.BitString.signVal_eq_one_sub_two_mul_bitVal]
    rw [hfun]
    refine Submodule.smul_mem _ _ (Cslib.BitString.sum_mem_lowDegree _ fun j _ => ?_)
    exact Submodule.sub_mem _ (Cslib.BitString.one_mem_lowDegree 1)
      (Submodule.smul_mem _ _ (Cslib.BitString.bitVal_mem_lowDegree (i, j)))
  have hmon : ∀ (s : ι →₀ ℕ) (S : Finset ι),
      (fun b : ι × Fin m → Bool => ∏ i ∈ S, rademacherAvg m (fun j => b (i, j)) ^ s i) ∈
        Cslib.BitString.lowDegree ℝ (ι × Fin m) (∑ i ∈ S, s i) := fun s S => by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact Cslib.BitString.one_mem_lowDegree (R := ℝ) (ι := ι × Fin m) 0
    | insert i S hi ih =>
      have hfun : (fun b : ι × Fin m → Bool =>
            ∏ j ∈ insert i S, rademacherAvg m (fun k => b (j, k)) ^ s j) =
          (fun b => rademacherAvg m (fun k => b (i, k))) ^ s i *
            (fun b => ∏ j ∈ S, rademacherAvg m (fun k => b (j, k)) ^ s j) := by
        funext b
        simp only [Finset.prod_insert hi, Pi.mul_apply, Pi.pow_apply]
      rw [hfun, Finset.sum_insert hi]
      have hpow : (fun b : ι × Fin m → Bool => rademacherAvg m (fun k => b (i, k))) ^ s i ∈
          Cslib.BitString.lowDegree ℝ (ι × Fin m) (s i) := by
        simpa only [mul_one] using Cslib.BitString.pow_mem_lowDegree (hcoord i) (s i)
      exact Cslib.BitString.mul_mem_lowDegree hpow ih
  have hsum_eq : (fun b : ι × Fin m → Bool =>
        MvPolynomial.eval (fun i => rademacherAvg m (fun j => b (i, j))) p) =
      ∑ s ∈ p.support, p.coeff s •
        (fun b : ι × Fin m → Bool => ∏ i, rademacherAvg m (fun j => b (i, j)) ^ s i) := by
    funext b
    rw [MvPolynomial.eval_eq']
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum_eq]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
  have hdeg : ∑ i : ι, s i ≤ d := by
    have h1 : s.sum (fun _ k => k) ≤ d := (MvPolynomial.le_totalDegree hs).trans hp
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  exact Cslib.BitString.lowDegree_mono hdeg (hmon s Finset.univ)

end RademacherApproximation

/-! ### Gaussian hypercontractivity (`q ≥ 2`) and Bonami reasonableness -/

section GaussianHypercontractivity

variable {ι : Type*} [Fintype ι]

/-- **Gaussian hypercontractivity (`q ≥ 2`)**: for every multivariate polynomial `p` of total
degree at most `d` and every real `q ≥ 2`,
`(∫ |p(z)| ^ q dγⁿ) ^ (1 / q) ≤ √(q - 1) ^ d * √(∫ p(z) ^ 2 dγⁿ)`
under the standard Gaussian product measure `γⁿ`. -/
theorem rpow_integral_abs_eval_rpow_le_pi_gaussianReal {d : ℕ} {p : MvPolynomial ι ℝ}
    (hp : p.totalDegree ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    (∫ z, |MvPolynomial.eval z p| ^ q ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ (1 / q) ≤
      √(q - 1) ^ d *
        √(∫ z, MvPolynomial.eval z p ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1) := by
  classical
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  have hcont_eval : Continuous fun z : ι → ℝ => MvPolynomial.eval z p :=
    continuous_eval_mvPolynomial p
  have hmeas_q : Measurable fun z : ι → ℝ => |MvPolynomial.eval z p| ^ q :=
    (hcont_eval.abs.rpow_const fun _ => Or.inr (by linarith)).measurable
  have hmeas_2 : Measurable fun z : ι → ℝ => |MvPolynomial.eval z p| ^ (2 : ℝ) :=
    (hcont_eval.abs.rpow_const fun _ => Or.inr (by norm_num)).measurable
  have htend_q := tendsto_integral_abs_eval_rpow_rademacherLaw p hq
  have htend_2 := tendsto_integral_abs_eval_rpow_rademacherLaw p (q := 2) le_rfl
  have hlhs_tend : Tendsto (fun m : ℕ =>
      (∫ z, |MvPolynomial.eval z p| ^ q ∂Measure.pi fun _ : ι => rademacherLaw m) ^ (1 / q))
      atTop (nhds ((∫ z, |MvPolynomial.eval z p| ^ q ∂γ) ^ (1 / q))) :=
    (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / q)).continuousAt.tendsto.comp
      htend_q
  have hrhs_tend : Tendsto (fun m : ℕ =>
      √(q - 1) ^ d *
        √(∫ z, |MvPolynomial.eval z p| ^ (2 : ℝ) ∂Measure.pi fun _ : ι => rademacherLaw m))
      atTop (nhds (√(q - 1) ^ d * √(∫ z, |MvPolynomial.eval z p| ^ (2 : ℝ) ∂γ))) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp htend_2).const_mul _
  have hbound : ∀ m : ℕ,
      (∫ z, |MvPolynomial.eval z p| ^ q ∂Measure.pi fun _ : ι => rademacherLaw m) ^ (1 / q) ≤
        √(q - 1) ^ d *
          √(∫ z, |MvPolynomial.eval z p| ^ (2 : ℝ) ∂Measure.pi fun _ : ι => rademacherLaw m) := by
    intro m
    set f : (ι × Fin m → Bool) → ℝ :=
      fun b => MvPolynomial.eval (fun i => rademacherAvg m (fun j => b (i, j))) p
    have hbon := Cslib.BitString.lpNorm_le_sqrt_pow_mul_lpNorm_two hq
      (eval_rademacherAvg_mem_lowDegree hp m)
    rw [integral_pi_rademacherLaw m hmeas_q, integral_pi_rademacherLaw m hmeas_2]
    have h2eq : 𝔼 b : ι × Fin m → Bool, |f b| ^ (2 : ℝ) = 𝔼 b, f b ^ 2 :=
      Finset.expect_congr rfl fun b _ => by rw [Real.rpow_two, sq_abs]
    rw [h2eq]
    rw [Cslib.lpNorm_two, Cslib.lpNorm] at hbon
    simpa only [one_div] using hbon
  have hlim := le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend hbound
  have hsq_eq : ∫ z, |MvPolynomial.eval z p| ^ (2 : ℝ) ∂γ = ∫ z, MvPolynomial.eval z p ^ 2 ∂γ :=
    integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [Real.rpow_two, sq_abs])
  rwa [hsq_eq] at hlim

/-- `eLpNorm` form of Gaussian hypercontractivity for `q ≥ 2`. -/
theorem eLpNorm_eval_le_pi_gaussianReal {d : ℕ} {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d)
    {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun z : ι → ℝ => MvPolynomial.eval z p) (ENNReal.ofReal q)
        (Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      ENNReal.ofReal (√(q - 1) ^ d) *
        eLpNorm (fun z : ι → ℝ => MvPolynomial.eval z p) 2
          (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  have hqpos : 0 < q := by linarith
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hqpos).ne'
  have hqtop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hqpos.le
  have hmeas : AEStronglyMeasurable (fun z : ι → ℝ => MvPolynomial.eval z p) γ :=
    (memLp_eval_pi_gaussianReal p).aestronglyMeasurable
  have hLHS : eLpNorm (fun z => MvPolynomial.eval z p) (ENNReal.ofReal q) γ =
      ENNReal.ofReal ((∫ z, |MvPolynomial.eval z p| ^ q ∂γ) ^ (1 / q)) := by
    rw [eLpNorm_eq_eLpNorm' hq0 hqtop hmeas, eLpNorm', htoReal]
    have hlint : ∫⁻ z, ‖MvPolynomial.eval z p‖ₑ ^ q ∂γ =
        ENNReal.ofReal (∫ z, |MvPolynomial.eval z p| ^ q ∂γ) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (integrable_abs_eval_rpow_pi_gaussianReal p hqpos.le)
        (ae_of_all _ fun z => Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr fun z => ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqpos.le]
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
  have hRHS : eLpNorm (fun z => MvPolynomial.eval z p) 2 γ =
      ENNReal.ofReal (√(∫ z, MvPolynomial.eval z p ^ 2 ∂γ)) := by
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hmeas, eLpNorm']
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2]
    have hlint : ∫⁻ z, ‖MvPolynomial.eval z p‖ₑ ^ (2 : ℝ) ∂γ =
        ENNReal.ofReal (∫ z, MvPolynomial.eval z p ^ 2 ∂γ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_eval_sq_pi_gaussianReal p)
        (ae_of_all _ fun z => sq_nonneg _)]
      refine lintegral_congr fun z => ?_
      rw [Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
    rw [hlint, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)]
  rw [hLHS, hRHS, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (rpow_integral_abs_eval_rpow_le_pi_gaussianReal hp hq)

/-- Every multivariate polynomial of total degree at most `d` is `d`-hypercontractive under the
standard Gaussian product measure `γⁿ`. -/
theorem isHypercontractive_eval_pi_gaussianReal {d : ℕ} {p : MvPolynomial ι ℝ}
    (hp : p.totalDegree ≤ d) :
    IsHypercontractive d (fun z : ι → ℝ => MvPolynomial.eval z p)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
  ⟨fun _ hq => memLp_eval_pi_gaussianReal_of_ne_top p hq,
    fun hq => rpow_integral_abs_eval_rpow_le_pi_gaussianReal hp hq⟩

/-- Every multivariate polynomial of total degree at most `d` is `d`-hypercontractive under
`stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem isHypercontractive_eval_stdGaussian {d : ℕ} {p : MvPolynomial ι ℝ}
    (hp : p.totalDegree ≤ d) :
    IsHypercontractive d (fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (WithLp.ofLp x) p)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hmp := measurePreserving_toLp_pi_gaussianReal ι
  have hcont : Continuous fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (WithLp.ofLp x) p :=
    (continuous_eval_mvPolynomial p).comp (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ))
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (WithLp.ofLp x) p)
      ((Measure.pi fun _ : ι => gaussianReal 0 1).map (fun z => MvPolynomial.eval z p))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    refine ⟨hcont.aemeasurable, ?_⟩
    rw [← hmp.map_eq, Measure.map_map hcont.measurable hmp.measurable]
    rfl
  have hlaw_pi : HasLaw (fun z : ι → ℝ => MvPolynomial.eval z p)
      ((Measure.pi fun _ : ι => gaussianReal 0 1).map (fun z => MvPolynomial.eval z p))
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    ⟨(memLp_eval_pi_gaussianReal p).aestronglyMeasurable.aemeasurable, rfl⟩
  exact hlaw.isHypercontractive_iff.2
    (hlaw_pi.isHypercontractive_iff.1 (isHypercontractive_eval_pi_gaussianReal hp))

/-- **Gaussian Bonami inequality**: for every multivariate polynomial `p` of total degree at most
`d`, `∫ p(z) ^ 4 dγⁿ ≤ 9 ^ d * (∫ p(z) ^ 2 dγⁿ) ^ 2`. -/
theorem integral_eval_pow_four_le_pi_gaussianReal {d : ℕ} {p : MvPolynomial ι ℝ}
    (hp : p.totalDegree ≤ d) :
    ∫ z, MvPolynomial.eval z p ^ 4 ∂Measure.pi (fun _ : ι => gaussianReal 0 1) ≤
      9 ^ d * (∫ z, MvPolynomial.eval z p ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ 2 :=
  (isHypercontractive_eval_pi_gaussianReal hp).integral_pow_four_le

/-- Every multivariate polynomial of total degree at most `d` is `9 ^ d`-reasonable under the
standard Gaussian product measure. -/
theorem isReasonable_eval_pi_gaussianReal {d : ℕ} {p : MvPolynomial ι ℝ}
    (hp : p.totalDegree ≤ d) :
    IsReasonable (9 ^ d) (fun z : ι → ℝ => MvPolynomial.eval z p)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
  (isHypercontractive_eval_pi_gaussianReal hp).isReasonable

/-- Every multivariate polynomial of total degree at most `d` is `9 ^ d`-reasonable under
`stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem isReasonable_eval_stdGaussian {d : ℕ} {p : MvPolynomial ι ℝ}
    (hp : p.totalDegree ≤ d) :
    IsReasonable (9 ^ d) (fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (WithLp.ofLp x) p)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
  (isHypercontractive_eval_stdGaussian hp).isReasonable

end GaussianHypercontractivity

/-! ### Reverse `L_2`-to-`L_r` moment comparison (`0 < r ≤ 2`) and general `L_q`-to-`L_r` -/

section ReverseMoments

variable {ι : Type*} [Fintype ι]

/-- Log-convexity of moments for Bochner integrals of nonnegative functions: for `0 < θ < 1` and
`0 ≤ a, b` with `f ^ a`, `f ^ b`, and `f ^ (θ a + (1 - θ) b)` integrable,
`∫ f ^ (θ a + (1 - θ) b) ∂μ ≤ (∫ f ^ a ∂μ) ^ θ * (∫ f ^ b ∂μ) ^ (1 - θ)`. -/
private lemma integral_rpow_convex_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    {θ a b : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfa : Integrable (fun ω => f ω ^ a) μ) (hfb : Integrable (fun ω => f ω ^ b) μ)
    (hfab : Integrable (fun ω => f ω ^ (θ * a + (1 - θ) * b)) μ) :
    ∫ ω, f ω ^ (θ * a + (1 - θ) * b) ∂μ ≤
      (∫ ω, f ω ^ a ∂μ) ^ θ * (∫ ω, f ω ^ b ∂μ) ^ (1 - θ) := by
  have hθ' : 0 < 1 - θ := by linarith
  have h1 := ENNReal.lintegral_mul_norm_pow_le
    (f := fun ω => ENNReal.ofReal (f ω ^ a))
    (g := fun ω => ENNReal.ofReal (f ω ^ b))
    (hfa.aemeasurable.ennreal_ofReal) (hfb.aemeasurable.ennreal_ofReal)
    hθ₀.le hθ'.le (by ring)
  have hL : ∫⁻ ω, ENNReal.ofReal (f ω ^ a) ^ θ * ENNReal.ofReal (f ω ^ b) ^ (1 - θ) ∂μ =
      ENNReal.ofReal (∫ ω, f ω ^ (θ * a + (1 - θ) * b) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfab
      (ae_of_all _ fun ω => Real.rpow_nonneg (hf ω) _)]
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hf ω) a) hθ₀.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hf ω) b) hθ'.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg (hf ω) a) θ),
      ← Real.rpow_mul (hf ω), ← Real.rpow_mul (hf ω), mul_comm a θ, mul_comm b (1 - θ),
      ← Real.rpow_add_of_nonneg (hf ω) (mul_nonneg hθ₀.le ha) (mul_nonneg hθ'.le hb)]
  have hRa : (∫⁻ ω, ENNReal.ofReal (f ω ^ a) ∂μ) ^ θ =
      ENNReal.ofReal ((∫ ω, f ω ^ a ∂μ) ^ θ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfa (ae_of_all _ fun ω => Real.rpow_nonneg (hf ω) a),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (hf ω) a) hθ₀.le]
  have hRb : (∫⁻ ω, ENNReal.ofReal (f ω ^ b) ∂μ) ^ (1 - θ) =
      ENNReal.ofReal ((∫ ω, f ω ^ b ∂μ) ^ (1 - θ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfb (ae_of_all _ fun ω => Real.rpow_nonneg (hf ω) b),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (hf ω) b) hθ'.le]
  rw [hL, hRa, hRb, ← ENNReal.ofReal_mul (Real.rpow_nonneg
    (integral_nonneg fun ω => Real.rpow_nonneg (hf ω) a) θ)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (hf ω) a) θ)
    (Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (hf ω) b) (1 - θ)))).1 h1

/-- **Reverse `L_2`-to-`L_r` moment comparison for `d`-hypercontractive random variables**:
if `X` is `d`-hypercontractive on a finite measure space and `0 < r ≤ 2`, then
`√(∫ X ^ 2 ∂μ) ≤ exp (d * (2 / r - 1)) * (∫ |X| ^ r ∂μ) ^ (1 / r)`. -/
theorem IsHypercontractive.sqrt_integral_sq_le_exp_mul_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} {X : Ω → ℝ} (hX : IsHypercontractive d X μ)
    {r : ℝ} (hr₀ : 0 < r) (hr₂ : r ≤ 2) :
    √(∫ ω, X ω ^ 2 ∂μ) ≤ Real.exp (d * (2 / r - 1)) * (∫ ω, |X ω| ^ r ∂μ) ^ (1 / r) := by
  rcases hr₂.eq_or_lt with rfl | hr₂
  · rw [div_self two_ne_zero, sub_self, mul_zero, Real.exp_zero, one_mul, Real.sqrt_eq_rpow]
    have heq : ∫ ω, |X ω| ^ (2 : ℝ) ∂μ = ∫ ω, X ω ^ 2 ∂μ :=
      integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [Real.rpow_two, sq_abs])
    rw [heq]
  set m := ∫ ω, X ω ^ 2 ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  rcases hm0.eq_or_lt with hm0 | hmpos
  · rw [← hm0, Real.sqrt_zero]
    exact mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
  have hpos : ∀ s : ℝ, 0 < s → 0 < ∫ ω, |X ω| ^ s ∂μ := by
    intro s hs
    refine (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _).lt_of_ne' fun h =>
      hmpos.ne' ?_
    have hae : (fun ω => |X ω| ^ s) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        (hX.integrable_abs_rpow hs.le)).1 h
    have hae2 : (fun ω => X ω ^ 2) =ᵐ[μ] 0 :=
      hae.mono fun ω hω => by
        simp only [Pi.zero_apply] at hω ⊢
        have h0 : X ω = 0 := by
          simpa [Real.rpow_eq_zero (abs_nonneg _) hs.ne', abs_eq_zero] using hω
        rw [h0, zero_pow two_ne_zero]
    have hm0' : m = 0 := by
      dsimp only [m]
      rw [integral_congr_ae hae2]
      simp only [Pi.zero_apply, integral_zero]
    exact hm0'
  set A := ∫ ω, |X ω| ^ r ∂μ with hA
  have hApos : 0 < A := hpos r hr₀
  have key : ∀ ε : ℝ, 0 < ε →
      r / 2 * Real.log m ≤ Real.log A + (2 - r) * d + (2 - r) * d / 2 * ε := by
    intro ε hε
    have hD : 0 < 2 + ε - r := by linarith only [hr₂, hε]
    have hθ0 : 0 < ε / (2 + ε - r) := div_pos hε hD
    have hθ1 : ε / (2 + ε - r) < 1 := (div_lt_one hD).2 (by linarith only [hr₀, hr₂])
    have hexp : ε / (2 + ε - r) * r + (1 - ε / (2 + ε - r)) * (2 + ε) = 2 := by
      field_simp; ring
    have hhol := integral_rpow_convex_le (μ := μ) (f := fun ω => |X ω|)
      (fun _ => abs_nonneg _) hθ0 hθ1 hr₀.le (by positivity : (0 : ℝ) ≤ 2 + ε)
      (hX.integrable_abs_rpow hr₀.le)
      (hX.integrable_abs_rpow (by positivity))
      (hX.integrable_abs_rpow (by rw [hexp]; norm_num))
    rw [hexp] at hhol
    have hsq_eq : ∫ ω, |X ω| ^ (2 : ℝ) ∂μ = m :=
      integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [Real.rpow_two, sq_abs])
    rw [hsq_eq] at hhol
    have hBpos : 0 < ∫ ω, |X ω| ^ (2 + ε) ∂μ := hpos (2 + ε) (by positivity)
    set B := ∫ ω, |X ω| ^ (2 + ε) ∂μ with hB
    have hlog1 : Real.log m ≤
        ε / (2 + ε - r) * Real.log A + (1 - ε / (2 + ε - r)) * Real.log B := by
      have := Real.log_le_log hmpos hhol
      rwa [Real.log_mul (Real.rpow_pos_of_pos hApos _).ne' (Real.rpow_pos_of_pos hBpos _).ne',
        Real.log_rpow hApos, Real.log_rpow hBpos] at this
    have hbon := hX.rpow_integral_abs_rpow_le (q := 2 + ε) (by linarith only [hε])
    rw [← hB, ← hm, one_div] at hbon
    have hlog2 : (2 + ε)⁻¹ * Real.log B ≤ d * (Real.log (1 + ε) / 2) + Real.log m / 2 := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hBpos _) hbon
      rwa [Real.log_rpow hBpos,
        Real.log_mul (pow_pos (Real.sqrt_pos.2 (by linarith only [hε])) _).ne'
          (Real.sqrt_pos.2 hmpos).ne', Real.log_pow, Real.log_sqrt (by linarith only [hε]),
        Real.log_sqrt hmpos.le, show 2 + ε - 1 = 1 + ε by ring] at this
    have hlog3 : Real.log (1 + ε) ≤ ε := by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ε)]
    have h1 : (2 + ε - r) * Real.log m ≤ ε * Real.log A + (2 - r) * Real.log B := by
      have := mul_le_mul_of_nonneg_left hlog1 hD.le
      have e : (2 + ε - r) * (ε / (2 + ε - r) * Real.log A +
          (1 - ε / (2 + ε - r)) * Real.log B) = ε * Real.log A + (2 - r) * Real.log B := by
        field_simp; ring
      linarith only [this, e]
    have h2 := (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 + ε)).1 hlog2
    have h2r : (0 : ℝ) ≤ 2 - r := by linarith only [hr₂]
    have h3 := mul_le_mul_of_nonneg_left h2 h2r
    have h4 := mul_le_mul_of_nonneg_left hlog3
      (mul_nonneg (mul_nonneg h2r (by positivity)) (Nat.cast_nonneg d) :
        (0 : ℝ) ≤ (2 - r) * (2 + ε) * d)
    exact le_of_mul_le_mul_left (by linarith only [h1, h3, h4]) hε
  have hkey : r / 2 * Real.log m ≤ Real.log A + (2 - r) * d := by
    refine ge_of_tendsto ?_ (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) (a := 0) key)
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (by fun_prop) _ _ (by simp only [mul_zero, add_zero]))
  have hlogm : Real.log m * (1 / 2) ≤ d * (2 / r - 1) + Real.log A * (1 / r) := by
    have e : (d : ℝ) * (2 / r - 1) + Real.log A * (1 / r) = (Real.log A + (2 - r) * d) / r := by
      field_simp; ring
    rw [e, le_div_iff₀ hr₀]
    linarith only [hkey]
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hmpos, Real.rpow_def_of_pos hApos, ← Real.exp_add]
  exact Real.exp_le_exp.2 hlogm

/-- **General `L_q`-to-`L_r` moment comparison for `d`-hypercontractive random variables**:
for `0 < r ≤ 2 ≤ q`,
`(∫ |X| ^ q ∂μ) ^ (1 / q) ≤ √(q - 1) ^ d * exp (d * (2 / r - 1)) * (∫ |X| ^ r ∂μ) ^ (1 / r)`. -/
theorem IsHypercontractive.rpow_integral_abs_rpow_le_of_le_two_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} {X : Ω → ℝ} (hX : IsHypercontractive d X μ)
    {r q : ℝ} (hr₀ : 0 < r) (hr₂ : r ≤ 2) (hq : 2 ≤ q) :
    (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤
      √(q - 1) ^ d * Real.exp (d * (2 / r - 1)) * (∫ ω, |X ω| ^ r ∂μ) ^ (1 / r) := by
  calc (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q)
      ≤ √(q - 1) ^ d * √(∫ ω, X ω ^ 2 ∂μ) := hX.rpow_integral_abs_rpow_le hq
    _ ≤ √(q - 1) ^ d * (Real.exp (d * (2 / r - 1)) * (∫ ω, |X ω| ^ r ∂μ) ^ (1 / r)) :=
        mul_le_mul_of_nonneg_left (hX.sqrt_integral_sq_le_exp_mul_rpow hr₀ hr₂) (by positivity)
    _ = _ := by ring

/-- **Reverse `L_2`-to-`L_r` moment comparison for Gaussian polynomials**: if `p` has total degree
at most `d` and `0 < r ≤ 2`, then
`√(∫ p(z) ^ 2 dγⁿ) ≤ exp (d * (2 / r - 1)) * (∫ |p(z)| ^ r dγⁿ) ^ (1 / r)`. -/
theorem sqrt_integral_eval_sq_le_exp_mul_rpow_pi_gaussianReal {d : ℕ} {p : MvPolynomial ι ℝ}
    (hp : p.totalDegree ≤ d) {r : ℝ} (hr₀ : 0 < r) (hr₂ : r ≤ 2) :
    √(∫ z, MvPolynomial.eval z p ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      Real.exp (d * (2 / r - 1)) *
        (∫ z, |MvPolynomial.eval z p| ^ r ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ (1 / r) :=
  (isHypercontractive_eval_pi_gaussianReal hp).sqrt_integral_sq_le_exp_mul_rpow hr₀ hr₂

/-- **`L_1`-to-`L_2` comparison for Gaussian polynomials**:
`√(∫ p(z) ^ 2 dγⁿ) ≤ exp d * ∫ |p(z)| dγⁿ`. -/
theorem sqrt_integral_eval_sq_le_exp_mul_integral_abs_pi_gaussianReal {d : ℕ}
    {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d) :
    √(∫ z, MvPolynomial.eval z p ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      Real.exp d * ∫ z, |MvPolynomial.eval z p| ∂Measure.pi fun _ : ι => gaussianReal 0 1 := by
  have h := sqrt_integral_eval_sq_le_exp_mul_rpow_pi_gaussianReal hp one_pos one_le_two
  simp only [div_one, show (2 : ℝ) - 1 = 1 by norm_num, mul_one, Real.rpow_one] at h
  exact h

/-- **General `L_q`-to-`L_r` moment comparison for Gaussian polynomials**: for `0 < r ≤ 2 ≤ q`,
`(∫ |p| ^ q dγⁿ) ^ (1 / q) ≤ √(q - 1) ^ d * exp (d * (2 / r - 1)) * (∫ |p| ^ r dγⁿ) ^ (1 / r)`. -/
theorem rpow_integral_abs_eval_rpow_le_of_le_two_le_pi_gaussianReal {d : ℕ}
    {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d) {r q : ℝ} (hr₀ : 0 < r) (hr₂ : r ≤ 2)
    (hq : 2 ≤ q) :
    (∫ z, |MvPolynomial.eval z p| ^ q ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ (1 / q) ≤
      √(q - 1) ^ d * Real.exp (d * (2 / r - 1)) *
        (∫ z, |MvPolynomial.eval z p| ^ r ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ (1 / r) :=
  (isHypercontractive_eval_pi_gaussianReal hp).rpow_integral_abs_rpow_le_of_le_two_le hr₀ hr₂ hq

end ReverseMoments

/-! ### Low-degree Gaussian tail bound and Paley–Zygmund anti-concentration -/

section TailAndPaleyZygmund

/-- **Stretched-exponential tail bound for `d`-hypercontractive random variables**: if `X` is
`d`-hypercontractive under a probability measure `P` with `0 < √(∫ X ^ 2 ∂P)` and
`√(2 * exp 1) ^ d ≤ t`, then
`P.real {ω | t * √(∫ X ^ 2 ∂P) ≤ |X ω|} ≤ exp (-(d / (2 * exp 1)) * t ^ (2 / d))`. -/
theorem IsHypercontractive.measureReal_abs_ge_le_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {X : Ω → ℝ} (hX : IsHypercontractive d X P)
    (hpos : 0 < √(∫ ω, X ω ^ 2 ∂P)) {t : ℝ} (ht : √(2 * Real.exp 1) ^ d ≤ t) :
    P.real {ω | t * √(∫ y, X y ^ 2 ∂P) ≤ |X ω|} ≤
      Real.exp (-((d : ℝ) / (2 * Real.exp 1) * t ^ (2 / (d : ℝ)))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.cast_zero, zero_div, zero_mul, neg_zero, Real.exp_zero]
    exact measureReal_le_one
  set N := √(∫ y, X y ^ 2 ∂P) with hN
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h2e : 0 < 2 * Real.exp 1 := by positivity
  have ht0 : 0 < t := lt_of_lt_of_le (pow_pos (Real.sqrt_pos.2 h2e) d) ht
  set s := t ^ (2 / (d : ℝ)) with hs
  have hspos : 0 < s := Real.rpow_pos_of_pos ht0 _
  have hlogs : Real.log s = 2 / (d : ℝ) * Real.log t := Real.log_rpow ht0 _
  have hlogt : (d : ℝ) / 2 * Real.log (2 * Real.exp 1) ≤ Real.log t := by
    have := Real.log_le_log (pow_pos (Real.sqrt_pos.2 h2e) d) ht
    rwa [Real.log_pow, Real.log_sqrt h2e.le, ← mul_div_assoc, mul_div_right_comm] at this
  set q := s / Real.exp 1 with hq
  have hqpos : 0 < q := div_pos hspos he
  have hlogq : Real.log q = 2 / (d : ℝ) * Real.log t - 1 := by
    rw [hq, Real.log_div hspos.ne' he.ne', hlogs, Real.log_exp]
  have hq2 : 2 ≤ q := by
    rw [← Real.log_le_log_iff two_pos hqpos, hlogq, le_sub_iff_add_le, div_mul_eq_mul_div,
      le_div_iff₀ hdpos]
    rw [Real.log_mul two_ne_zero he.ne', Real.log_exp] at hlogt
    linarith only [hlogt]
  set D := P.real {ω | t * N ≤ |X ω|} with hD
  have hbon := hX.rpow_integral_abs_rpow_le hq2
  rw [← hN] at hbon
  have hmain : (t * N) ^ q * D ≤ (√(q - 1) ^ d * N) ^ q := by
    have hsub : {ω | t * N ≤ |X ω|} ⊆ {ω | (t * N) ^ q ≤ |X ω| ^ q} := fun ω hω =>
      Real.rpow_le_rpow (mul_nonneg ht0.le hpos.le) hω hqpos.le
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun ω => Real.rpow_nonneg (abs_nonneg (X ω)) q)
      (hX.integrable_abs_rpow hqpos.le) ((t * N) ^ q)
    have hpow_bon : ∫ ω, |X ω| ^ q ∂P ≤ (√(q - 1) ^ d * N) ^ q := by
      have h1 := Real.rpow_le_rpow
        (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
        hbon hqpos.le
      rwa [← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hqpos.ne', Real.rpow_one] at h1
    calc (t * N) ^ q * D
        ≤ (t * N) ^ q * P.real {ω | (t * N) ^ q ≤ |X ω| ^ q} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)
      _ ≤ ∫ ω, |X ω| ^ q ∂P := hmk
      _ ≤ (√(q - 1) ^ d * N) ^ q := hpow_bon
  rcases (show 0 ≤ D from measureReal_nonneg).eq_or_lt with hD0 | hDpos
  · rw [← hD0]; positivity
  have hq1 : 0 < q - 1 := by linarith only [hq2]
  have hlog := Real.log_le_log (by positivity) hmain
  rw [Real.log_mul (by positivity) hDpos.ne', Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_mul ht0.ne' hpos.ne',
    Real.log_mul (by positivity) hpos.ne', Real.log_pow, Real.log_sqrt hq1.le] at hlog
  have hlq : Real.log (q - 1) ≤ Real.log q := Real.log_le_log hq1 (by linarith only [])
  have hkey : Real.log D ≤ -((d : ℝ) / 2 * q) := by
    have h1 : (d : ℝ) / 2 * Real.log q - Real.log t = -((d : ℝ) / 2) := by
      rw [hlogq]; field_simp; ring
    have h2 : q * ((d : ℝ) * (Real.log (q - 1) / 2)) ≤ q * ((d : ℝ) / 2 * Real.log q) := by
      have hk := mul_le_mul_of_nonneg_left hlq (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)
      exact mul_le_mul_of_nonneg_left (by linarith only [hk]) hqpos.le
    nlinarith only [hlog, h1, h2, hqpos]
  have hfinal : (d : ℝ) / (2 * Real.exp 1) * s = (d : ℝ) / 2 * q := by
    rw [hq]; field_simp
  rw [hfinal, ← Real.exp_log hDpos]
  exact Real.exp_le_exp.2 hkey

/-- **Gaussian low-degree tail bound**: if `p` has total degree at most `d`,
`0 < √(∫ p ^ 2 dγⁿ)`, and `√(2 * exp 1) ^ d ≤ t`, then
`Pr[|p(z)| ≥ t * √(∫ p ^ 2 dγⁿ)] ≤ exp (-(d / (2 * exp 1)) * t ^ (2 / d))`. -/
theorem measureReal_abs_eval_ge_le_exp_pi_gaussianReal {ι : Type*} [Fintype ι] {d : ℕ}
    {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d)
    (hpos : 0 < √(∫ z, MvPolynomial.eval z p ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1))
    {t : ℝ} (ht : √(2 * Real.exp 1) ^ d ≤ t) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {z | t * √(∫ y, MvPolynomial.eval y p ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1) ≤
          |MvPolynomial.eval z p|} ≤
      Real.exp (-((d : ℝ) / (2 * Real.exp 1) * t ^ (2 / (d : ℝ)))) :=
  (isHypercontractive_eval_pi_gaussianReal hp).measureReal_abs_ge_le_exp hpos ht

/-- **Paley–Zygmund anti-concentration for `B`-reasonable random variables**: under any probability
measure `P`, if `X` is `B`-reasonable with `0 < B` and `0 < ∫ X ^ 2 ∂P`, then for every
`t ∈ [0, 1]`, `(1 - t ^ 2) ^ 2 / B ≤ P.real {ω | t * √(∫ y, X y ^ 2 ∂P) < |X ω|}`. -/
theorem sq_one_sub_sq_div_le_measureReal_gt_of_isReasonable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ} {X : Ω → ℝ} (hX : IsReasonable B X P)
    (hB : 0 < B) (hpos : 0 < ∫ ω, X ω ^ 2 ∂P) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1 - t ^ 2) ^ 2 / B ≤ P.real {ω | t * √(∫ y, X y ^ 2 ∂P) < |X ω|} := by
  set m := ∫ y, X y ^ 2 ∂P with hm
  set Y : Ω → ℝ := hX.memLp.aestronglyMeasurable.mk X
  have hXY : X =ᵐ[P] Y := hX.memLp.aestronglyMeasurable.ae_eq_mk
  have hYm : Measurable Y := hX.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hYmem4 : MemLp Y 4 P := hX.memLp.ae_eq hXY
  have hY2_int : Integrable (fun ω => Y ω ^ 2) P :=
    (hYmem4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have hY4_int : Integrable (fun ω => Y ω ^ 4) P := by
    have h := hYmem4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    refine h.congr (ae_of_all _ fun ω => ?_)
    dsimp only
    rw [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
  have hY2_eq : ∫ ω, Y ω ^ 2 ∂P = m :=
    integral_congr_ae (hXY.symm.mono fun ω hω => by dsimp only; rw [hω])
  have hY4_eq : ∫ ω, Y ω ^ 4 ∂P = ∫ ω, X ω ^ 4 ∂P :=
    integral_congr_ae (hXY.symm.mono fun ω hω => by dsimp only; rw [hω])
  set A : Set Ω := {ω | t * √m < |Y ω|}
  have hAm : MeasurableSet A :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hYm)
  have hA_ae : {ω | t * √m < |X ω|} =ᵐ[P] A :=
    hXY.mono fun ω hω => by simp only [Set.mem_ofPred_eq, A, hω]
  rw [measureReal_congr hA_ae]
  have hA_eq : A = {ω | t ^ 2 * m < Y ω ^ 2} := by
    ext ω
    simp only [A, Set.mem_ofPred_eq]
    rw [← sq_lt_sq₀ (mul_nonneg ht₀ (Real.sqrt_nonneg _)) (abs_nonneg _), mul_pow,
      Real.sq_sqrt hpos.le, sq_abs]
  have hpt : ∀ ω, Y ω ^ 2 ≤ t ^ 2 * m + A.indicator (1 : Ω → ℝ) ω * Y ω ^ 2 := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, one_mul]
      linarith [mul_nonneg (sq_nonneg t) hpos.le]
    · simp only [Set.indicator_of_notMem hω, zero_mul, add_zero]
      rw [hA_eq, Set.mem_ofPred_eq, not_lt] at hω
      exact hω
  have hind_mul_int : Integrable (fun ω => A.indicator (1 : Ω → ℝ) ω * Y ω ^ 2) P := by
    refine hY2_int.mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ A
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω, sq_nonneg (Y ω)]
  have hind_sq_int : Integrable (fun ω => A.indicator (1 : Ω → ℝ) ω ^ 2) P := by
    have h1 : (fun ω => A.indicator (1 : Ω → ℝ) ω ^ 2) = A.indicator (1 : Ω → ℝ) := by
      funext ω; by_cases hω : ω ∈ A <;> simp [hω]
    rw [h1]
    exact (integrable_const (1 : ℝ)).indicator hAm
  have hsplit : m ≤ t ^ 2 * m + ∫ ω, A.indicator (1 : Ω → ℝ) ω * Y ω ^ 2 ∂P := by
    calc m = ∫ ω, Y ω ^ 2 ∂P := hY2_eq.symm
      _ ≤ ∫ ω, (t ^ 2 * m + A.indicator (1 : Ω → ℝ) ω * Y ω ^ 2) ∂P :=
          integral_mono hY2_int ((integrable_const _).add hind_mul_int) hpt
      _ = t ^ 2 * m + ∫ ω, A.indicator (1 : Ω → ℝ) ω * Y ω ^ 2 ∂P := by
          rw [integral_add (integrable_const _) hind_mul_int, integral_const, probReal_univ,
            smul_eq_mul, one_mul]
  have hlow0 : 0 ≤ (1 - t ^ 2) * m := mul_nonneg (by nlinarith) hpos.le
  have hlow : (1 - t ^ 2) * m ≤ ∫ ω, A.indicator (1 : Ω → ℝ) ω * Y ω ^ 2 ∂P := by linarith
  have hcs := sq_integral_mul_le (P := P) (f := A.indicator (1 : Ω → ℝ)) (g := fun ω => Y ω ^ 2)
    hind_sq_int (by simpa only [← pow_mul] using hY4_int) hind_mul_int
  have hind_sq_val : ∫ ω, A.indicator (1 : Ω → ℝ) ω ^ 2 ∂P = P.real A := by
    have h1 : (fun ω => A.indicator (1 : Ω → ℝ) ω ^ 2) = A.indicator (1 : Ω → ℝ) := by
      funext ω; by_cases hω : ω ∈ A <;> simp [hω]
    rw [h1, integral_indicator_one hAm]
  have hY4_sq : ∫ ω, (Y ω ^ 2) ^ 2 ∂P = ∫ ω, X ω ^ 4 ∂P := by
    rw [← hY4_eq]
    refine integral_congr_ae (ae_of_all _ fun ω => by dsimp only; ring)
  rw [hind_sq_val, hY4_sq] at hcs
  have hsq : ((1 - t ^ 2) * m) ^ 2 ≤ P.real A * (B * m ^ 2) :=
    (pow_le_pow_left₀ hlow0 hlow 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hX.integral_pow_four_le measureReal_nonneg))
  rw [div_le_iff₀ hB]
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hpos
  nlinarith

/-- **`L^2`-normalized Paley–Zygmund anti-concentration for Gaussian polynomials**:
for a degree-`d` polynomial `p` with `0 < ∫ p ^ 2 dγⁿ` and `t ∈ [0, 1]`,
`(1 - t ^ 2) ^ 2 / 9 ^ d ≤ Pr[|p(z)| > t * √(∫ p ^ 2 dγⁿ)]`. -/
theorem sq_one_sub_sq_div_nine_pow_le_measureReal_abs_eval_gt_pi_gaussianReal
    {ι : Type*} [Fintype ι] {d : ℕ} {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d)
    (hpos : 0 < ∫ z, MvPolynomial.eval z p ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1 - t ^ 2) ^ 2 / 9 ^ d ≤
      (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {z | t * √(∫ y, MvPolynomial.eval y p ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1) <
          |MvPolynomial.eval z p|} :=
  sq_one_sub_sq_div_le_measureReal_gt_of_isReasonable (isReasonable_eval_pi_gaussianReal hp)
    (by positivity) hpos ht₀ ht₁

/-- **Variance-normalized Paley–Zygmund anti-concentration for Gaussian polynomials**:
for a degree-`d` polynomial `p` with `0 < Var[p; γⁿ]` and `t ∈ [0, 1]`,
`(1 - t ^ 2) ^ 2 / 9 ^ d ≤ Pr[|p(z) - E[p]| > t * √(Var[p; γⁿ])]`. -/
theorem sq_one_sub_sq_div_nine_pow_le_measureReal_abs_eval_sub_gt_pi_gaussianReal
    {ι : Type*} [Fintype ι] {d : ℕ} {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d)
    (hvar : 0 < Var[fun z : ι → ℝ => MvPolynomial.eval z p;
      Measure.pi fun _ : ι => gaussianReal 0 1])
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1 - t ^ 2) ^ 2 / 9 ^ d ≤
      (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {z | t * √(Var[fun y : ι → ℝ => MvPolynomial.eval y p;
            Measure.pi fun _ : ι => gaussianReal 0 1]) <
          |MvPolynomial.eval z p -
            ∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1|} := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  set μ := ∫ y, MvPolynomial.eval y p ∂γ
  set q : MvPolynomial ι ℝ := p - MvPolynomial.C μ
  have hqdeg : q.totalDegree ≤ d := by
    dsimp only [q]
    rw [sub_eq_add_neg, ← map_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le hp ?_)
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le d
  have hqeval : ∀ z, MvPolynomial.eval z q = MvPolynomial.eval z p - μ := fun z => by
    simp [q]
  have hvar_eq : Var[fun y : ι → ℝ => MvPolynomial.eval y p; γ] =
      ∫ y, MvPolynomial.eval y q ^ 2 ∂γ := by
    rw [variance_eq_integral (memLp_eval_pi_gaussianReal p).aestronglyMeasurable.aemeasurable]
    refine integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [hqeval])
  rw [hvar_eq] at hvar ⊢
  simpa only [hqeval] using
    sq_one_sub_sq_div_nine_pow_le_measureReal_abs_eval_gt_pi_gaussianReal hqdeg hvar ht₀ ht₁

end TailAndPaleyZygmund

end ProbabilityTheory
