/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Crypto.Primitives.PRG.Defs
public import CslibFrontier.Computability.Circuit.Boolean.SpectralNorm
public import CslibFrontier.Computability.DecisionTree.Restrict
public import CslibFrontier.Computability.DecisionTree.SpectralNorm
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.SmallBias
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.BooleanAnalysis.Decomposition
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.SmallBias.Powering
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polarizing random walks, Fourier `L₁` tails, and fractional pseudorandomness

This module develops the polarizing random walk framework for constructing pseudorandom
generators from bounded Fourier `L₁` tails.

A real function `f : (ι → Bool) → ℝ` on the Boolean cube extends uniquely to a multilinear
function `multilinearExt f : (ι → ℝ) → ℝ` on the solid cube `[-1, 1]^ι` via its Fourier
expansion `∑ S, f̂(S) ∏_{i ∈ S} xᵢ`. This extension agrees with `f` on sign vectors
`signVec b i = signVal (b i)`, evaluates to the uniform expectation `𝔼 f` at the origin `0`,
equals the product-distribution average `∑ b, w_x(b) f(b)`, preserves the range `[a, c]` on
`[-1, 1]^ι`, and is `((c - a) / 2)`-Lipschitz in the `ℓ₁` norm on `[-1, 1]^ι`.

For any point `u ∈ [-1, 1]^ι` and coordinate step envelope `w` satisfying `0 ≤ w i` and
`|u i| + w i ≤ 1`, the shifted fractional function `b ↦ multilinearExt f (u + (p w) ⊙ signVec b)`
has Fourier coefficients `p ^ |S| · ∑ ρ, restrictionWeight u w ρ · (f ∘ ρ.fill)^(S)` averaged
over a product distribution of partial assignments (`Cslib.BitString.PartialAssignment`). Thus
every level-`k` Fourier `L₁` norm (`fourierL1Level`) of the shifted function is damped by `p ^ k`
relative to the restriction-closed `L₁` level bound of `f`.

A polarizing random walk starts at `0 ∈ [-1, 1]^ι` and iterates
`polarizingStep p x y i = x i + p * (1 - |x i|) * signVal (y i)` over independent step
distributions `D t`. Each step stays inside `[-1, 1]^ι`, preserves the expectation of
`multilinearExt f` exactly under uniform steps, contracts the boundary potential
`√(1 - |xᵢ|)` by a factor `1 - p² / 8 + p δ` when `|bias (D t) {i}| ≤ δ`, and incurs a
one-step expectation error controlled by the damped Fourier `L₁` levels of restrictions of `f`.
Telescoping the walk error across `T` steps and rounding the final fractional state via
`roundSign` yields fooling theorems (`Cslib.BitString.Fools`) for `k`-wise `δ`-biased,
small-bias, and `k`-wise independent step distributions, an explicit-seed deterministic generator
(`seededPolarizingGenerator`) satisfying `Cslib.Crypto.PRG.Generator.Secure` against any
restriction-closed class with geometric Fourier `L₁` bounds, and concrete instantiations for
bounded-depth decision trees (`Cslib.DecisionTree`) and bounded-cost Boolean circuits
(`Cslib.Circuits.Circuit`).

## Main definitions

* `Cslib.Derandomization.signVec`: embed a Boolean string into `{-1, 1}^ι ⊆ ℝ^ι`.
* `Cslib.Derandomization.roundSign`: round a fractional vector in `ℝ^ι` to a Boolean string.
* `Cslib.Derandomization.multilinearExt`: multilinear extension of a Boolean-cube function to `ℝ^ι`.
* `Cslib.Derandomization.productWeight`: product Bernoulli weight representing `multilinearExt`.
* `Cslib.Derandomization.fourierL1Level`, `Cslib.Derandomization.fourierL1Tail`: level-`k` and
  degree-at-least-`k` Fourier `L₁` norms.
* `Cslib.Derandomization.multilinearDeriv`: multilinear partial derivative on `ℝ^ι`.
* `Cslib.Derandomization.restrictionWeight`: product weight on partial assignments decomposing
  a fractional shift `u + w ⊙ signVec b`.
* `Cslib.Derandomization.polarizingStep`, `Cslib.Derandomization.polarizingWalkFrom`,
  `Cslib.Derandomization.polarizingWalk`, `Cslib.Derandomization.polarizingPRG`: single-step and
  iterated polarizing random walks and their rounded Boolean output.
* `Cslib.Derandomization.splitSeed`, `Cslib.Derandomization.seededPolarizingGenerator`:
  deterministic PRG built from `T` independent seeds of a small-bias step map.

## Main results

* `Cslib.Derandomization.multilinearExt_signVec`, `Cslib.Derandomization.multilinearExt_zero`,
  `Cslib.Derandomization.multilinearExt_eq_sum_productWeight`,
  `Cslib.Derandomization.multilinearExt_eq_eval_multilinearExtension`: core identities of the
  multilinear extension.
* `Cslib.Derandomization.abs_multilinearExt_sub_le`,
  `Cslib.Derandomization.abs_apply_roundSign_sub_multilinearExt_le`: `ℓ₁`-Lipschitz and rounding
  error bounds on `[-1, 1]^ι`.
* `Cslib.Derandomization.fourierCoeff_multilinearExt_shift_eq_sum_restrictionWeight`,
  `Cslib.Derandomization.fourierL1Level_multilinearExt_shift_le`: random-restriction Fourier
  representation and level-`k` `L₁` damping of fractional steps.
* `Cslib.Derandomization.sum_mul_sqrt_one_sub_abs_polarizingStep_le`,
  `Cslib.Derandomization.sum_piFin_mul_one_sub_abs_polarizingWalk_le`: one-step and `T`-step
  contraction toward `{-1, 1}^ι`.
* `Cslib.Derandomization.abs_sum_piFin_multilinearExt_polarizingWalkFrom_sub_le`,
  `Cslib.Derandomization.fools_polarizingPRG_of_isKWiseSmallBias`,
  `Cslib.Derandomization.fools_polarizingPRG_of_isSmallBias_geometric`,
  `Cslib.Derandomization.fools_polarizingPRG_of_isKWiseIndependent_geometric`: error-telescoping
  PRG fooling theorems from Fourier `L₁` tail bounds.
* `Cslib.Derandomization.exists_polarizingGenerator_secure_of_geometric_L1`: explicit-seed
  deterministic PRG fooling any restriction-closed Boolean class with geometric `L₁` bounds.
* `Cslib.Derandomization.fourierL1Level_decisionTree_le`,
  `Cslib.Derandomization.fools_polarizingPRG_decisionTree`,
  `Cslib.Derandomization.fourierL1Level_circuit_restrict_le`,
  `Cslib.Derandomization.fools_polarizingPRG_circuit`: concrete Fourier `L₁` bounds and
  polarizing PRG fooling theorems for bounded-depth decision trees and Boolean circuits.
-/

public section

namespace Cslib.Derandomization

open Finset Function Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators NNReal

/-! ### : Fractional Boolean functions and multilinear extension -/

section MultilinearExtension

variable {ι : Type*}

/-- Embed a Boolean string into `{-1, 1}^ι ⊆ ℝ^ι` via `signVal` (`false ↦ 1`, `true ↦ -1`). -/
@[expose] def signVec (b : ι → Bool) : ι → ℝ :=
  fun i => signVal (b i)

@[simp] theorem signVec_apply (b : ι → Bool) (i : ι) : signVec b i = signVal (b i) :=
  rfl

/-- Every coordinate of `signVec b` has absolute value `1`. -/
theorem abs_signVec_apply (b : ι → Bool) (i : ι) : |signVec b i| = 1 :=
  abs_signVal (b i)

/-- The product of coordinates of `signVec b` over `S` is the Fourier character `χ_S(b)`. -/
theorem prod_signVec_eq_chi (S : Finset ι) (b : ι → Bool) :
    ∏ i ∈ S, signVec b i = chi ℝ S b :=
  (chi_eq_prod_signVal S b).symm

/-- Deterministically round a fractional vector `x : ι → ℝ` to a Boolean string by taking the
sign of each coordinate (`x i < 0 ↦ true` representing `-1`, `0 ≤ x i ↦ false` representing `1`). -/
@[expose] noncomputable def roundSign (x : ι → ℝ) : ι → Bool :=
  fun i => decide (x i < 0)

/-- The sign of `roundSign x i` is `1` when `0 ≤ x i` and `-1` when `x i < 0`. -/
theorem signVal_roundSign (x : ι → ℝ) (i : ι) :
    signVal (roundSign x i) = if x i < 0 then -1 else 1 := by
  simp only [roundSign]
  by_cases h : x i < 0 <;> simp [h]

/-- On `[-1, 1]`, rounding `x i` to `±1` moves coordinate `i` by `1 - |x i|`. -/
theorem abs_signVal_roundSign_sub {x : ι → ℝ} {i : ι} (hx : |x i| ≤ 1) :
    |signVal (roundSign x i) - x i| = 1 - |x i| := by
  rw [signVal_roundSign]
  have ⟨hlo, hhi⟩ := abs_le.mp hx
  split_ifs with h
  · rw [abs_of_neg h, abs_of_nonpos (by linarith)]
    ring
  · push Not at h
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]

variable [Fintype ι] [DecidableEq ι]

/-- The multilinear extension of `f : (ι → Bool) → ℝ` to `ℝ^ι`, defined by its Fourier expansion
`x ↦ ∑ S, f̂(S) ∏_{i ∈ S} xᵢ`. -/
@[expose] noncomputable def multilinearExt (f : (ι → Bool) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ S, fourierCoeff f S * ∏ i ∈ S, x i

/-- The multilinear extension agrees with `f` on sign vectors `{-1, 1}^ι`. -/
@[simp] theorem multilinearExt_signVec (f : (ι → Bool) → ℝ) (b : ι → Bool) :
    multilinearExt f (signVec b) = f b := by
  simp only [multilinearExt, prod_signVec_eq_chi, sum_fourierCoeff_mul_chi]

/-- At the origin `0 ∈ ℝ^ι`, the multilinear extension evaluates to the uniform expectation
`𝔼 f`. -/
@[simp] theorem multilinearExt_zero (f : (ι → Bool) → ℝ) :
    multilinearExt f 0 = 𝔼 b, f b := by
  rw [multilinearExt, sum_eq_single ∅]
  · simp
  · intro S _ hS
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hS
    rw [prod_eq_zero hi (rfl : (0 : ι → ℝ) i = 0), mul_zero]
  · simp

/-- The multilinear extension of a constant function is constant. -/
@[simp] theorem multilinearExt_const (c : ℝ) (x : ι → ℝ) :
    multilinearExt (fun _ => c) x = c := by
  rw [multilinearExt, sum_eq_single ∅]
  · simp
  · intro S _ hS
    simp [fourierCoeff_const, hS]
  · simp

/-- The multilinear extension is additive in `f`. -/
theorem multilinearExt_add_fun (f g : (ι → Bool) → ℝ) (x : ι → ℝ) :
    multilinearExt (fun b => f b + g b) x = multilinearExt f x + multilinearExt g x := by
  simp only [multilinearExt, fourierCoeff_add, add_mul, sum_add_distrib]

/-- The multilinear extension commutes with subtraction in `f`. -/
theorem multilinearExt_sub_fun (f g : (ι → Bool) → ℝ) (x : ι → ℝ) :
    multilinearExt (fun b => f b - g b) x = multilinearExt f x - multilinearExt g x := by
  simp only [multilinearExt, fourierCoeff_sub, sub_mul, sum_sub_distrib]

/-- The multilinear extension commutes with scalar multiplication in `f`. -/
theorem multilinearExt_const_mul (c : ℝ) (f : (ι → Bool) → ℝ) (x : ι → ℝ) :
    multilinearExt (fun b => c * f b) x = c * multilinearExt f x := by
  simp only [multilinearExt, fourierCoeff_const_mul, mul_assoc, ← mul_sum]

/-- The product weight `∏ i, (1 + signVal (b i) * x i) / 2` on the Boolean cube associated to a
fractional vector `x : ι → ℝ`. When `x ∈ [-1, 1]^ι`, this is the product Bernoulli distribution
whose coordinate `i` has expectation `x i` as a `±1` sign. -/
@[expose] noncomputable def productWeight (x : ι → ℝ) (b : ι → Bool) : ℝ :=
  ∏ i, (1 + signVal (b i) * x i) / 2

omit [DecidableEq ι] in
/-- For `x ∈ [-1, 1]^ι`, every product weight is nonnegative. -/
theorem productWeight_nonneg {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) (b : ι → Bool) :
    0 ≤ productWeight x b := by
  refine prod_nonneg fun i _ => div_nonneg ?_ (by norm_num)
  have ⟨hlo, hhi⟩ := abs_le.mp (hx i)
  cases b i <;> simp only [signVal_false, signVal_true] <;> linarith

/-- The product weights for a character `χ_S` average to the monomial `∏_{i ∈ S} xᵢ`. -/
theorem sum_productWeight_mul_chi (x : ι → ℝ) (S : Finset ι) :
    ∑ b : ι → Bool, productWeight x b * chi ℝ S b = ∏ i ∈ S, x i := by
  have hterm (b : ι → Bool) :
      productWeight x b * chi ℝ S b =
        ∏ i, ((1 + signVal (b i) * x i) / 2 * if i ∈ S then signVal (b i) else 1) := by
    rw [productWeight, chi_eq_prod_univ, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [signVal_eq_neg_one_pow]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i c => (1 + signVal c * x i) / 2 * if i ∈ S then signVal c else 1),
    ← Fintype.prod_ite_mem S]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  split_ifs <;> simp only [signVal_false, signVal_true] <;> ring

/-- The product weights sum to `1` for every `x : ι → ℝ`. -/
theorem sum_productWeight (x : ι → ℝ) :
    ∑ b : ι → Bool, productWeight x b = 1 := by
  simpa only [chi_empty, mul_one, prod_empty] using sum_productWeight_mul_chi x ∅

/-- **Product-distribution representation of the multilinear extension**: for every `f` and every
`x : ι → ℝ`, `multilinearExt f x = ∑ b, productWeight x b * f b`. -/
theorem multilinearExt_eq_sum_productWeight (f : (ι → Bool) → ℝ) (x : ι → ℝ) :
    multilinearExt f x = ∑ b : ι → Bool, productWeight x b * f b := by
  calc multilinearExt f x
      = ∑ S, fourierCoeff f S * ∑ b, productWeight x b * chi ℝ S b := by
        simp only [multilinearExt, sum_productWeight_mul_chi]
    _ = ∑ b, productWeight x b * ∑ S, fourierCoeff f S * chi ℝ S b := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun S _ => by ring
    _ = ∑ b, productWeight x b * f b := by
        simp only [sum_fourierCoeff_mul_chi]

/-- **Bridge to the `{0, 1}`-cube polynomial `BitString.multilinearExtension`**: evaluating
`multilinearExt f` at `x ∈ ℝ^ι` equals evaluating `BitString.multilinearExtension f` at
`i ↦ (1 - x i) / 2`. -/
theorem multilinearExt_eq_eval_multilinearExtension (f : (ι → Bool) → ℝ) (x : ι → ℝ) :
    multilinearExt f x =
      MvPolynomial.eval (fun i => (1 - x i) / 2) (BitString.multilinearExtension f) := by
  rw [multilinearExt_eq_sum_productWeight, eval_multilinearExtension_eq_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [eval_indicatorPoly_apply, productWeight, mul_comm]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  cases b i <;> simp only [signVal_false, signVal_true, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- **Range preservation on `[-1, 1]^ι`**: if `f` takes values in `[a, c]` on the Boolean cube, then
`multilinearExt f x ∈ [a, c]` for every `x ∈ [-1, 1]^ι`. -/
theorem multilinearExt_mem_Icc {f : (ι → Bool) → ℝ} {a c : ℝ} (hf : ∀ b, f b ∈ Set.Icc a c)
    {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) : multilinearExt f x ∈ Set.Icc a c := by
  rw [multilinearExt_eq_sum_productWeight]
  refine ⟨?_, ?_⟩
  · calc a = ∑ b, productWeight x b * a := by rw [← sum_mul, sum_productWeight, one_mul]
      _ ≤ ∑ b, productWeight x b * f b :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hf b).1 (productWeight_nonneg hx b)
  · calc ∑ b, productWeight x b * f b
        ≤ ∑ b, productWeight x b * c :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hf b).2 (productWeight_nonneg hx b)
      _ = c := by rw [← sum_mul, sum_productWeight, one_mul]

/-- Boundedness on `[-1, 1]^ι`: if `|f b| ≤ M` on the cube, then `|multilinearExt f x| ≤ M`
for every `x ∈ [-1, 1]^ι`. -/
theorem abs_multilinearExt_le {f : (ι → Bool) → ℝ} {M : ℝ} (hf : ∀ b, |f b| ≤ M)
    {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) : |multilinearExt f x| ≤ M :=
  abs_le.mpr (multilinearExt_mem_Icc (fun b => abs_le.mp (hf b)) hx)

/-- **Affine interpolation in one coordinate**: `multilinearExt f` is affine in each coordinate
`x i`, interpolating between its values at `1` and `-1`. -/
theorem multilinearExt_update (f : (ι → Bool) → ℝ) (x : ι → ℝ) (i : ι) (t : ℝ) :
    multilinearExt f (Function.update x i t) =
      (1 + t) / 2 * multilinearExt f (Function.update x i 1) +
        (1 - t) / 2 * multilinearExt f (Function.update x i (-1)) := by
  simp only [multilinearExt, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S
  · have hprod (r : ℝ) :
        ∏ j ∈ S, Function.update x i r j = r * ∏ j ∈ S.erase i, x j := by
      rw [← mul_prod_erase S _ hi, Function.update_self]
      congr 1
      exact prod_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
    rw [hprod t, hprod 1, hprod (-1)]
    ring
  · have hprod (r : ℝ) : ∏ j ∈ S, Function.update x i r j = ∏ j ∈ S, x j :=
      prod_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    rw [hprod t, hprod 1, hprod (-1)]
    ring

/-- Changing a single coordinate `i` inside `[-1, 1]` moves `multilinearExt f` by at most
`((c - a) / 2) * |t₁ - t₂|` when `f` takes values in `[a, c]`. -/
theorem abs_multilinearExt_update_sub_le {f : (ι → Bool) → ℝ} {a c : ℝ}
    (hf : ∀ b, f b ∈ Set.Icc a c) {x : ι → ℝ} (hx : ∀ j, |x j| ≤ 1) (i : ι) (t₁ t₂ : ℝ) :
    |multilinearExt f (Function.update x i t₁) - multilinearExt f (Function.update x i t₂)| ≤
      (c - a) / 2 * |t₁ - t₂| := by
  have hdiff :
      multilinearExt f (Function.update x i t₁) - multilinearExt f (Function.update x i t₂) =
        (multilinearExt f (Function.update x i 1) -
          multilinearExt f (Function.update x i (-1))) / 2 * (t₁ - t₂) := by
    rw [multilinearExt_update f x i t₁, multilinearExt_update f x i t₂]
    ring
  have hx1 : ∀ j, |Function.update x i 1 j| ≤ 1 := fun j => by
    by_cases hj : j = i
    · subst hj; simp
    · simpa [hj] using hx j
  have hxm1 : ∀ j, |Function.update x i (-1) j| ≤ 1 := fun j => by
    by_cases hj : j = i
    · subst hj; simp
    · simpa [hj] using hx j
  have h1 := multilinearExt_mem_Icc hf hx1
  have hm1 := multilinearExt_mem_Icc hf hxm1
  have habs :
      |multilinearExt f (Function.update x i 1) - multilinearExt f (Function.update x i (-1))| ≤
        c - a := abs_le.mpr ⟨by linarith [h1.1, hm1.2], by linarith [h1.2, hm1.1]⟩
  rw [hdiff, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right habs (by norm_num)) (abs_nonneg _)

/-- **Coordinatewise `ℓ₁`-Lipschitz bound on `[-1, 1]^ι`**: if `f` takes values in `[a, c]`, then
for `x, y ∈ [-1, 1]^ι`, `|multilinearExt f y - multilinearExt f x| ≤ ((c - a) / 2) ∑ |yᵢ - xᵢ|`. -/
theorem abs_multilinearExt_sub_le {f : (ι → Bool) → ℝ} {a c : ℝ}
    (hf : ∀ b, f b ∈ Set.Icc a c) {x y : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    |multilinearExt f y - multilinearExt f x| ≤ (c - a) / 2 * ∑ i, |y i - x i| := by
  have hstep : ∀ S : Finset ι,
      |multilinearExt f (S.piecewise y x) - multilinearExt f x| ≤
        (c - a) / 2 * ∑ i ∈ S, |y i - x i| := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      have hpw : (insert i S).piecewise y x = Function.update (S.piecewise y x) i (y i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, Finset.piecewise]
      have hpw0 : S.piecewise y x = Function.update (S.piecewise y x) i (x i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [Finset.piecewise, hi]
        · simp [hj]
      have hcube : ∀ j, |S.piecewise y x j| ≤ 1 := fun j => by
        by_cases hj : j ∈ S <;> simp [Finset.piecewise, hj, hx j, hy j]
      have h1 :
          |multilinearExt f ((insert i S).piecewise y x) - multilinearExt f (S.piecewise y x)| ≤
            (c - a) / 2 * |y i - x i| := by
        have hupd := abs_multilinearExt_update_sub_le hf hcube i (y i) (x i)
        rwa [← hpw, ← hpw0] at hupd
      calc |multilinearExt f ((insert i S).piecewise y x) - multilinearExt f x|
          ≤ |multilinearExt f ((insert i S).piecewise y x) - multilinearExt f (S.piecewise y x)| +
              |multilinearExt f (S.piecewise y x) - multilinearExt f x| := abs_sub_le _ _ _
        _ ≤ (c - a) / 2 * |y i - x i| + (c - a) / 2 * ∑ j ∈ S, |y j - x j| := add_le_add h1 ih
        _ = (c - a) / 2 * ∑ j ∈ insert i S, |y j - x j| := by
            rw [sum_insert hi, mul_add]
  simpa only [Finset.piecewise_univ] using hstep univ

/-- **Deterministic rounding error bound on `[-1, 1]^ι`**: rounding `x ∈ [-1, 1]^ι` to
`roundSign x` changes `multilinearExt f` by at most `((c - a) / 2) ∑ (1 - |xᵢ|)`. -/
theorem abs_apply_roundSign_sub_multilinearExt_le {f : (ι → Bool) → ℝ} {a c : ℝ}
    (hf : ∀ b, f b ∈ Set.Icc a c) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    |f (roundSign x) - multilinearExt f x| ≤ (c - a) / 2 * ∑ i, (1 - |x i|) := by
  rw [← multilinearExt_signVec f (roundSign x)]
  refine (abs_multilinearExt_sub_le hf hx (fun i => (abs_signVec_apply _ i).le)).trans_eq ?_
  congr 1
  exact sum_congr rfl fun i _ => abs_signVal_roundSign_sub (hx i)

end MultilinearExtension

/-! ### : Fourier `L₁` level norms and tail bounds -/

section FourierL1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The level-`k` Fourier `L₁` norm `L_{1, k}(f) = ∑_{|S| = k} |f̂(S)|` of a function on the
Boolean cube. -/
@[expose] noncomputable def fourierL1Level (k : ℕ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S with #S = k, |fourierCoeff f S|

/-- The degree-at-least-`k` Fourier `L₁` tail `∑_{|S| ≥ k} |f̂(S)|`. -/
@[expose] noncomputable def fourierL1Tail (k : ℕ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S with k ≤ #S, |fourierCoeff f S|

/-- Every level-`k` Fourier `L₁` norm is nonnegative. -/
theorem fourierL1Level_nonneg (k : ℕ) (f : (ι → Bool) → ℝ) : 0 ≤ fourierL1Level k f :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- Every Fourier `L₁` tail is nonnegative. -/
theorem fourierL1Tail_nonneg (k : ℕ) (f : (ι → Bool) → ℝ) : 0 ≤ fourierL1Tail k f :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- The level-`0` Fourier `L₁` norm is the absolute value of the mean. -/
theorem fourierL1Level_zero (f : (ι → Bool) → ℝ) : fourierL1Level 0 f = |𝔼 x, f x| := by
  have h : (univ.filter fun S : Finset ι => #S = 0) = {∅} := by
    ext S; simp
  rw [fourierL1Level, h, sum_singleton, fourierCoeff_empty]

/-- The level-`k` Fourier `L₁` norm vanishes above the dimension of the cube. -/
theorem fourierL1Level_eq_zero_of_card_lt {k : ℕ} (hk : Fintype.card ι < k)
    (f : (ι → Bool) → ℝ) : fourierL1Level k f = 0 := by
  refine sum_eq_zero fun S hS => ?_
  have := card_le_univ S
  have := (mem_filter.mp hS).2
  omega

/-- The level-`k` Fourier `L₁` norms sum to the total spectral norm `∑ S, |f̂(S)|`. -/
theorem sum_fourierL1Level (f : (ι → Bool) → ℝ) :
    ∑ k ∈ range (Fintype.card ι + 1), fourierL1Level k f = ∑ S, |fourierCoeff f S| := by
  simp only [fourierL1Level]
  exact sum_fiberwise_of_maps_to (g := card)
    (fun S _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ S))) _

/-- The degree-at-least-`k` Fourier `L₁` tail is the sum of the levels from `k` to `|ι|`. -/
theorem fourierL1Tail_eq_sum_fourierL1Level (k : ℕ) (f : (ι → Bool) → ℝ) :
    fourierL1Tail k f = ∑ j ∈ Icc k (Fintype.card ι), fourierL1Level j f := by
  symm
  simp only [fourierL1Level, fourierL1Tail]
  rw [← sum_fiberwise_of_maps_to (g := card) (t := Icc k (Fintype.card ι))
    (fun S hS => mem_Icc.mpr ⟨(mem_filter.mp hS).2, card_le_univ S⟩)]
  refine sum_congr rfl fun j hj => ?_
  rw [filter_filter]
  refine sum_congr (filter_congr fun S _ => ?_) fun _ _ => rfl
  exact ⟨fun h => ⟨h ▸ (mem_Icc.mp hj).1, h⟩, fun h => h.2⟩

/-- The level-`k` Fourier `L₁` norm is bounded by the degree-at-least-`k` tail. -/
theorem fourierL1Level_le_fourierL1Tail (k : ℕ) (f : (ι → Bool) → ℝ) :
    fourierL1Level k f ≤ fourierL1Tail k f :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ hS => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2.ge⟩)
    (fun _ _ _ => abs_nonneg _)

/-- Every level-`k` Fourier `L₁` norm is at most the total spectral norm. -/
theorem fourierL1Level_le_sum_abs (k : ℕ) (f : (ι → Bool) → ℝ) :
    fourierL1Level k f ≤ ∑ S, |fourierCoeff f S| :=
  sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _

/-- Scaling a function scales its level-`k` Fourier `L₁` norm by `|c|`. -/
theorem fourierL1Level_const_mul (c : ℝ) (k : ℕ) (f : (ι → Bool) → ℝ) :
    fourierL1Level k (fun x => c * f x) = |c| * fourierL1Level k f := by
  simp only [fourierL1Level, fourierCoeff_const_mul, abs_mul, ← mul_sum]

/-- For a Boolean function, the positive-level Fourier `L₁` norms of `bitVal` are half those of
`signVal`. -/
theorem fourierL1Level_bitVal_eq_half_signVal {k : ℕ} (hk : 1 ≤ k) (f : (ι → Bool) → Bool) :
    fourierL1Level k (fun x => bitVal ℝ (f x)) =
      fourierL1Level k (fun x => signVal (f x)) / 2 := by
  have hfn : (fun x => bitVal ℝ (f x)) = fun x => (1 / 2 : ℝ) - (1 / 2 : ℝ) * signVal (f x) := by
    funext x
    rw [signVal_eq_one_sub_two_mul_bitVal]
    ring
  rw [fourierL1Level, fourierL1Level, sum_div]
  refine sum_congr rfl fun S hS => ?_
  have hcard : #S = k := (mem_filter.mp hS).2
  have hSne : S ≠ ∅ := nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
  rw [hfn, fourierCoeff_sub, fourierCoeff_const, ite_eq_right hSne, zero_sub, abs_neg,
    fourierCoeff_const_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- **Restriction monotonicity of Fourier `L₁` tails**: fixing any subset of coordinates via a
partial assignment `ρ` cannot increase `fourierL1Tail k`. -/
theorem fourierL1Tail_comp_fill_le (k : ℕ) (f : (ι → Bool) → ℝ) (ρ : PartialAssignment ι) :
    fourierL1Tail k (f ∘ ρ.fill) ≤ fourierL1Tail k f := by
  let z : ι → Bool := fun i => (ρ i).getD false
  have hfill : (f ∘ ρ.fill) = fun x => f (ρ.free.piecewise x z) := by
    funext x
    simp only [Function.comp_apply]
    congr 1
    funext i
    by_cases hi : i ∈ ρ.free
    · rw [Finset.piecewise_eq_of_mem _ _ _ hi,
        PartialAssignment.fill_of_eq_none (by simpa using hi)]
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (by simpa using hi)
      rw [Finset.piecewise_eq_of_notMem _ _ _ hi, PartialAssignment.fill_of_eq_some hb]
      simp [z, hb]
  rw [hfill, fourierL1Tail, fourierL1Tail]
  calc ∑ S with k ≤ #S, |fourierCoeff (fun x => f (ρ.free.piecewise x z)) S|
      ≤ ∑ S with k ≤ #S, ∑ U with U ∩ ρ.free = S, |fourierCoeff f U| := by
        refine sum_le_sum fun S _ => ?_
        rw [fourierCoeff_piecewise]
        refine (abs_sum_le_sum_abs _ _).trans_eq ?_
        exact sum_congr rfl fun U _ => by rw [abs_mul, abs_chi, mul_one]
    _ = ∑ U with k ≤ #(U ∩ ρ.free), |fourierCoeff f U| := by
        have hpush (S : Finset ι) :
            (if k ≤ #S then ∑ U, if U ∩ ρ.free = S then |fourierCoeff f U| else 0 else 0) =
              ∑ U, if k ≤ #S ∧ U ∩ ρ.free = S then |fourierCoeff f U| else 0 := by
          split_ifs with hS
          · exact sum_congr rfl fun U _ => by simp [hS]
          · simp [hS]
        simp only [sum_filter]
        simp_rw [hpush]
        rw [sum_comm]
        refine sum_congr rfl fun U _ => ?_
        split_ifs with hU
        · rw [sum_eq_single (U ∩ ρ.free)]
          · simp [hU]
          · intro S _ hne; simp [hne.symm]
          · simp
        · refine sum_eq_zero fun S _ => ?_
          split_ifs with hS
          · exact absurd (hS.2 ▸ hS.1) hU
          · rfl
    _ ≤ ∑ U with k ≤ #U, |fourierCoeff f U| :=
        sum_le_sum_of_subset_of_nonneg
          (fun U hU => mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp hU).2.trans (card_le_card inter_subset_left)⟩)
          (fun _ _ _ => abs_nonneg _)

/-- In particular, every level-`k` Fourier `L₁` norm of a restriction is bounded by the
degree-at-least-`k` tail of `f`. -/
theorem fourierL1Level_comp_fill_le_tail (k : ℕ) (f : (ι → Bool) → ℝ) (ρ : PartialAssignment ι) :
    fourierL1Level k (f ∘ ρ.fill) ≤ fourierL1Tail k f :=
  (fourierL1Level_le_fourierL1Tail k _).trans (fourierL1Tail_comp_fill_le k f ρ)

/-- The geometric tail bound `∑ j ∈ Ioc k n, r ^ j ≤ r ^ (k + 1) / (1 - r)` for `0 ≤ r < 1`. -/
theorem sum_Ioc_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k n : ℕ) :
    ∑ j ∈ Ioc k n, r ^ j ≤ r ^ (k + 1) / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rcases le_or_gt n k with hnk | hkn
  · rw [Ioc_eq_empty (not_lt.mpr hnk), sum_empty]
    exact div_nonneg (pow_nonneg hr0 _) h1r.le
  · have hsum : ∀ m, k ≤ m → (1 - r) * ∑ j ∈ Ioc k m, r ^ j = r ^ (k + 1) - r ^ (m + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIoc : Ioc k (m + 1) = insert (m + 1) (Ioc k m) := by
          ext j; simp only [mem_Ioc, mem_insert]; omega
        rw [hIoc, sum_insert (by simp), mul_add, ih, pow_succ]
        ring
    rw [le_div_iff₀ h1r, mul_comm, hsum n hkn.le]
    have hpow : 0 ≤ r ^ (n + 1) := pow_nonneg hr0 _
    linarith

/-- The geometric prefix bound `∑ j ∈ Icc 1 k, r ^ j ≤ r / (1 - r)` for `0 ≤ r < 1`. -/
theorem sum_Icc_one_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ j ∈ Icc 1 k, r ^ j ≤ r / (1 - r) := by
  have hEq : Icc 1 k = Ioc 0 k := by ext j; simp; omega
  rw [hEq]
  simpa only [zero_add, pow_one] using sum_Ioc_pow_le hr0 hr1 0 k

end FourierL1

/-! ### : Fractional shifts, multilinear derivatives, and random restrictions -/

section FractionalShift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The multilinear partial derivative `∂_S f̃(u) = ∑_{T ⊇ S} f̂(T) ∏_{i ∈ T \ S} uᵢ` of the
multilinear extension of `f` at `u : ι → ℝ`. -/
noncomputable def multilinearDeriv (f : (ι → Bool) → ℝ) (S : Finset ι) (u : ι → ℝ) : ℝ :=
  ∑ T with S ⊆ T, fourierCoeff f T * ∏ i ∈ T \ S, u i

/-- At `S = ∅`, the multilinear partial derivative is `multilinearExt f u`. -/
@[simp] theorem multilinearDeriv_empty (f : (ι → Bool) → ℝ) (u : ι → ℝ) :
    multilinearDeriv f ∅ u = multilinearExt f u := by
  simp [multilinearDeriv, multilinearExt]

/-- **Exact multilinear Taylor expansion**: shifting `u` by `δ` expands `multilinearExt f (u + δ)`
as `∑ S, multilinearDeriv f S u * ∏_{i ∈ S} δᵢ`. -/
theorem multilinearExt_add (f : (ι → Bool) → ℝ) (u δ : ι → ℝ) :
    multilinearExt f (fun i => u i + δ i) =
      ∑ S, multilinearDeriv f S u * ∏ i ∈ S, δ i := by
  have hexpand (T : Finset ι) :
      ∏ i ∈ T, (u i + δ i) = ∑ S ∈ T.powerset, (∏ i ∈ T \ S, u i) * (∏ i ∈ S, δ i) := by
    have hswap : ∏ i ∈ T, (u i + δ i) = ∏ i ∈ T, (δ i + u i) :=
      prod_congr rfl fun i _ => add_comm _ _
    rw [hswap, prod_add]
    refine sum_congr rfl fun S _ => mul_comm _ _
  calc multilinearExt f (fun i => u i + δ i)
      = ∑ T : Finset ι, ∑ S ∈ T.powerset,
          fourierCoeff f T * ((∏ i ∈ T \ S, u i) * ∏ i ∈ S, δ i) := by
        simp only [multilinearExt, hexpand, mul_sum]
    _ = ∑ T : Finset ι, ∑ S : Finset ι,
          if S ⊆ T then fourierCoeff f T * (∏ i ∈ T \ S, u i) * ∏ i ∈ S, δ i else 0 := by
        refine sum_congr rfl fun T _ => ?_
        have hpow : T.powerset = univ.filter (fun S : Finset ι => S ⊆ T) := by
          ext S; simp
        rw [hpow, sum_filter]
        refine sum_congr rfl fun S _ => ?_
        split_ifs <;> ring
    _ = ∑ S : Finset ι, ∑ T : Finset ι,
          if S ⊆ T then fourierCoeff f T * (∏ i ∈ T \ S, u i) * ∏ i ∈ S, δ i else 0 :=
        sum_comm
    _ = ∑ S : Finset ι, multilinearDeriv f S u * ∏ i ∈ S, δ i := by
        refine sum_congr rfl fun S _ => ?_
        rw [multilinearDeriv, sum_mul, sum_filter]

/-- **Fourier coefficients of an affine-shifted fractional function**: the Fourier coefficient on
`S` of `b ↦ multilinearExt f (u + v ⊙ signVec b)` is `multilinearDeriv f S u * ∏_{i ∈ S} vᵢ`. -/
theorem fourierCoeff_multilinearExt_shift (f : (ι → Bool) → ℝ) (u v : ι → ℝ) (S : Finset ι) :
    fourierCoeff (fun b => multilinearExt f (fun i => u i + v i * signVal (b i))) S =
      multilinearDeriv f S u * ∏ i ∈ S, v i := by
  have hfn :
      (fun b : ι → Bool => multilinearExt f (fun i => u i + v i * signVal (b i))) =
        fun b => ∑ T, (multilinearDeriv f T u * ∏ i ∈ T, v i) * chi ℝ T b := by
    funext b
    rw [multilinearExt_add]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_mul_distrib, ← chi_eq_prod_signVal, mul_assoc]
  rw [hfn, fourierCoeff_sum_mul_chi]

/-- **Exact expectation preservation under uniform steps**: averaging `multilinearExt f` over a
uniformly random sign vector `b` scaled by `v` leaves `multilinearExt f u` unchanged. -/
theorem expect_multilinearExt_shift (f : (ι → Bool) → ℝ) (u v : ι → ℝ) :
    𝔼 b : ι → Bool, multilinearExt f (fun i => u i + v i * signVal (b i)) =
      multilinearExt f u := by
  rw [← fourierCoeff_empty, fourierCoeff_multilinearExt_shift, multilinearDeriv_empty, prod_empty,
    mul_one]

/-- Scaling the step envelope `w` by `p` multiplies the Fourier coefficient on `S` of the shifted
fractional function by `p ^ #S`. -/
theorem fourierCoeff_multilinearExt_shift_smul (f : (ι → Bool) → ℝ) (u w : ι → ℝ) (p : ℝ)
    (S : Finset ι) :
    fourierCoeff (fun b => multilinearExt f (fun i => u i + p * w i * signVal (b i))) S =
      p ^ #S * fourierCoeff (fun b => multilinearExt f (fun i => u i + w i * signVal (b i))) S := by
  rw [fourierCoeff_multilinearExt_shift, fourierCoeff_multilinearExt_shift,
    prod_mul_distrib, prod_const]
  ring

/-- The product weight on partial assignments `ρ : PartialAssignment ι` representing a fractional
shift `u + w ⊙ signVec b`: coordinate `i` stays free with weight `w i`, is fixed to `false` (`+1`)
with weight `(1 + u i - w i) / 2`, and is fixed to `true` (`-1`) with weight
`(1 - u i - w i) / 2`. -/
@[expose] noncomputable def restrictionWeight (u w : ι → ℝ) (ρ : PartialAssignment ι) : ℝ :=
  ∏ i, match ρ i with
    | none => w i
    | some false => (1 + u i - w i) / 2
    | some true => (1 - u i - w i) / 2

omit [DecidableEq ι] in
/-- When `0 ≤ w i` and `|u i| + w i ≤ 1` for every coordinate `i`, every `restrictionWeight` is
nonnegative. -/
theorem restrictionWeight_nonneg {u w : ι → ℝ} (huw : ∀ i, 0 ≤ w i ∧ |u i| + w i ≤ 1)
    (ρ : PartialAssignment ι) : 0 ≤ restrictionWeight u w ρ := by
  refine prod_nonneg fun i _ => ?_
  have ⟨hw, hsum⟩ := huw i
  have ⟨hlo, hhi⟩ := abs_le.mp (show |u i| ≤ 1 - w i by linarith)
  cases ρ i with
  | none => exact hw
  | some c => cases c <;> dsimp only <;> linarith

/-- Averaging `χ_T(ρ.fill b)` over `restrictionWeight u w` yields
`∏_{i ∈ T} (uᵢ + wᵢ signVal bᵢ)`. -/
theorem sum_restrictionWeight_mul_chi_fill (u w : ι → ℝ) (T : Finset ι) (b : ι → Bool) :
    ∑ ρ : PartialAssignment ι, restrictionWeight u w ρ * chi ℝ T (ρ.fill b) =
      ∏ i ∈ T, (u i + w i * signVal (b i)) := by
  let term : ι → Option Bool → ℝ := fun i o =>
    (match o with
      | none => w i
      | some false => (1 + u i - w i) / 2
      | some true => (1 - u i - w i) / 2) *
    if i ∈ T then signVal (o.getD (b i)) else 1
  have hterm (ρ : PartialAssignment ι) :
      restrictionWeight u w ρ * chi ℝ T (ρ.fill b) = ∏ i, term i (ρ i) := by
    rw [restrictionWeight, chi_eq_prod_univ, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [term, PartialAssignment.fill]
    split_ifs <;> simp [signVal_eq_neg_one_pow]
  simp_rw [hterm]
  rw [← Fintype.prod_sum term, ← Fintype.prod_ite_mem T]
  refine prod_congr rfl fun i _ => ?_
  simp only [term]
  rw [Fintype.sum_option, Fintype.sum_bool]
  split_ifs <;> simp only [Option.getD_none, Option.getD_some, signVal_false, signVal_true] <;> ring

/-- The restriction weights sum to `1`. -/
theorem sum_restrictionWeight (u w : ι → ℝ) :
    ∑ ρ : PartialAssignment ι, restrictionWeight u w ρ = 1 := by
  simpa only [chi_empty, mul_one, prod_empty] using
    sum_restrictionWeight_mul_chi_fill u w ∅ (fun _ => false)

/-- **Random-restriction decomposition of fractional shifts**:
`multilinearExt f (u + w ⊙ signVec b)` equals the average of the restricted functions `f (ρ.fill b)`
weighted by `restrictionWeight u w`. -/
theorem multilinearExt_shift_eq_sum_restrictionWeight (f : (ι → Bool) → ℝ) (u w : ι → ℝ)
    (b : ι → Bool) :
    multilinearExt f (fun i => u i + w i * signVal (b i)) =
      ∑ ρ : PartialAssignment ι, restrictionWeight u w ρ * f (ρ.fill b) := by
  calc multilinearExt f (fun i => u i + w i * signVal (b i))
      = ∑ T, fourierCoeff f T *
          ∑ ρ : PartialAssignment ι, restrictionWeight u w ρ * chi ℝ T (ρ.fill b) := by
        simp only [multilinearExt, sum_restrictionWeight_mul_chi_fill]
    _ = ∑ ρ : PartialAssignment ι, restrictionWeight u w ρ *
          ∑ T, fourierCoeff f T * chi ℝ T (ρ.fill b) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun ρ _ => sum_congr rfl fun T _ => by ring
    _ = ∑ ρ : PartialAssignment ι, restrictionWeight u w ρ * f (ρ.fill b) := by
        simp only [sum_fourierCoeff_mul_chi]

/-- **Damped Fourier coefficients via random restrictions**: the Fourier coefficient on `S` of the
`p`-scaled shifted fractional function is `p ^ |S|` times the `restrictionWeight`-average of the
Fourier coefficients of `f ∘ ρ.fill` on `S`. -/
theorem fourierCoeff_multilinearExt_shift_eq_sum_restrictionWeight (f : (ι → Bool) → ℝ)
    (u w : ι → ℝ) (p : ℝ) (S : Finset ι) :
    fourierCoeff (fun b => multilinearExt f (fun i => u i + p * w i * signVal (b i))) S =
      p ^ #S * ∑ ρ : PartialAssignment ι,
        restrictionWeight u w ρ * fourierCoeff (f ∘ ρ.fill) S := by
  rw [fourierCoeff_multilinearExt_shift_smul]
  congr 1
  have hfn :
      (fun b => multilinearExt f (fun i => u i + w i * signVal (b i))) =
        fun b => ∑ ρ : PartialAssignment ι, restrictionWeight u w ρ * (f ∘ ρ.fill) b :=
    funext fun b => multilinearExt_shift_eq_sum_restrictionWeight f u w b
  rw [hfn, fourierCoeff_sum_mul]

/-- **Level-`k` Fourier `L₁` damping under a fractional step**: for `0 ≤ p` and valid envelope
`0 ≤ w i`, `|u i| + w i ≤ 1`, the level-`k` Fourier `L₁` norm of the shifted fractional function is
at most `p ^ k` times the average level-`k` `L₁` norm of the restrictions `f ∘ ρ.fill`. -/
theorem fourierL1Level_multilinearExt_shift_le (f : (ι → Bool) → ℝ) {u w : ι → ℝ}
    (huw : ∀ i, 0 ≤ w i ∧ |u i| + w i ≤ 1) {p : ℝ} (hp : 0 ≤ p) (k : ℕ) :
    fourierL1Level k (fun b => multilinearExt f (fun i => u i + p * w i * signVal (b i))) ≤
      p ^ k * ∑ ρ : PartialAssignment ι,
        restrictionWeight u w ρ * fourierL1Level k (f ∘ ρ.fill) := by
  rw [fourierL1Level]
  calc ∑ S with #S = k,
        |fourierCoeff (fun b => multilinearExt f (fun i => u i + p * w i * signVal (b i))) S|
      = ∑ S with #S = k,
          p ^ k * |∑ ρ : PartialAssignment ι,
            restrictionWeight u w ρ * fourierCoeff (f ∘ ρ.fill) S| := by
        refine sum_congr rfl fun S hS => ?_
        rw [fourierCoeff_multilinearExt_shift_eq_sum_restrictionWeight, (mem_filter.mp hS).2,
          abs_mul, abs_of_nonneg (pow_nonneg hp k)]
    _ ≤ ∑ S with #S = k,
          p ^ k * ∑ ρ : PartialAssignment ι,
            restrictionWeight u w ρ * |fourierCoeff (f ∘ ρ.fill) S| := by
        refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp k)
        refine (abs_sum_le_sum_abs _ _).trans_eq ?_
        exact sum_congr rfl fun ρ _ => by
          rw [abs_mul, abs_of_nonneg (restrictionWeight_nonneg huw ρ)]
    _ = p ^ k * ∑ ρ : PartialAssignment ι,
          restrictionWeight u w ρ * fourierL1Level k (f ∘ ρ.fill) := by
        rw [← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl fun ρ _ => by rw [fourierL1Level, mul_sum]

/-- Uniform level-`k` `L₁` damping: if every restriction `f ∘ ρ.fill` has level-`k` `L₁` norm at
most `B`, then the `p`-scaled shifted fractional function has level-`k` `L₁` norm at most
`p ^ k * B`. -/
theorem fourierL1Level_multilinearExt_shift_le_of_bound (f : (ι → Bool) → ℝ) {u w : ι → ℝ}
    (huw : ∀ i, 0 ≤ w i ∧ |u i| + w i ≤ 1) {p : ℝ} (hp : 0 ≤ p) {k : ℕ} {B : ℝ}
    (hB : ∀ ρ : PartialAssignment ι, fourierL1Level k (f ∘ ρ.fill) ≤ B) :
    fourierL1Level k (fun b => multilinearExt f (fun i => u i + p * w i * signVal (b i))) ≤
      p ^ k * B := by
  refine (fourierL1Level_multilinearExt_shift_le f huw hp k).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp k)
  calc ∑ ρ : PartialAssignment ι, restrictionWeight u w ρ * fourierL1Level k (f ∘ ρ.fill)
      ≤ ∑ ρ : PartialAssignment ι, restrictionWeight u w ρ * B :=
        sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (hB ρ) (restrictionWeight_nonneg huw ρ)
    _ = B := by rw [← sum_mul, sum_restrictionWeight, one_mul]

end FractionalShift

/-! ### : One-step fractional pseudorandomness error bounds -/

section OneStepError

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact one-step fractional expectation error**: for any step distribution `D` on the cube,
the expectation shift of `multilinearExt f` under a step `u + (p w) ⊙ signVec b` is the sum over
nonempty sets `S` of the shifted Fourier coefficient times `bias D S`. -/
theorem sum_mul_multilinearExt_shift_sub (f : (ι → Bool) → ℝ) (u w : ι → ℝ) (p : ℝ)
    (D : PMF (ι → Bool)) :
    (∑ b, (D b).toReal * multilinearExt f (fun i => u i + p * w i * signVal (b i))) -
      multilinearExt f u =
      ∑ S with S.Nonempty,
        fourierCoeff (fun b => multilinearExt f (fun i => u i + p * w i * signVal (b i))) S *
          bias D S := by
  let g : (ι → Bool) → ℝ := fun b => multilinearExt f (fun i => u i + p * w i * signVal (b i))
  change (∑ b, (D b).toReal * g b) - multilinearExt f u =
    ∑ S with S.Nonempty, fourierCoeff g S * bias D S
  rw [sum_mul_eq_sum_fourierCoeff_mul_bias]
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Finset ι)) Finset.Nonempty
    (fun S => fourierCoeff g S * bias D S)
  have hempty : ∑ S with ¬ S.Nonempty, fourierCoeff g S * bias D S = multilinearExt f u := by
    rw [sum_eq_single_of_mem ∅ (by simp)]
    · rw [bias_empty, mul_one, fourierCoeff_empty]
      exact expect_multilinearExt_shift f u (fun i => p * w i)
    · intro S hS hne
      exact absurd (not_nonempty_iff_eq_empty.mp (mem_filter.mp hS).2) hne
  linarith

/-- **One-step error bound for `k`-wise `δ`-biased steps**: if every restriction `f ∘ ρ.fill` has
level-`j` `L₁` norm at most `B j` (`1 ≤ j`), and `D` is `k`-wise `δ`-biased (`0 ≤ δ`), then one
`p`-scaled step shifts the expectation of `multilinearExt f` by at most
`δ ∑_{j=1}^k p^j B j + ∑_{j=k+1}^{|ι|} p^j B j`. -/
theorem abs_sum_mul_multilinearExt_shift_sub_le_of_isKWiseSmallBias (f : (ι → Bool) → ℝ)
    {u w : ι → ℝ} (huw : ∀ i, 0 ≤ w i ∧ |u i| + w i ≤ 1) {p : ℝ} (hp : 0 ≤ p)
    {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {D : PMF (ι → Bool)} (hD : IsKWiseSmallBias k δ D)
    {B : ℕ → ℝ} (hB : ∀ j, 1 ≤ j → ∀ ρ : PartialAssignment ι, fourierL1Level j (f ∘ ρ.fill) ≤ B j) :
    |(∑ b, (D b).toReal * multilinearExt f (fun i => u i + p * w i * signVal (b i))) -
      multilinearExt f u| ≤
      δ * (∑ j ∈ Icc 1 k, p ^ j * B j) + ∑ j ∈ Ioc k (Fintype.card ι), p ^ j * B j := by
  let g : (ι → Bool) → ℝ := fun b => multilinearExt f (fun i => u i + p * w i * signVal (b i))
  have hB0 (j : ℕ) (hj : 1 ≤ j) : 0 ≤ B j :=
    (fourierL1Level_nonneg j (f ∘ PartialAssignment.empty.fill)).trans (hB j hj _)
  have hL (j : ℕ) (hj : 1 ≤ j) : fourierL1Level j g ≤ p ^ j * B j :=
    fourierL1Level_multilinearExt_shift_le_of_bound f huw hp (hB j hj)
  rw [sum_mul_multilinearExt_shift_sub]
  change |∑ S with S.Nonempty, fourierCoeff g S * bias D S| ≤ _
  have htri : |∑ S with S.Nonempty, fourierCoeff g S * bias D S| ≤
      ∑ S with S.Nonempty, |fourierCoeff g S| * |bias D S| :=
    (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun S _ => abs_mul _ _)
  have hsplit :
      ∑ S with S.Nonempty, |fourierCoeff g S| * |bias D S| =
        (∑ S with S.Nonempty ∧ #S ≤ k, |fourierCoeff g S| * |bias D S|) +
          ∑ S with k < #S, |fourierCoeff g S| * |bias D S| := by
    rw [← sum_filter_add_sum_filter_not (univ.filter fun S : Finset ι => S.Nonempty)
      (fun S => #S ≤ k)]
    refine congrArg₂ (· + ·) (sum_congr (by ext S; simp) fun _ _ => rfl)
      (sum_congr ?_ fun _ _ => rfl)
    ext S
    simp only [mem_filter, mem_univ, true_and, not_le]
    exact ⟨fun h => h.2, fun h => ⟨card_pos.mp (by omega), h⟩⟩
  have hlow :
      ∑ S with S.Nonempty ∧ #S ≤ k, |fourierCoeff g S| * |bias D S| ≤
        δ * ∑ j ∈ Icc 1 k, p ^ j * B j := by
    calc ∑ S with S.Nonempty ∧ #S ≤ k, |fourierCoeff g S| * |bias D S|
        ≤ ∑ S with S.Nonempty ∧ #S ≤ k, δ * |fourierCoeff g S| := by
          refine sum_le_sum fun S hS => ?_
          rw [mul_comm δ]
          exact mul_le_mul_of_nonneg_left
            (hD S (mem_filter.mp hS).2.1 (mem_filter.mp hS).2.2) (abs_nonneg _)
      _ = δ * ∑ S with S.Nonempty ∧ #S ≤ k, |fourierCoeff g S| := (mul_sum _ _ _).symm
      _ ≤ δ * ∑ j ∈ Icc 1 k, fourierL1Level j g := by
          refine mul_le_mul_of_nonneg_left ?_ hδ
          rw [← sum_fiberwise_of_maps_to (g := card) (t := Icc 1 k) (fun S hS =>
            mem_Icc.mpr ⟨card_pos.mpr (mem_filter.mp hS).2.1, (mem_filter.mp hS).2.2⟩)]
          refine sum_le_sum fun j hj => ?_
          rw [fourierL1Level, filter_filter]
          exact sum_le_sum_of_subset_of_nonneg
            (fun S hS => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2.2⟩)
            (fun _ _ _ => abs_nonneg _)
      _ ≤ δ * ∑ j ∈ Icc 1 k, p ^ j * B j :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => hL j (mem_Icc.mp hj).1) hδ
  have hhigh :
      ∑ S with k < #S, |fourierCoeff g S| * |bias D S| ≤
        ∑ j ∈ Ioc k (Fintype.card ι), p ^ j * B j := by
    calc ∑ S with k < #S, |fourierCoeff g S| * |bias D S|
        ≤ ∑ S with k < #S, |fourierCoeff g S| := by
          refine sum_le_sum fun S _ => ?_
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_bias_le_one D S) (abs_nonneg _)
      _ = ∑ j ∈ Ioc k (Fintype.card ι), fourierL1Level j g := by
          rw [← sum_fiberwise_of_maps_to (g := card) (t := Ioc k (Fintype.card ι)) (fun S hS =>
            mem_Ioc.mpr ⟨(mem_filter.mp hS).2, card_le_univ S⟩)]
          refine sum_congr rfl fun j hj => ?_
          rw [fourierL1Level, filter_filter]
          refine sum_congr (filter_congr fun S _ => ?_) fun _ _ => rfl
          exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_Ioc.mp hj).1, h⟩⟩
      _ ≤ ∑ j ∈ Ioc k (Fintype.card ι), p ^ j * B j :=
          sum_le_sum fun j hj => hL j (by have := (mem_Ioc.mp hj).1; omega)
  exact htri.trans (hsplit ▸ add_le_add hlow hhigh)

/-- **One-step error bound for `δ`-biased steps** (`IsSmallBias δ D`): the high-degree tail
vanishes completely when `k = |ι|`. -/
theorem abs_sum_mul_multilinearExt_shift_sub_le_of_isSmallBias (f : (ι → Bool) → ℝ)
    {u w : ι → ℝ} (huw : ∀ i, 0 ≤ w i ∧ |u i| + w i ≤ 1) {p : ℝ} (hp : 0 ≤ p)
    {δ : ℝ} (hδ : 0 ≤ δ) {D : PMF (ι → Bool)} (hD : IsSmallBias δ D)
    {B : ℕ → ℝ} (hB : ∀ j, 1 ≤ j → ∀ ρ : PartialAssignment ι, fourierL1Level j (f ∘ ρ.fill) ≤ B j) :
    |(∑ b, (D b).toReal * multilinearExt f (fun i => u i + p * w i * signVal (b i))) -
      multilinearExt f u| ≤ δ * ∑ j ∈ Icc 1 (Fintype.card ι), p ^ j * B j := by
  have h := abs_sum_mul_multilinearExt_shift_sub_le_of_isKWiseSmallBias f huw hp hδ
    (hD.isKWiseSmallBias (Fintype.card ι)) hB
  simpa only [Ioc_self, sum_empty, add_zero] using h

/-- **One-step error bound for `k`-wise independent steps** (`IsKWiseIndependent k D`): all levels
`1 ≤ j ≤ k` cancel completely. -/
theorem abs_sum_mul_multilinearExt_shift_sub_le_of_isKWiseIndependent (f : (ι → Bool) → ℝ)
    {u w : ι → ℝ} (huw : ∀ i, 0 ≤ w i ∧ |u i| + w i ≤ 1) {p : ℝ} (hp : 0 ≤ p)
    {k : ℕ} {D : PMF (ι → Bool)} (hD : IsKWiseIndependent k D)
    {B : ℕ → ℝ} (hB : ∀ j, 1 ≤ j → ∀ ρ : PartialAssignment ι, fourierL1Level j (f ∘ ρ.fill) ≤ B j) :
    |(∑ b, (D b).toReal * multilinearExt f (fun i => u i + p * w i * signVal (b i))) -
      multilinearExt f u| ≤ ∑ j ∈ Ioc k (Fintype.card ι), p ^ j * B j := by
  have h := abs_sum_mul_multilinearExt_shift_sub_le_of_isKWiseSmallBias f huw hp le_rfl hD hB
  simpa only [zero_mul, zero_add] using h

end OneStepError

/-! ### : Polarizing random walks and boundary contraction -/

section PolarizingWalk

variable {ι : Type*}

/-- One step of the polarizing random walk with step parameter `p`: move each coordinate `x i`
by `p * (1 - |x i|) * signVal (y i)`. Boundary coordinates `|x i| = 1` are fixed points. -/
@[expose] def polarizingStep (p : ℝ) (x : ι → ℝ) (y : ι → Bool) : ι → ℝ :=
  fun i => x i + p * (1 - |x i|) * signVal (y i)

@[simp] theorem polarizingStep_apply (p : ℝ) (x : ι → ℝ) (y : ι → Bool) (i : ι) :
    polarizingStep p x y i = x i + p * (1 - |x i|) * signVal (y i) :=
  rfl

/-- A polarizing step preserves the solid cube `[-1, 1]^ι` whenever `0 ≤ p ≤ 1`. -/
theorem abs_polarizingStep_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) (y : ι → Bool) (i : ι) :
    |polarizingStep p x y i| ≤ 1 := by
  have h1 : 0 ≤ 1 - |x i| := sub_nonneg.mpr (hx i)
  calc |x i + p * (1 - |x i|) * signVal (y i)|
      ≤ |x i| + |p * (1 - |x i|) * signVal (y i)| := abs_add_le _ _
    _ = |x i| + p * (1 - |x i|) := by
        rw [abs_mul, abs_mul, abs_signVal, mul_one, abs_of_nonneg hp0, abs_of_nonneg h1]
    _ ≤ |x i| + 1 * (1 - |x i|) := by nlinarith
    _ = 1 := by ring

/-- Boundary coordinates `|x i| = 1` are absorbing under `polarizingStep`. -/
theorem polarizingStep_of_abs_eq_one (p : ℝ) {x : ι → ℝ} {i : ι} (hi : |x i| = 1)
    (y : ι → Bool) : polarizingStep p x y i = x i := by
  simp [polarizingStep, hi]

/-- The step envelope `w i = 1 - |x i|` satisfies `0 ≤ w i` and `|x i| + w i ≤ 1` for
`x ∈ [-1, 1]^ι`. -/
theorem polarizingEnvelope_valid {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) (i : ι) :
    0 ≤ 1 - |x i| ∧ |x i| + (1 - |x i|) ≤ 1 :=
  ⟨sub_nonneg.mpr (hx i), by linarith⟩

/-- One-dimensional distance-to-boundary update for a step toward the nearer endpoint. -/
private theorem one_sub_abs_step_toward {p a : ℝ} (hp0 : 0 ≤ p)
    (ha : |a| ≤ 1) :
    (0 ≤ a → 1 - |a + p * (1 - |a|) * signVal false| = (1 - p) * (1 - |a|)) ∧
      (a ≤ 0 → 1 - |a + p * (1 - |a|) * signVal true| = (1 - p) * (1 - |a|)) := by
  have ⟨hlo, hhi⟩ := abs_le.mp ha
  constructor
  · intro ha0
    rw [signVal_false, mul_one, abs_of_nonneg ha0,
      abs_of_nonneg (by nlinarith : 0 ≤ a + p * (1 - a))]
    ring
  · intro ha0
    rw [signVal_true, mul_neg_one, abs_of_nonpos ha0,
      abs_of_nonpos (by nlinarith : a + -(p * (1 - -a)) ≤ 0)]
    ring

/-- One-dimensional distance-to-boundary update for a step away from the nearer endpoint
(which may cross `0`, making `1 - |x'|` even smaller). -/
private theorem one_sub_abs_step_away {p a : ℝ} (ha : |a| ≤ 1) :
    (0 ≤ a → 1 - |a + p * (1 - |a|) * signVal true| ≤ (1 + p) * (1 - |a|)) ∧
      (a ≤ 0 → 1 - |a + p * (1 - |a|) * signVal false| ≤ (1 + p) * (1 - |a|)) := by
  have ⟨hlo, hhi⟩ := abs_le.mp ha
  constructor
  · intro ha0
    rw [signVal_true, mul_neg_one, abs_of_nonneg ha0]
    have hge : a - p * (1 - a) ≤ |a + -(p * (1 - a))| := by
      simpa only [sub_eq_add_neg] using le_abs_self (a + -(p * (1 - a)))
    linarith
  · intro ha0
    rw [signVal_false, mul_one, abs_of_nonpos ha0]
    have hge : -(a + p * (1 + a)) ≤ |a + p * (1 - -a)| := by
      simpa only [sub_neg_eq_add] using neg_le_abs (a + p * (1 + a))
    linarith

/-- Elementary square-root contraction: `(√(1 - p) + √(1 + p)) / 2 ≤ 1 - p² / 8` for `0 ≤ p ≤ 1`. -/
private theorem sqrt_one_sub_add_sqrt_one_add_div_two_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Real.sqrt (1 - p) + Real.sqrt (1 + p)) / 2 ≤ 1 - p ^ 2 / 8 := by
  have h1p : 0 ≤ 1 - p := by linarith
  have h1p' : 0 ≤ 1 + p := by linarith
  have hprod : Real.sqrt (1 - p) * Real.sqrt (1 + p) ≤ 1 - p ^ 2 / 2 := by
    rw [← Real.sqrt_mul h1p]
    refine Real.sqrt_le_iff.mpr ⟨by nlinarith, ?_⟩
    nlinarith [sq_nonneg (p ^ 2)]
  have hsq : ((Real.sqrt (1 - p) + Real.sqrt (1 + p)) / 2) ^ 2 ≤ (1 - p ^ 2 / 8) ^ 2 := by
    have hL : ((Real.sqrt (1 - p) + Real.sqrt (1 + p)) / 2) ^ 2 =
        (Real.sqrt (1 - p) ^ 2 + Real.sqrt (1 + p) ^ 2 +
          2 * (Real.sqrt (1 - p) * Real.sqrt (1 + p))) / 4 := by ring
    rw [hL, Real.sq_sqrt h1p, Real.sq_sqrt h1p']
    nlinarith [sq_nonneg (p ^ 2)]
  have hnn : 0 ≤ (Real.sqrt (1 - p) + Real.sqrt (1 + p)) / 2 := by positivity
  have hrhs : 0 ≤ 1 - p ^ 2 / 8 := by nlinarith
  nlinarith

/-- Elementary square-root gap: `(√(1 + p) - √(1 - p)) / 2 ≤ p` for `0 ≤ p ≤ 1`. -/
private theorem sqrt_one_add_sub_sqrt_one_sub_div_two_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Real.sqrt (1 + p) - Real.sqrt (1 - p)) / 2 ≤ p := by
  have h1p : 0 ≤ 1 - p := by linarith
  have h1p' : 0 ≤ 1 + p := by linarith
  have hge1 : (1 : ℝ) ≤ Real.sqrt (1 + p) + Real.sqrt (1 - p) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + p) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + p) := Real.sqrt_le_sqrt (by linarith)
    linarith [Real.sqrt_nonneg (1 - p)]
  have hdiff : (Real.sqrt (1 + p) - Real.sqrt (1 - p)) *
      (Real.sqrt (1 + p) + Real.sqrt (1 - p)) = 2 * p := by
    have := Real.sq_sqrt h1p'
    have := Real.sq_sqrt h1p
    nlinarith
  nlinarith

/-- Nonnegativity of `√(1 + p) - √(1 - p)` for `0 ≤ p`. -/
private theorem sqrt_one_sub_le_sqrt_one_add {p : ℝ} (hp0 : 0 ≤ p) :
    Real.sqrt (1 - p) ≤ Real.sqrt (1 + p) :=
  Real.sqrt_le_sqrt (by linarith)

/-- **One-step boundary contraction of the square-root potential**: under any distribution `D` whose
singleton bias at `i` satisfies `|bias D {i}| ≤ δ`, one `p`-step contracts `√(1 - |xᵢ|)` by a
factor at most `1 - p² / 8 + p δ`. -/
theorem sum_mul_sqrt_one_sub_abs_polarizingStep_le [Fintype ι] [DecidableEq ι]
    {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {x : ι → ℝ} (hx : ∀ j, |x j| ≤ 1)
    {D : PMF (ι → Bool)} (i : ι) (hbias : |bias D {i}| ≤ δ) :
    ∑ y, (D y).toReal * Real.sqrt (1 - |polarizingStep p x y i|) ≤
      (1 - p ^ 2 / 8 + p * δ) * Real.sqrt (1 - |x i|) := by
  have h1x : 0 ≤ 1 - |x i| := sub_nonneg.mpr (hx i)
  have h1p : 0 ≤ 1 - p := by linarith
  have h1p' : 0 ≤ 1 + p := by linarith
  have hnot : (univ.filter fun y : ι → Bool => ¬ y i = false) =
      univ.filter fun y : ι → Bool => y i = true := by
    ext y
    simp only [mem_filter, mem_univ, true_and]
    cases y i <;> simp
  let qF : ℝ := ∑ y with y i = false, (D y).toReal
  let qT : ℝ := ∑ y with y i = true, (D y).toReal
  have hqF0 : 0 ≤ qF := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hqT0 : 0 ≤ qT := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hqsum : qF + qT = 1 := by
    have hsplit := sum_filter_add_sum_filter_not (univ : Finset (ι → Bool))
      (fun y => y i = false) (fun y => (D y).toReal)
    rw [sum_toReal, hnot] at hsplit
    exact hsplit
  have hqdiff : qF - qT = bias D {i} := by
    rw [bias]
    have hsplit := sum_filter_add_sum_filter_not (univ : Finset (ι → Bool))
      (fun y => y i = false) (fun y => (D y).toReal * chi ℝ {i} y)
    rw [← hsplit]
    have hF : ∑ y with y i = false, (D y).toReal * chi ℝ {i} y = qF := by
      refine sum_congr rfl fun y hy => ?_
      rw [chi_singleton, (mem_filter.mp hy).2, signVal_false, mul_one]
    have hT : ∑ y with ¬ y i = false, (D y).toReal * chi ℝ {i} y = -qT := by
      rw [hnot, ← sum_neg_distrib]
      refine sum_congr rfl fun y hy => ?_
      rw [chi_singleton, (mem_filter.mp hy).2, signVal_true, mul_neg_one]
    rw [hF, hT]
    ring
  have hsplit_sum (g : Bool → ℝ) :
      ∑ y, (D y).toReal * g (y i) = qF * g false + qT * g true := by
    have h := sum_filter_add_sum_filter_not (univ : Finset (ι → Bool))
      (fun y => y i = false) (fun y => (D y).toReal * g (y i))
    rw [← h]
    congr 1
    · rw [sum_mul]
      exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
    · rw [hnot, sum_mul]
      exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
  have hsum_eq :
      ∑ y, (D y).toReal * Real.sqrt (1 - |polarizingStep p x y i|) =
        qF * Real.sqrt (1 - |x i + p * (1 - |x i|) * signVal false|) +
          qT * Real.sqrt (1 - |x i + p * (1 - |x i|) * signVal true|) :=
    hsplit_sum (fun b => Real.sqrt (1 - |x i + p * (1 - |x i|) * signVal b|))
  rw [hsum_eq]
  have havg := sqrt_one_sub_add_sqrt_one_add_div_two_le hp0 hp1
  have hgap := sqrt_one_add_sub_sqrt_one_sub_div_two_le hp0 hp1
  have hgap0 : 0 ≤ (Real.sqrt (1 + p) - Real.sqrt (1 - p)) / 2 :=
    div_nonneg (sub_nonneg.mpr (sqrt_one_sub_le_sqrt_one_add hp0)) (by norm_num)
  have hbias_le : -δ ≤ bias D {i} ∧ bias D {i} ≤ δ := abs_le.mp hbias
  rcases le_total 0 (x i) with hxi | hxi
  · have hF := (one_sub_abs_step_toward hp0 (hx i)).1 hxi
    have hT := (one_sub_abs_step_away (p := p) (hx i)).1 hxi
    have hsqrtF : Real.sqrt (1 - |x i + p * (1 - |x i|) * signVal false|) =
        Real.sqrt (1 - p) * Real.sqrt (1 - |x i|) := by
      rw [hF, Real.sqrt_mul h1p]
    have hsqrtT : Real.sqrt (1 - |x i + p * (1 - |x i|) * signVal true|) ≤
        Real.sqrt (1 + p) * Real.sqrt (1 - |x i|) := by
      calc Real.sqrt (1 - |x i + p * (1 - |x i|) * signVal true|)
          ≤ Real.sqrt ((1 + p) * (1 - |x i|)) := Real.sqrt_le_sqrt hT
        _ = Real.sqrt (1 + p) * Real.sqrt (1 - |x i|) := Real.sqrt_mul h1p' _
    calc qF * Real.sqrt (1 - |x i + p * (1 - |x i|) * signVal false|) +
            qT * Real.sqrt (1 - |x i + p * (1 - |x i|) * signVal true|)
        ≤ qF * (Real.sqrt (1 - p) * Real.sqrt (1 - |x i|)) +
            qT * (Real.sqrt (1 + p) * Real.sqrt (1 - |x i|)) := by
          rw [hsqrtF]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrtT hqT0)
      _ = ((Real.sqrt (1 - p) + Real.sqrt (1 + p)) / 2 -
            bias D {i} * ((Real.sqrt (1 + p) - Real.sqrt (1 - p)) / 2)) *
              Real.sqrt (1 - |x i|) := by
          have hqF_eq : qF = (1 + bias D {i}) / 2 := by linarith
          have hqT_eq : qT = (1 - bias D {i}) / 2 := by linarith
          rw [hqF_eq, hqT_eq]; ring
      _ ≤ (1 - p ^ 2 / 8 + p * δ) * Real.sqrt (1 - |x i|) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have hterm : -(bias D {i} * ((Real.sqrt (1 + p) - Real.sqrt (1 - p)) / 2)) ≤ p * δ := by
            have h1 : -bias D {i} ≤ δ := by linarith
            calc -(bias D {i} * ((Real.sqrt (1 + p) - Real.sqrt (1 - p)) / 2))
                = (-bias D {i}) * ((Real.sqrt (1 + p) - Real.sqrt (1 - p)) / 2) := by ring
              _ ≤ δ * ((Real.sqrt (1 + p) - Real.sqrt (1 - p)) / 2) :=
                  mul_le_mul_of_nonneg_right h1 hgap0
              _ ≤ δ * p := mul_le_mul_of_nonneg_left hgap ((abs_nonneg _).trans hbias)
              _ = p * δ := mul_comm _ _
          linarith
  · have hT := (one_sub_abs_step_toward hp0 (hx i)).2 hxi
    have hF := (one_sub_abs_step_away (p := p) (hx i)).2 hxi
    have hsqrtT : Real.sqrt (1 - |x i + p * (1 - |x i|) * signVal true|) =
        Real.sqrt (1 - p) * Real.sqrt (1 - |x i|) := by
      rw [hT, Real.sqrt_mul h1p]
    have hsqrtF : Real.sqrt (1 - |x i + p * (1 - |x i|) * signVal false|) ≤
        Real.sqrt (1 + p) * Real.sqrt (1 - |x i|) := by
      calc Real.sqrt (1 - |x i + p * (1 - |x i|) * signVal false|)
          ≤ Real.sqrt ((1 + p) * (1 - |x i|)) := Real.sqrt_le_sqrt hF
        _ = Real.sqrt (1 + p) * Real.sqrt (1 - |x i|) := Real.sqrt_mul h1p' _
    calc qF * Real.sqrt (1 - |x i + p * (1 - |x i|) * signVal false|) +
            qT * Real.sqrt (1 - |x i + p * (1 - |x i|) * signVal true|)
        ≤ qF * (Real.sqrt (1 + p) * Real.sqrt (1 - |x i|)) +
            qT * (Real.sqrt (1 - p) * Real.sqrt (1 - |x i|)) := by
          rw [hsqrtT]
          exact add_le_add (mul_le_mul_of_nonneg_left hsqrtF hqF0) le_rfl
      _ = ((Real.sqrt (1 - p) + Real.sqrt (1 + p)) / 2 +
            bias D {i} * ((Real.sqrt (1 + p) - Real.sqrt (1 - p)) / 2)) *
              Real.sqrt (1 - |x i|) := by
          have hqF_eq : qF = (1 + bias D {i}) / 2 := by linarith
          have hqT_eq : qT = (1 - bias D {i}) / 2 := by linarith
          rw [hqF_eq, hqT_eq]; ring
      _ ≤ (1 - p ^ 2 / 8 + p * δ) * Real.sqrt (1 - |x i|) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have hterm : bias D {i} * ((Real.sqrt (1 + p) - Real.sqrt (1 - p)) / 2) ≤ p * δ := by
            calc bias D {i} * ((Real.sqrt (1 + p) - Real.sqrt (1 - p)) / 2)
                ≤ δ * ((Real.sqrt (1 + p) - Real.sqrt (1 - p)) / 2) :=
                  mul_le_mul_of_nonneg_right hbias_le.2 hgap0
              _ ≤ δ * p := mul_le_mul_of_nonneg_left hgap ((abs_nonneg _).trans hbias)
              _ = p * δ := mul_comm _ _
          linarith

/-- Iterated `T`-step polarizing random walk starting from `x₀ : ι → ℝ`, folding steps from left
to right so step `T` acts on the state reached after `Fin.init steps`. -/
@[expose] def polarizingWalkFrom (p : ℝ) : (T : ℕ) → (ι → ℝ) → (Fin T → ι → Bool) → (ι → ℝ)
  | 0, x₀, _ => x₀
  | T + 1, x₀, steps =>
      polarizingStep p (polarizingWalkFrom p T x₀ (Fin.init steps)) (steps (Fin.last T))

/-- The `T`-step polarizing random walk starting from the origin `0 ∈ [-1, 1]^ι`. -/
abbrev polarizingWalk (p : ℝ) (T : ℕ) (steps : Fin T → ι → Bool) : ι → ℝ :=
  polarizingWalkFrom p T 0 steps

/-- The rounded Boolean output of a `T`-step polarizing random walk starting from `0`. -/
@[expose] noncomputable def polarizingPRG (p : ℝ) (T : ℕ) (steps : Fin T → ι → Bool) : ι → Bool :=
  roundSign (polarizingWalk p T steps)

@[simp] theorem polarizingWalkFrom_zero (p : ℝ) (x₀ : ι → ℝ) (steps : Fin 0 → ι → Bool) :
    polarizingWalkFrom p 0 x₀ steps = x₀ :=
  rfl

@[simp] theorem polarizingWalkFrom_succ (p : ℝ) (T : ℕ) (x₀ : ι → ℝ)
    (steps : Fin (T + 1) → ι → Bool) :
    polarizingWalkFrom p (T + 1) x₀ steps =
      polarizingStep p (polarizingWalkFrom p T x₀ (Fin.init steps)) (steps (Fin.last T)) :=
  rfl

/-- Starting inside `[-1, 1]^ι`, the polarizing walk remains in `[-1, 1]^ι` for all `T`. -/
theorem abs_polarizingWalkFrom_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (T : ℕ) {x₀ : ι → ℝ}, (∀ i, |x₀ i| ≤ 1) → ∀ (steps : Fin T → ι → Bool) (i : ι),
      |polarizingWalkFrom p T x₀ steps i| ≤ 1
  | 0, _, hx₀, _, i => hx₀ i
  | T + 1, _, hx₀, steps, i =>
      abs_polarizingStep_le_one hp0 hp1
        (abs_polarizingWalkFrom_le_one hp0 hp1 T hx₀ (Fin.init steps)) _ i

/-- Starting from `0`, `polarizingWalk p T steps` always lies in `[-1, 1]^ι`. -/
theorem abs_polarizingWalk_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℕ)
    (steps : Fin T → ι → Bool) (i : ι) : |polarizingWalk p T steps i| ≤ 1 :=
  abs_polarizingWalkFrom_le_one hp0 hp1 T (fun _ => by simp) steps i

/-- Split a finite expectation over `PMF.piFin` on `Fin (T + 1)` into an outer expectation over
`Fin.init` and an inner expectation over `Fin.last T`. -/
private theorem sum_piFin_succ_mul {α : Type*} [Fintype α] {T : ℕ}
    (D : Fin (T + 1) → PMF α) (g : (Fin (T + 1) → α) → ℝ) :
    ∑ s : Fin (T + 1) → α, (PMF.piFin D s).toReal * g s =
      ∑ s₀ : Fin T → α, (PMF.piFin (Fin.init D) s₀).toReal *
        ∑ y : α, (D (Fin.last T) y).toReal * g (Fin.snoc s₀ y) := by
  let e : ((Fin T → α) × α) ≃ (Fin (T + 1) → α) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun s => (Fin.init s, s (Fin.last T))
      left_inv := fun ⟨s₀, y⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun s => Fin.snoc_init_self s }
  rw [← Fintype.sum_equiv e _ (fun s => (PMF.piFin D s).toReal * g s) (fun _ => rfl),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun s₀ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hmass : PMF.piFin D (Fin.snoc s₀ y) =
      PMF.piFin (Fin.init D) s₀ * D (Fin.last T) y := by
    simp only [PMF.piFin_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
  rw [show e (s₀, y) = Fin.snoc s₀ y from rfl, hmass, ENNReal.toReal_mul, mul_assoc]

/-- **Iterated polarization of the square-root boundary potential**: after `T` independent steps
whose singleton bias at `i` is at most `δ`, `𝔼[√(1 - |X^{(T)}_i|)] ≤ (1 - p² / 8 + p δ)^T`. -/
theorem sum_piFin_mul_sqrt_one_sub_abs_polarizingWalkFrom_le [Fintype ι] [DecidableEq ι]
    {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 ≤ δ) :
    ∀ (T : ℕ) (D : Fin T → PMF (ι → Bool)) {x₀ : ι → ℝ} (_hx₀ : ∀ j, |x₀ j| ≤ 1) (i : ι),
      (∀ t, |bias (D t) {i}| ≤ δ) →
      ∑ s, (PMF.piFin D s).toReal * Real.sqrt (1 - |polarizingWalkFrom p T x₀ s i|) ≤
        (1 - p ^ 2 / 8 + p * δ) ^ T * Real.sqrt (1 - |x₀ i|)
  | 0, D, x₀, _, i, _ => by
    have huniq : ∀ s : Fin 0 → ι → Bool, s = Fin.elim0 := fun s => funext fun j => j.elim0
    rw [Fintype.sum_eq_single Fin.elim0 fun s hs => absurd (huniq s) hs]
    simp only [PMF.piFin, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
      polarizingWalkFrom_zero, pow_zero]
    exact le_rfl
  | T + 1, D, x₀, hx₀, i, hbias => by
    have hfac0 : 0 ≤ 1 - p ^ 2 / 8 + p * δ := by nlinarith
    rw [sum_piFin_succ_mul]
    calc ∑ s₀, (PMF.piFin (Fin.init D) s₀).toReal *
            ∑ y, (D (Fin.last T) y).toReal *
              Real.sqrt (1 - |polarizingWalkFrom p (T + 1) x₀ (Fin.snoc s₀ y) i|)
        ≤ ∑ s₀, (PMF.piFin (Fin.init D) s₀).toReal *
            ((1 - p ^ 2 / 8 + p * δ) *
              Real.sqrt (1 - |polarizingWalkFrom p T x₀ s₀ i|)) := by
          refine sum_le_sum fun s₀ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          simp only [polarizingWalkFrom_succ, Fin.init_snoc, Fin.snoc_last]
          exact sum_mul_sqrt_one_sub_abs_polarizingStep_le hp0 hp1
            (abs_polarizingWalkFrom_le_one hp0 hp1 T hx₀ s₀) i (hbias (Fin.last T))
      _ = (1 - p ^ 2 / 8 + p * δ) *
            ∑ s₀, (PMF.piFin (Fin.init D) s₀).toReal *
              Real.sqrt (1 - |polarizingWalkFrom p T x₀ s₀ i|) := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
      _ ≤ (1 - p ^ 2 / 8 + p * δ) *
            ((1 - p ^ 2 / 8 + p * δ) ^ T * Real.sqrt (1 - |x₀ i|)) := by
          refine mul_le_mul_of_nonneg_left ?_ hfac0
          exact sum_piFin_mul_sqrt_one_sub_abs_polarizingWalkFrom_le hp0 hp1 hδ T
            (Fin.init D) hx₀ i (fun t => hbias t.castSucc)
      _ = (1 - p ^ 2 / 8 + p * δ) ^ (T + 1) * Real.sqrt (1 - |x₀ i|) := by
          ring

/-- **Iterated polarization of distance to `{-1, 1}`**: starting from `0`, the expected boundary
distance `1 - |X^{(T)}_i|` is at most `(1 - p² / 8 + p δ)^T`. -/
theorem sum_piFin_mul_one_sub_abs_polarizingWalk_le [Fintype ι] [DecidableEq ι]
    {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 ≤ δ) (T : ℕ)
    (D : Fin T → PMF (ι → Bool)) (i : ι) (hbias : ∀ t, |bias (D t) {i}| ≤ δ) :
    ∑ s, (PMF.piFin D s).toReal * (1 - |polarizingWalk p T s i|) ≤
      (1 - p ^ 2 / 8 + p * δ) ^ T := by
  have hle : ∑ s, (PMF.piFin D s).toReal * (1 - |polarizingWalk p T s i|) ≤
      ∑ s, (PMF.piFin D s).toReal * Real.sqrt (1 - |polarizingWalk p T s i|) := by
    refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have h0 : 0 ≤ 1 - |polarizingWalk p T s i| :=
      sub_nonneg.mpr (abs_polarizingWalk_le_one hp0 hp1 T s i)
    have h1 : 1 - |polarizingWalk p T s i| ≤ 1 := by linarith [abs_nonneg (polarizingWalk p T s i)]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hsqrt := sum_piFin_mul_sqrt_one_sub_abs_polarizingWalkFrom_le hp0 hp1 hδ T D
    (x₀ := 0) (fun _ => by simp) i hbias
  simpa only [Pi.zero_apply, abs_zero, sub_zero, Real.sqrt_one, mul_one] using hle.trans hsqrt

/-- **Martingale preservation under uniform steps**: a `T`-step polarizing walk with uniform
Boolean steps preserves the expectation of `multilinearExt f` exactly. -/
theorem sum_iid_uniform_mul_multilinearExt_polarizingWalk [Fintype ι] [DecidableEq ι]
    (p : ℝ) (T : ℕ) (f : (ι → Bool) → ℝ) :
    ∑ s, (PMF.iid (PMF.uniformOfFintype (ι → Bool)) T s).toReal *
        multilinearExt f (polarizingWalk p T s) = 𝔼 b, f b := by
  have hgen : ∀ (m : ℕ) (x₀ : ι → ℝ),
      ∑ s, (PMF.piFin (fun _ : Fin m => PMF.uniformOfFintype (ι → Bool)) s).toReal *
          multilinearExt f (polarizingWalkFrom p m x₀ s) = multilinearExt f x₀ := by
    intro m
    induction m with
    | zero =>
      intro x₀
      have huniq : ∀ s : Fin 0 → ι → Bool, s = Fin.elim0 := fun s => funext fun j => j.elim0
      rw [Fintype.sum_eq_single Fin.elim0 fun s hs => absurd (huniq s) hs]
      simp only [PMF.piFin, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
        polarizingWalkFrom_zero]
    | succ m ih =>
      intro x₀
      rw [sum_piFin_succ_mul]
      have hinner (s₀ : Fin m → ι → Bool) :
          ∑ y, ((PMF.uniformOfFintype (ι → Bool)) y).toReal *
            multilinearExt f (polarizingWalkFrom p (m + 1) x₀ (Fin.snoc s₀ y)) =
            multilinearExt f (polarizingWalkFrom p m x₀ s₀) := by
        have hstep_eq (y : ι → Bool) :
            polarizingWalkFrom p (m + 1) x₀ (Fin.snoc s₀ y) =
              polarizingStep p (polarizingWalkFrom p m x₀ s₀) y := by
          rw [polarizingWalkFrom_succ, Fin.init_snoc, Fin.snoc_last]
        simp_rw [hstep_eq]
        rw [sum_uniformOfFintype_mul]
        exact expect_multilinearExt_shift f _ (fun i => p * (1 - |polarizingWalkFrom p m x₀ s₀ i|))
      let U := PMF.uniformOfFintype (ι → Bool)
      have houter :
          ∑ s₀, (PMF.piFin (Fin.init fun _ : Fin (m + 1) => U) s₀).toReal *
            ∑ y, (U y).toReal *
              multilinearExt f (polarizingWalkFrom p (m + 1) x₀ (Fin.snoc s₀ y)) =
          ∑ s₀, (PMF.piFin (fun _ : Fin m => U) s₀).toReal *
            multilinearExt f (polarizingWalkFrom p m x₀ s₀) :=
        sum_congr rfl fun s₀ _ => by rw [hinner s₀]; rfl
      exact houter.trans (ih x₀)
  rw [← PMF.piFin_const]
  exact (hgen T 0).trans (multilinearExt_zero f)

end PolarizingWalk

/-! ### : Error-telescoping PRG fooling theorems -/

section ErrorTelescoping

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Error-telescoping theorem for polarizing random walks**: if step `t` changes the expectation
of `multilinearExt f` by at most `η t` from every point `u ∈ [-1, 1]^ι`, then `T` independent
steps change the expectation from `x₀ ∈ [-1, 1]^ι` by at most `∑ t, η t`. -/
theorem abs_sum_piFin_multilinearExt_polarizingWalkFrom_sub_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (ι → Bool) → ℝ) :
    ∀ (T : ℕ) (D : Fin T → PMF (ι → Bool)) (η : Fin T → ℝ) {x₀ : ι → ℝ},
      (∀ i, |x₀ i| ≤ 1) →
      (∀ t (u : ι → ℝ), (∀ i, |u i| ≤ 1) →
        |(∑ y, (D t y).toReal * multilinearExt f (polarizingStep p u y)) -
          multilinearExt f u| ≤ η t) →
      |(∑ s, (PMF.piFin D s).toReal * multilinearExt f (polarizingWalkFrom p T x₀ s)) -
        multilinearExt f x₀| ≤ ∑ t, η t
  | 0, D, η, x₀, _, _ => by
    have huniq : ∀ s : Fin 0 → ι → Bool, s = Fin.elim0 := fun s => funext fun j => j.elim0
    rw [Fintype.sum_eq_single Fin.elim0 fun s hs => absurd (huniq s) hs]
    simp only [PMF.piFin, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
      polarizingWalkFrom_zero, sub_self, abs_zero, Fin.sum_univ_zero]
    exact le_rfl
  | T + 1, D, η, x₀, hx₀, hstep => by
    rw [sum_piFin_succ_mul, Fin.sum_univ_castSucc]
    set X := fun s₀ : Fin T → ι → Bool => polarizingWalkFrom p T x₀ s₀
    have hdiff :
        (∑ s₀, (PMF.piFin (Fin.init D) s₀).toReal *
            ∑ y, (D (Fin.last T) y).toReal *
              multilinearExt f (polarizingWalkFrom p (T + 1) x₀ (Fin.snoc s₀ y))) -
          (∑ s₀, (PMF.piFin (Fin.init D) s₀).toReal * multilinearExt f (X s₀)) =
          ∑ s₀, (PMF.piFin (Fin.init D) s₀).toReal *
            ((∑ y, (D (Fin.last T) y).toReal *
                multilinearExt f (polarizingStep p (X s₀) y)) - multilinearExt f (X s₀)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun s₀ _ => ?_
      simp only [polarizingWalkFrom_succ, Fin.init_snoc, Fin.snoc_last, X, mul_sub]
    have hlast :
        |(∑ s₀, (PMF.piFin (Fin.init D) s₀).toReal *
            ∑ y, (D (Fin.last T) y).toReal *
              multilinearExt f (polarizingWalkFrom p (T + 1) x₀ (Fin.snoc s₀ y))) -
          (∑ s₀, (PMF.piFin (Fin.init D) s₀).toReal * multilinearExt f (X s₀))| ≤
          η (Fin.last T) := by
      rw [hdiff]
      calc |∑ s₀, (PMF.piFin (Fin.init D) s₀).toReal *
              ((∑ y, (D (Fin.last T) y).toReal *
                  multilinearExt f (polarizingStep p (X s₀) y)) - multilinearExt f (X s₀))|
          ≤ ∑ s₀, (PMF.piFin (Fin.init D) s₀).toReal *
              |(∑ y, (D (Fin.last T) y).toReal *
                  multilinearExt f (polarizingStep p (X s₀) y)) - multilinearExt f (X s₀)| := by
            refine (abs_sum_le_sum_abs _ _).trans_eq ?_
            exact sum_congr rfl fun s₀ _ => by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ∑ s₀, (PMF.piFin (Fin.init D) s₀).toReal * η (Fin.last T) :=
            sum_le_sum fun s₀ _ => mul_le_mul_of_nonneg_left
              (hstep (Fin.last T) (X s₀) (abs_polarizingWalkFrom_le_one hp0 hp1 T hx₀ s₀))
              ENNReal.toReal_nonneg
        _ = η (Fin.last T) := by rw [← sum_mul, sum_toReal, one_mul]
    have hprev := abs_sum_piFin_multilinearExt_polarizingWalkFrom_sub_le hp0 hp1 f T
      (Fin.init D) (Fin.init η) hx₀ (fun t u hu => hstep t.castSucc u hu)
    calc |(∑ s₀, (PMF.piFin (Fin.init D) s₀).toReal *
            ∑ y, (D (Fin.last T) y).toReal *
              multilinearExt f (polarizingWalkFrom p (T + 1) x₀ (Fin.snoc s₀ y))) -
            multilinearExt f x₀|
        ≤ |(∑ s₀, (PMF.piFin (Fin.init D) s₀).toReal *
              ∑ y, (D (Fin.last T) y).toReal *
                multilinearExt f (polarizingWalkFrom p (T + 1) x₀ (Fin.snoc s₀ y))) -
            (∑ s₀, (PMF.piFin (Fin.init D) s₀).toReal * multilinearExt f (X s₀))| +
          |(∑ s₀, (PMF.piFin (Fin.init D) s₀).toReal * multilinearExt f (X s₀)) -
            multilinearExt f x₀| := abs_sub_le _ _ _
      _ ≤ η (Fin.last T) + ∑ t : Fin T, η t.castSucc := add_le_add hlast hprev
      _ = (∑ t : Fin T, η t.castSucc) + η (Fin.last T) := add_comm _ _

/-- **Master fractional-to-Boolean PRG fooling theorem**: combining the telescoped walk error
`∑ t, η t` with the final rounding error `((c - a) / 2) * |ι| * (1 - p² / 8 + p δ)^T`. -/
theorem fools_polarizingPRG_of_oneStep_bound {p δ a c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ : 0 ≤ δ) {f : (ι → Bool) → ℝ} (hf : ∀ b, f b ∈ Set.Icc a c)
    {T : ℕ} (D : Fin T → PMF (ι → Bool)) (η : Fin T → ℝ)
    (hbias : ∀ t i, |bias (D t) {i}| ≤ δ)
    (hstep : ∀ t (u : ι → ℝ), (∀ i, |u i| ≤ 1) →
      |(∑ y, (D t y).toReal * multilinearExt f (polarizingStep p u y)) -
        multilinearExt f u| ≤ η t) :
    Fools ((PMF.piFin D).map (polarizingPRG p T))
      ((∑ t, η t) + (c - a) / 2 * Fintype.card ι * (1 - p ^ 2 / 8 + p * δ) ^ T) f := by
  rw [Fools, sum_map_mul]
  have hca : 0 ≤ (c - a) / 2 := by
    have h := hf (fun _ => false)
    linarith [h.1, h.2]
  have hround :
      |(∑ s, (PMF.piFin D s).toReal * f (polarizingPRG p T s)) -
        (∑ s, (PMF.piFin D s).toReal * multilinearExt f (polarizingWalk p T s))| ≤
        (c - a) / 2 * Fintype.card ι * (1 - p ^ 2 / 8 + p * δ) ^ T := by
    rw [← sum_sub_distrib]
    calc |∑ s, ((PMF.piFin D s).toReal * f (polarizingPRG p T s) -
            (PMF.piFin D s).toReal * multilinearExt f (polarizingWalk p T s))|
        ≤ ∑ s, (PMF.piFin D s).toReal *
            |f (polarizingPRG p T s) - multilinearExt f (polarizingWalk p T s)| := by
          refine (abs_sum_le_sum_abs _ _).trans_eq ?_
          exact sum_congr rfl fun s _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ s, (PMF.piFin D s).toReal *
            ((c - a) / 2 * ∑ i, (1 - |polarizingWalk p T s i|)) :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (abs_apply_roundSign_sub_multilinearExt_le hf
              (abs_polarizingWalk_le_one hp0 hp1 T s))
            ENNReal.toReal_nonneg
      _ = (c - a) / 2 * ∑ i, ∑ s, (PMF.piFin D s).toReal * (1 - |polarizingWalk p T s i|) := by
          calc ∑ s, (PMF.piFin D s).toReal *
                  ((c - a) / 2 * ∑ i, (1 - |polarizingWalk p T s i|))
              = (c - a) / 2 * ∑ s, ∑ i, (PMF.piFin D s).toReal *
                  (1 - |polarizingWalk p T s i|) := by
                rw [mul_sum]
                refine sum_congr rfl fun s _ => ?_
                rw [← mul_assoc, mul_comm ((PMF.piFin D s).toReal), mul_assoc]
                congr 1
                rw [mul_sum]
            _ = (c - a) / 2 * ∑ i, ∑ s, (PMF.piFin D s).toReal *
                  (1 - |polarizingWalk p T s i|) := by
                congr 1
                exact sum_comm
      _ ≤ (c - a) / 2 * ∑ _i : ι, (1 - p ^ 2 / 8 + p * δ) ^ T :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun i _ =>
              sum_piFin_mul_one_sub_abs_polarizingWalk_le hp0 hp1 hδ T D i (fun t => hbias t i))
            hca
      _ = (c - a) / 2 * Fintype.card ι * (1 - p ^ 2 / 8 + p * δ) ^ T := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
  have hwalk := abs_sum_piFin_multilinearExt_polarizingWalkFrom_sub_le hp0 hp1 f T D η
    (x₀ := 0) (fun _ => by simp) hstep
  rw [multilinearExt_zero] at hwalk
  calc |(∑ s, (PMF.piFin D s).toReal * f (polarizingPRG p T s)) - 𝔼 b, f b|
      ≤ |(∑ s, (PMF.piFin D s).toReal * f (polarizingPRG p T s)) -
          (∑ s, (PMF.piFin D s).toReal * multilinearExt f (polarizingWalk p T s))| +
        |(∑ s, (PMF.piFin D s).toReal * multilinearExt f (polarizingWalk p T s)) - 𝔼 b, f b| :=
        abs_sub_le _ _ _
    _ ≤ (c - a) / 2 * Fintype.card ι * (1 - p ^ 2 / 8 + p * δ) ^ T + ∑ t, η t :=
        add_le_add hround hwalk
    _ = (∑ t, η t) + (c - a) / 2 * Fintype.card ι * (1 - p ^ 2 / 8 + p * δ) ^ T := add_comm _ _

/-- **PRG fooling theorem from `k`-wise `δ`-biased steps and Fourier `L₁` level bounds**:
for any function `f` taking values in `[a, c]` whose restrictions satisfy
`L_{1, j}(f ∘ ρ.fill) ≤ B j`, a `T`-step polarizing walk with `k`-wise `δ`-biased steps (`1 ≤ k`)
fools `f` with the explicit telescoped Fourier-tail plus boundary-rounding error. -/
theorem fools_polarizingPRG_of_isKWiseSmallBias {p δ a c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ : 0 ≤ δ) {k T : ℕ} (hk : 1 ≤ k) {f : (ι → Bool) → ℝ} (hf : ∀ b, f b ∈ Set.Icc a c)
    {B : ℕ → ℝ} (hB : ∀ j, 1 ≤ j → ∀ ρ : PartialAssignment ι, fourierL1Level j (f ∘ ρ.fill) ≤ B j)
    {D : Fin T → PMF (ι → Bool)} (hD : ∀ t, IsKWiseSmallBias k δ (D t)) :
    Fools ((PMF.piFin D).map (polarizingPRG p T))
      ((T : ℝ) * (δ * (∑ j ∈ Icc 1 k, p ^ j * B j) +
          ∑ j ∈ Ioc k (Fintype.card ι), p ^ j * B j) +
        (c - a) / 2 * Fintype.card ι * (1 - p ^ 2 / 8 + p * δ) ^ T) f := by
  have h := fools_polarizingPRG_of_oneStep_bound hp0 hp1 hδ hf D
    (fun _ => δ * (∑ j ∈ Icc 1 k, p ^ j * B j) + ∑ j ∈ Ioc k (Fintype.card ι), p ^ j * B j)
    (fun t i => hD t {i} (singleton_nonempty i) (by simpa using hk))
    (fun t u hu => abs_sum_mul_multilinearExt_shift_sub_le_of_isKWiseSmallBias f
      (polarizingEnvelope_valid hu) hp0 hδ (hD t) hB)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- **PRG fooling theorem for small-bias steps and geometric Fourier `L₁` tails**:
if every restriction of `f` satisfies `L_{1, j}(f ∘ ρ.fill) ≤ C * t ^ j` (`j ≥ 1`) and `p * t < 1`,
then `T` independent `δ`-biased steps fool `f` with error
`T * δ * C * (p * t / (1 - p * t)) + ((c - a) / 2) * |ι| * (1 - p² / 8 + p δ)^T`. -/
theorem fools_polarizingPRG_of_isSmallBias_geometric {p δ a c C t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (ht : 0 ≤ t) (hpt : p * t < 1) {T : ℕ}
    {f : (ι → Bool) → ℝ} (hf : ∀ b, f b ∈ Set.Icc a c)
    (hL1 : ∀ j, 1 ≤ j → ∀ ρ : PartialAssignment ι, fourierL1Level j (f ∘ ρ.fill) ≤ C * t ^ j)
    {D : Fin T → PMF (ι → Bool)} (hD : ∀ s, IsSmallBias δ (D s)) :
    Fools ((PMF.piFin D).map (polarizingPRG p T))
      ((T : ℝ) * (δ * (C * (p * t / (1 - p * t)))) +
        (c - a) / 2 * Fintype.card ι * (1 - p ^ 2 / 8 + p * δ) ^ T) f := by
  have h := fools_polarizingPRG_of_oneStep_bound hp0 hp1 hδ hf D
    (fun _ => δ * (C * (p * t / (1 - p * t))))
    (fun s i => hD s {i} (singleton_nonempty i))
    (fun s u hu => by
      refine (abs_sum_mul_multilinearExt_shift_sub_le_of_isSmallBias f
        (polarizingEnvelope_valid hu) hp0 hδ (hD s) hL1).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hδ
      calc ∑ j ∈ Icc 1 (Fintype.card ι), p ^ j * (C * t ^ j)
          = C * ∑ j ∈ Icc 1 (Fintype.card ι), (p * t) ^ j := by
            rw [mul_sum]
            exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
        _ ≤ C * (p * t / (1 - p * t)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_one_pow_le (mul_nonneg hp0 ht) hpt _) hC)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- **PRG fooling theorem for `k`-wise independent steps and geometric Fourier `L₁` tails**:
with exact `k`-wise independent steps (`1 ≤ k`), all levels `≤ k` cancel, and the fooling error is
at most `T * C * ((p * t)^(k + 1) / (1 - p * t)) + ((c - a) / 2) * |ι| * (1 - p² / 8)^T`. -/
theorem fools_polarizingPRG_of_isKWiseIndependent_geometric {p a c C t : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hC : 0 ≤ C) (ht : 0 ≤ t) (hpt : p * t < 1) {k T : ℕ} (hk : 1 ≤ k)
    {f : (ι → Bool) → ℝ} (hf : ∀ b, f b ∈ Set.Icc a c)
    (hL1 : ∀ j, 1 ≤ j → ∀ ρ : PartialAssignment ι, fourierL1Level j (f ∘ ρ.fill) ≤ C * t ^ j)
    {D : Fin T → PMF (ι → Bool)} (hD : ∀ s, IsKWiseIndependent k (D s)) :
    Fools ((PMF.piFin D).map (polarizingPRG p T))
      ((T : ℝ) * (C * ((p * t) ^ (k + 1) / (1 - p * t))) +
        (c - a) / 2 * Fintype.card ι * (1 - p ^ 2 / 8) ^ T) f := by
  have h := fools_polarizingPRG_of_isKWiseSmallBias hp0 hp1 le_rfl hk hf hL1 hD
  refine h.mono ?_
  simp only [zero_mul, zero_add, mul_zero, add_zero]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg T)) le_rfl
  calc ∑ j ∈ Ioc k (Fintype.card ι), p ^ j * (C * t ^ j)
      = C * ∑ j ∈ Ioc k (Fintype.card ι), (p * t) ^ j := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
    _ ≤ C * ((p * t) ^ (k + 1) / (1 - p * t)) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_pow_le (mul_nonneg hp0 ht) hpt k _) hC

end ErrorTelescoping

/-! ### : Explicit deterministic polarizing PRG and `Generator.Secure` -/

section DeterministicPRG

open Cslib.Crypto.PRG

/-- Split a seed of length `T * k` into `T` blocks of `k` bits each. -/
@[expose] def splitSeed (T k : ℕ) (s : BitString (T * k)) : Fin T → BitString k :=
  fun t j => s (finProdFinEquiv (t, j))

/-- `splitSeed T k` is a bijection between `BitString (T * k)` and `Fin T → BitString k`. -/
def splitSeedEquiv (T k : ℕ) : BitString (T * k) ≃ (Fin T → BitString k) where
  toFun := splitSeed T k
  invFun v idx := v (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  left_inv s := funext fun idx => by
    simp only [splitSeed, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv v := funext fun t => funext fun j => by simp [splitSeed]

/-- Deterministic pseudorandom generator obtained by running `T` polarizing steps with parameter
`p`, feeding `T` disjoint `k`-bit seed blocks into a step map `g : BitString k → BitString n`. -/
@[expose] noncomputable def seededPolarizingGenerator {n : ℕ} (p : ℝ) (T k : ℕ)
    (g : BitString k → BitString n) : Generator (BitString (T * k)) (BitString n) :=
  ⟨fun s => polarizingPRG p T (fun t => g (splitSeed T k s t))⟩

/-- The output distribution of `seededPolarizingGenerator p T k g` is the polarizing walk applied
to `T` independent draws from the uniform pushforward of `g`. -/
theorem outputDist_seededPolarizingGenerator {n : ℕ} (p : ℝ) (T k : ℕ)
    (g : BitString k → BitString n) :
    (seededPolarizingGenerator p T k g).outputDist =
      (PMF.piFin fun _ : Fin T => (PMF.uniformOfFintype (BitString k)).map g).map
        (polarizingPRG p T) := by
  have hunif :
      (PMF.uniformOfFintype (BitString (T * k))).map (splitSeed T k) =
        PMF.piFin fun _ : Fin T => PMF.uniformOfFintype (BitString k) :=
    calc (PMF.uniformOfFintype (BitString (T * k))).map (splitSeed T k)
        = PMF.uniformOfFintype (Fin T → BitString k) :=
          uniformOfFintype_map_equiv (splitSeedEquiv T k)
      _ = PMF.iid (PMF.uniformOfFintype (BitString k)) T :=
          (PMF.iid_uniformOfFintype (α := BitString k) T).symm
      _ = PMF.piFin fun _ : Fin T => PMF.uniformOfFintype (BitString k) :=
          (PMF.piFin_const _ T).symm
  rw [Generator.outputDist, PMF.piFin_map, ← hunif, PMF.map_comp, PMF.map_comp]
  rfl

/-- For a deterministic Boolean test `f`, `Generator.advantage` equals the fooling error of
`G.outputDist` on `bitVal ℝ ∘ f`. -/
theorem advantage_pure_eq_abs_sub_expect_bitVal {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Generator Seed Output) (f : Output → Bool) :
    G.advantage (fun x => PMF.pure (f x)) =
      |∑ x, (G.outputDist x).toReal * bitVal ℝ (f x) - 𝔼 x, bitVal ℝ (f x)| := by
  rw [Generator.advantage]
  have hreal :
      (G.realExperiment (fun x => PMF.pure (f x)) true).toReal =
        ∑ x, (G.outputDist x).toReal * bitVal ℝ (f x) := by
    rw [Generator.realExperiment, bind_apply_toReal]
    refine sum_congr rfl fun x _ => ?_
    cases hfx : f x <;> simp [PMF.pure_apply, bitVal]
  have hideal :
      (Generator.idealExperiment (fun x => PMF.pure (f x)) true).toReal =
        𝔼 x, bitVal ℝ (f x) := by
    rw [Generator.idealExperiment, toReal_uniformOfFintype_bind_apply]
    refine expect_congr rfl fun x _ => ?_
    cases hfx : f x <;> simp [PMF.pure_apply, bitVal]
  rw [hreal, hideal]

/-- Concrete security against deterministic Boolean tests is equivalent to `BitString.Fools` on
`bitVal ℝ ∘ f`. -/
theorem advantage_pure_le_iff_fools_bitVal {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    {n : ℕ} (G : Generator Seed (BitString n)) (f : BitString n → Bool) (ε : ℝ) :
    G.advantage (fun x => PMF.pure (f x)) ≤ ε ↔
      Fools G.outputDist ε (fun x => bitVal ℝ (f x)) := by
  rw [advantage_pure_eq_abs_sub_expect_bitVal, Fools]

/-- Number of polarizing walk steps used for target error `ε > 0`, dimension `n`, and geometric
Fourier `L₁` base `t ≥ 1` at step size `p = 1 / (2 t)`. -/
@[expose] noncomputable def polarizingStepCount (n : ℕ) (t ε : ℝ) : ℕ :=
  ⌈64 * t ^ 2 * max 0 (Real.log ((n : ℝ) / ε))⌉₊ + 1

/-- Half-seed bit length `m` per small-bias step so that `(n - 1) / 2 ^ m` makes both the
boundary bias loss and the telescoped walk error at most the target budget. -/
@[expose] noncomputable def polarizingStepHalfSeed (n T : ℕ) (C t ε : ℝ) : ℕ :=
  Nat.clog 2 (max 1 (⌈32 * t * (n : ℝ)⌉₊ + ⌈2 * (T : ℝ) * C * (n : ℝ) / ε⌉₊)) + 1

/-- **Explicit-seed polarizing PRG for restriction-closed classes with geometric Fourier `L₁`
tails**: given dimension `n`, Fourier `L₁` parameters `C > 0`, `t ≥ 1`, and target error `ε > 0`,
there is a deterministic generator `G` with seed length
`polarizingStepCount n t ε * (2 * polarizingStepHalfSeed n (polarizingStepCount n t ε) C t ε)`
that is `ε`-secure (`Generator.Secure`) against every deterministic Boolean test whose restrictions
satisfy `L_{1, j}(bitVal ∘ f ∘ ρ.fill) ≤ C * t ^ j` for all `j ≥ 1`. -/
theorem exists_polarizingGenerator_secure_of_geometric_L1 (n : ℕ) {C t ε : ℝ}
    (hC : 0 < C) (ht : 1 ≤ t) (hε : 0 < ε) :
    let T := polarizingStepCount n t ε
    let m := polarizingStepHalfSeed n T C t ε
    ∃ G : Generator (BitString (T * (2 * m))) (BitString n),
      G.Secure (fun adv => ∃ f : BitString n → Bool,
        (∀ j, 1 ≤ j → ∀ ρ : PartialAssignment (Fin n),
          fourierL1Level j (fun x => bitVal ℝ (f (ρ.fill x))) ≤ C * t ^ j) ∧
        adv = fun x => PMF.pure (f x)) ⟨ε, hε.le⟩ := by
  intro T m
  have hm_ne : m ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨g, hg⟩ := exists_isSmallBias_uniformOfFintype_map n hm_ne
  set p : ℝ := 1 / (2 * t)
  set δ : ℝ := ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m
  have ht0 : 0 < t := by linarith
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [show p = 1 / (2 * t) from rfl, div_le_one (by positivity)]
    linarith
  have hpt : p * t = 1 / 2 := by
    simp only [p]
    field_simp
  have hpt_lt : p * t < 1 := by linarith
  have hδ0 : 0 ≤ δ := by positivity
  have hpow_ge : (max 1 (⌈32 * t * (n : ℝ)⌉₊ + ⌈2 * (T : ℝ) * C * (n : ℝ) / ε⌉₊) : ℝ) ≤
      (2 : ℝ) ^ m := by
    have hnat : max 1 (⌈32 * t * (n : ℝ)⌉₊ + ⌈2 * (T : ℝ) * C * (n : ℝ) / ε⌉₊) ≤ 2 ^ m := by
      calc max 1 (⌈32 * t * (n : ℝ)⌉₊ + ⌈2 * (T : ℝ) * C * (n : ℝ) / ε⌉₊)
          ≤ 2 ^ Nat.clog 2
              (max 1 (⌈32 * t * (n : ℝ)⌉₊ + ⌈2 * (T : ℝ) * C * (n : ℝ) / ε⌉₊)) :=
            Nat.le_pow_clog one_lt_two _
        _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (Nat.le_succ _)
    exact_mod_cast hnat
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hn_sub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hδ_le_p : δ ≤ p / 16 := by
    have h2m_ge : 32 * t * (n : ℝ) ≤ (2 : ℝ) ^ m := by
      have h1 : 32 * t * (n : ℝ) ≤ (⌈32 * t * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈32 * t * (n : ℝ)⌉₊ : ℝ) ≤
          (max 1 (⌈32 * t * (n : ℝ)⌉₊ + ⌈2 * (T : ℝ) * C * (n : ℝ) / ε⌉₊) : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ _) (le_max_right _ _)
      linarith
    have h16 : p / 16 = 1 / (32 * t) := by simp only [p]; ring
    rw [h16, show δ = ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m from rfl,
      div_le_div_iff₀ h2m_pos (by positivity)]
    nlinarith
  have hwalk_le : (T : ℝ) * (δ * (C * (p * t / (1 - p * t)))) ≤ ε / 2 := by
    have hfrac : p * t / (1 - p * t) = 1 := by rw [hpt]; norm_num
    rw [hfrac, mul_one]
    have h2m_ge : 2 * (T : ℝ) * C * (n : ℝ) / ε ≤ (2 : ℝ) ^ m := by
      have h1 : 2 * (T : ℝ) * C * (n : ℝ) / ε ≤ (⌈2 * (T : ℝ) * C * (n : ℝ) / ε⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : (⌈2 * (T : ℝ) * C * (n : ℝ) / ε⌉₊ : ℝ) ≤
          (max 1 (⌈32 * t * (n : ℝ)⌉₊ + ⌈2 * (T : ℝ) * C * (n : ℝ) / ε⌉₊) : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_left _ _) (le_max_right _ _)
      linarith
    have hmul : 2 * (T : ℝ) * C * (n : ℝ) ≤ ε * (2 : ℝ) ^ m :=
      ((div_le_iff₀ hε).mp h2m_ge).trans_eq (mul_comm _ _)
    have hmul' : 2 * (T : ℝ) * C * ((n - 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) * C * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hn_sub (by positivity)
    rw [show δ = ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m from rfl]
    rw [show (T : ℝ) * (((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m * C) =
        ((T : ℝ) * C * ((n - 1 : ℕ) : ℝ)) / (2 : ℝ) ^ m by ring]
    rw [div_le_div_iff₀ h2m_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hround_le : (1 - 0) / 2 * (n : ℝ) * (1 - p ^ 2 / 8 + p * δ) ^ T ≤ ε / 2 := by
    have hbase_le : 1 - p ^ 2 / 8 + p * δ ≤ 1 - p ^ 2 / 16 := by nlinarith
    have hbase_nn : 0 ≤ 1 - p ^ 2 / 8 + p * δ := by nlinarith
    have hexp_base : 1 - p ^ 2 / 16 ≤ Real.exp (-(p ^ 2 / 16)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p ^ 2 / 16))
    have hpow_exp : (1 - p ^ 2 / 8 + p * δ) ^ T ≤ Real.exp (-(p ^ 2 / 16 * (T : ℝ))) := by
      calc (1 - p ^ 2 / 8 + p * δ) ^ T
          ≤ (1 - p ^ 2 / 16) ^ T := pow_le_pow_left₀ hbase_nn hbase_le T
        _ ≤ (Real.exp (-(p ^ 2 / 16))) ^ T :=
            pow_le_pow_left₀ (by nlinarith) hexp_base T
        _ = Real.exp (-(p ^ 2 / 16 * (T : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have harg : max 0 (Real.log ((n : ℝ) / ε)) ≤ p ^ 2 / 16 * (T : ℝ) := by
      have hp2 : p ^ 2 / 16 = 1 / (64 * t ^ 2) := by simp only [p]; ring
      have hTge : 64 * t ^ 2 * max 0 (Real.log ((n : ℝ) / ε)) ≤ (T : ℝ) := by
        have hceil := Nat.le_ceil (64 * t ^ 2 * max 0 (Real.log ((n : ℝ) / ε)))
        have hsucc : (⌈64 * t ^ 2 * max 0 (Real.log ((n : ℝ) / ε))⌉₊ : ℝ) ≤ (T : ℝ) := by
          exact_mod_cast Nat.le_succ _
        linarith
      rw [hp2, show 1 / (64 * t ^ 2) * (T : ℝ) = (T : ℝ) / (64 * t ^ 2) by ring,
        le_div_iff₀ (by positivity)]
      linarith
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [Nat.cast_zero, mul_zero, zero_mul]; linarith
    · have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hexp_le : Real.exp (-(p ^ 2 / 16 * (T : ℝ))) ≤ min 1 (ε / (n : ℝ)) := by
        rw [le_min_iff]
        refine ⟨?_, ?_⟩
        · exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_left 0 (Real.log ((n : ℝ) / ε))])
        · have hlog : Real.log ((n : ℝ) / ε) ≤ p ^ 2 / 16 * (T : ℝ) :=
            (le_max_right _ _).trans harg
          calc Real.exp (-(p ^ 2 / 16 * (T : ℝ)))
              ≤ Real.exp (-Real.log ((n : ℝ) / ε)) := Real.exp_le_exp.mpr (by linarith)
            _ = ε / (n : ℝ) := by
                rw [Real.exp_neg, Real.exp_log (div_pos hn_r hε), inv_div]
      calc (1 - 0) / 2 * (n : ℝ) * (1 - p ^ 2 / 8 + p * δ) ^ T
          ≤ (1 - 0) / 2 * (n : ℝ) * Real.exp (-(p ^ 2 / 16 * (T : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow_exp (by positivity)
        _ ≤ (1 - 0) / 2 * (n : ℝ) * (ε / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hexp_le.trans (min_le_right _ _)) (by positivity)
        _ = ε / 2 := by field_simp; ring
  refine ⟨seededPolarizingGenerator p T (2 * m) g, ?_⟩
  rintro adv ⟨f, hfL1, rfl⟩
  change (seededPolarizingGenerator p T (2 * m) g).advantage (fun x => PMF.pure (f x)) ≤ ε
  rw [advantage_pure_le_iff_fools_bitVal, outputDist_seededPolarizingGenerator]
  have hf_range : ∀ b, bitVal ℝ (f b) ∈ Set.Icc (0 : ℝ) 1 := fun b => by
    cases f b <;> simp
  have hfools := fools_polarizingPRG_of_isSmallBias_geometric (ι := Fin n) hp0 hp1 hδ0 hC.le
    ht0.le hpt_lt hf_range hfL1 (D := fun _ : Fin T => (PMF.uniformOfFintype _).map g) (fun _ => hg)
  refine hfools.mono ?_
  simp only [Fintype.card_fin]
  linarith

end DeterministicPRG

/-! ### : Concrete circuit and decision-tree classes with proved Fourier `L₁` bounds -/

section ConcreteClasses

open Cslib.DecisionTree Cslib.Circuits

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- If a function ignores coordinate `i`, every Fourier coefficient containing `i` vanishes. -/
private theorem fourierCoeff_eq_zero_of_mem_of_dependsOn {f : (ι → Bool) → ℝ} {i : ι}
    (hf : ∀ x b, f (Function.update x i b) = f x) {S : Finset ι} (hi : i ∈ S) :
    fourierCoeff f S = 0 := by
  have hflip (x : ι → Bool) : f (x + Pi.single i true) = f x := by
    have hupd : x + Pi.single i true = Function.update x i (!x i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [Pi.add_apply, Bool.add_eq_xor]
      · simp [hj, Pi.add_apply]
    rw [hupd, hf]
  have h := fourierCoeff_comp_add f (Pi.single i true) S
  have hchi : chi ℝ S (Pi.single i true) = -1 := by
    rw [chi_eq_prod_signVal, ← mul_prod_erase S _ hi]
    simp only [Pi.single_eq_same, signVal_true]
    have hrest : ∏ j ∈ S.erase i, signVal ((Pi.single i true : ι → Bool) j) = 1 :=
      prod_eq_one fun j hj => by
        rw [Pi.single_eq_of_ne (mem_erase.mp hj).1]
        rfl
    rw [hrest, mul_one]
  rw [funext hflip, hchi] at h
  linarith

omit [Fintype ι] in
/-- A restricted decision tree `t.restrict (Function.update empty i (some b))` ignores coordinate
`i`. -/
private theorem eval_restrict_update_eq (t : DecisionTree ι β) (i : ι) (b : Bool)
    (x : ι → Bool) (c : Bool) :
    (t.restrict (Function.update PartialAssignment.empty i (some b))).eval
      (Function.update x i c) =
      (t.restrict (Function.update PartialAssignment.empty i (some b))).eval x := by
  rw [eval_restrict, eval_restrict]
  congr 1
  exact PartialAssignment.fill_update_of_ne_none (by simp) x c

/-- **Sharp binomial level-`k` Fourier `L₁` bound for decision trees**: for any decision tree `t`
and `[-1, 1]`-valued leaf map `g`, `L_{1, k}(g ∘ t.eval) ≤ Nat.choose t.depth k`. -/
theorem fourierL1Level_decisionTree_le (g : β → ℝ) (hg : ∀ b, |g b| ≤ 1) :
    ∀ (t : DecisionTree ι β) (k : ℕ),
      fourierL1Level k (fun x => g (t.eval x)) ≤ (t.depth.choose k : ℝ) := by
  intro t
  induction hdepth : t.depth generalizing t with
  | zero =>
    intro k
    cases t with
    | leaf b =>
      cases k with
      | zero =>
        rw [fourierL1Level_zero, Nat.choose_zero_right, Nat.cast_one]
        simpa only [eval_leaf, expect_const univ_nonempty] using hg b
      | succ k =>
        have hzero : fourierL1Level (k + 1) (fun _ : ι → Bool => g b) = 0 := by
          refine sum_eq_zero fun S hS => ?_
          have hcard : #S = k + 1 := (mem_filter.mp hS).2
          have hne : S ≠ ∅ := nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
          rw [fourierCoeff_const, ite_eq_right hne, abs_zero]
        simp only [eval_leaf, hzero]
        exact Nat.cast_nonneg _
    | node _ _ _ => simp at hdepth
  | succ d ih =>
    intro k
    cases t with
    | leaf _ => simp at hdepth
    | node i t₀ t₁ =>
      simp only [depth_node, Nat.add_right_cancel_iff] at hdepth
      let ρ₀ : PartialAssignment ι := Function.update PartialAssignment.empty i (some false)
      let ρ₁ : PartialAssignment ι := Function.update PartialAssignment.empty i (some true)
      let t₀' := t₀.restrict ρ₀
      let t₁' := t₁.restrict ρ₁
      have hd₀ : t₀'.depth ≤ d := (depth_restrict_le ρ₀ t₀).trans (by omega)
      have hd₁ : t₁'.depth ≤ d := (depth_restrict_le ρ₁ t₁).trans (by omega)
      have hle_choose (u : DecisionTree ι β) (hu : u.depth ≤ d) (m : ℕ) :
          fourierL1Level m (fun x => g (u.eval x)) ≤ (d.choose m : ℝ) := by
        obtain ⟨u', hu'd, hu'e⟩ : ∃ u' : DecisionTree ι β, u'.depth = d ∧ u'.eval = u.eval := by
          have : ∀ r : ℕ, ∀ v : DecisionTree ι β, v.depth ≤ r →
              ∃ v' : DecisionTree ι β, v'.depth = r ∧ v'.eval = v.eval := by
            intro r
            induction r with
            | zero => intro v hv; exact ⟨v, Nat.eq_zero_of_le_zero hv, rfl⟩
            | succ r ihr =>
              intro v hv
              rcases Nat.eq_or_lt_of_le hv with hEq | hLt
              · exact ⟨v, hEq, rfl⟩
              · obtain ⟨v', hv'd, hv'e⟩ := ihr v (Nat.lt_succ_iff.mp hLt)
                exact ⟨node i v' v', by simp [hv'd], funext fun x => by
                  cases x i <;> simp [hv'e]⟩
          exact this d u hu
        rw [← hu'e]
        exact ih u' hu'd m
      have h₀_dep (x : ι → Bool) (c : Bool) :
          g (t₀'.eval (Function.update x i c)) = g (t₀'.eval x) :=
        congrArg g (eval_restrict_update_eq t₀ i false x c)
      have h₁_dep (x : ι → Bool) (c : Bool) :
          g (t₁'.eval (Function.update x i c)) = g (t₁'.eval x) :=
        congrArg g (eval_restrict_update_eq t₁ i true x c)
      have hnode_eq : (fun x => g ((node i t₀ t₁).eval x)) =
          fun x => cond (x i) (g (t₁'.eval x)) (g (t₀'.eval x)) := by
        funext x
        simp only [eval_node, t₀', t₁', eval_restrict, ρ₀, ρ₁,
          PartialAssignment.fill_update_empty]
        cases hx : x i
        · simp only [Bool.cond_false]
          rw [← hx, Function.update_eq_self]
        · simp only [Bool.cond_true]
          rw [← hx, Function.update_eq_self]
      let f₀ : (ι → Bool) → ℝ := fun x => g (t₀'.eval x)
      let f₁ : (ι → Bool) → ℝ := fun x => g (t₁'.eval x)
      have hc0_zero {S : Finset ι} (hi : i ∈ S) : fourierCoeff f₀ S = 0 :=
        fourierCoeff_eq_zero_of_mem_of_dependsOn h₀_dep hi
      have hc1_zero {S : Finset ι} (hi : i ∈ S) : fourierCoeff f₁ S = 0 :=
        fourierCoeff_eq_zero_of_mem_of_dependsOn h₁_dep hi
      rw [hnode_eq, fourierL1Level]
      let lvl (m : ℕ) : Finset (Finset ι) := univ.filter fun S : Finset ι => #S = m
      change ∑ S ∈ lvl k, |fourierCoeff (fun x => cond (x i) (f₁ x) (f₀ x)) S| ≤ _
      rw [← sum_filter_add_sum_filter_not (lvl k) (fun S => i ∉ S)]
      have hnotMem :
          ∑ S ∈ (lvl k).filter (fun S => i ∉ S),
            |fourierCoeff (fun x => cond (x i) (f₁ x) (f₀ x)) S| ≤ (d.choose k : ℝ) := by
        calc ∑ S ∈ (lvl k).filter (fun S => i ∉ S),
              |fourierCoeff (fun x => cond (x i) (f₁ x) (f₀ x)) S|
            ≤ ∑ S ∈ (lvl k).filter (fun S => i ∉ S),
                (|fourierCoeff f₀ S| + |fourierCoeff f₁ S|) / 2 := by
              refine sum_le_sum fun S hS => ?_
              have hiS : i ∉ S := (mem_filter.mp hS).2
              have himem : i ∈ symmDiff {i} S := by simp [mem_symmDiff, hiS]
              rw [fourierCoeff_cond, hc0_zero himem, hc1_zero himem, sub_self, zero_div, add_zero,
                abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
          _ ≤ ∑ S ∈ lvl k, (|fourierCoeff f₀ S| + |fourierCoeff f₁ S|) / 2 :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
          _ = (fourierL1Level k f₀ + fourierL1Level k f₁) / 2 := by
              rw [fourierL1Level, fourierL1Level, ← sum_div, sum_add_distrib]
          _ ≤ ((d.choose k : ℝ) + (d.choose k : ℝ)) / 2 :=
              div_le_div_of_nonneg_right (add_le_add (hle_choose t₀' hd₀ k) (hle_choose t₁' hd₁ k))
                (by norm_num)
          _ = (d.choose k : ℝ) := by ring
      cases k with
      | zero =>
        have hempty : (lvl 0).filter (fun S => ¬ i ∉ S) = ∅ := by
          ext S
          simp only [lvl, mem_filter, mem_univ, true_and, card_eq_zero, not_not, notMem_empty,
            iff_false, not_and]
          rintro rfl
          simp
        rw [hempty, sum_empty, add_zero]
        simpa only [Nat.choose_zero_right] using hnotMem
      | succ k =>
        have hmem :
            ∑ S ∈ (lvl (k + 1)).filter (fun S => ¬ i ∉ S),
              |fourierCoeff (fun x => cond (x i) (f₁ x) (f₀ x)) S| ≤ (d.choose k : ℝ) := by
          calc ∑ S ∈ (lvl (k + 1)).filter (fun S => ¬ i ∉ S),
                |fourierCoeff (fun x => cond (x i) (f₁ x) (f₀ x)) S|
              ≤ ∑ S ∈ (lvl (k + 1)).filter (fun S => ¬ i ∉ S),
                  (|fourierCoeff f₀ (S.erase i)| + |fourierCoeff f₁ (S.erase i)|) / 2 := by
                refine sum_le_sum fun S hS => ?_
                have hiS : i ∈ S := not_not.mp (mem_filter.mp hS).2
                have hsd : symmDiff {i} S = S.erase i := by
                  ext j
                  simp only [mem_symmDiff, mem_singleton, mem_erase]
                  by_cases hj : j = i
                  · subst hj; simp [hiS]
                  · simp [hj]
                rw [fourierCoeff_cond, hc0_zero hiS, hc1_zero hiS, add_zero, zero_div, zero_add,
                  hsd, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
            _ = ∑ T ∈ (lvl k).filter (fun T => i ∉ T),
                  (|fourierCoeff f₀ T| + |fourierCoeff f₁ T|) / 2 := by
                refine sum_nbij (fun S => S.erase i) ?_ ?_ ?_ (fun _ _ => rfl)
                · intro S hS
                  have hcard : #S = k + 1 := (mem_filter.mp (mem_filter.mp hS).1).2
                  have hiS : i ∈ S := not_not.mp (mem_filter.mp hS).2
                  simp only [lvl, mem_filter, mem_univ, true_and]
                  refine ⟨?_, notMem_erase i S⟩
                  rw [card_erase_of_mem hiS, hcard]
                  omega
                · intro S₁ hS₁ S₂ hS₂ hEq
                  dsimp only at hEq
                  have hi₁ : i ∈ S₁ := not_not.mp (mem_filter.mp hS₁).2
                  have hi₂ : i ∈ S₂ := not_not.mp (mem_filter.mp hS₂).2
                  rw [← insert_erase hi₁, ← insert_erase hi₂, hEq]
                · intro T hT
                  have hcard : #T = k := (mem_filter.mp (mem_filter.mp hT).1).2
                  have hiT : i ∉ T := (mem_filter.mp hT).2
                  refine ⟨insert i T, ?_, erase_insert hiT⟩
                  simp [lvl, card_insert_of_notMem hiT, hcard]
            _ ≤ ∑ T ∈ lvl k, (|fourierCoeff f₀ T| + |fourierCoeff f₁ T|) / 2 :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
            _ = (fourierL1Level k f₀ + fourierL1Level k f₁) / 2 := by
                rw [fourierL1Level, fourierL1Level, ← sum_div, sum_add_distrib]
            _ ≤ ((d.choose k : ℝ) + (d.choose k : ℝ)) / 2 :=
                div_le_div_of_nonneg_right
                  (add_le_add (hle_choose t₀' hd₀ k) (hle_choose t₁' hd₁ k)) (by norm_num)
            _ = (d.choose k : ℝ) := by ring
        calc _ ≤ (d.choose (k + 1) : ℝ) + (d.choose k : ℝ) := add_le_add hnotMem hmem
          _ = ((d + 1).choose (k + 1) : ℝ) := by
              rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]

/-- Restrictions of a decision tree of depth `d` preserve the binomial Fourier `L₁` level bound. -/
theorem fourierL1Level_decisionTree_restrict_le (g : β → ℝ) (hg : ∀ b, |g b| ≤ 1)
    (t : DecisionTree ι β) (ρ : PartialAssignment ι) (k : ℕ) :
    fourierL1Level k (fun x => g (t.eval (ρ.fill x))) ≤ (t.depth.choose k : ℝ) := by
  have heq : (fun x => g (t.eval (ρ.fill x))) = fun x => g ((t.restrict ρ).eval x) :=
    funext fun x => congrArg g (eval_restrict ρ t x).symm
  rw [heq]
  exact (fourierL1Level_decisionTree_le g hg (t.restrict ρ) k).trans
    (by exact_mod_cast Nat.choose_le_choose k (depth_restrict_le ρ t))

/-- Elementary bound `(d.choose k : ℝ) ≤ (d : ℝ) ^ k` for all `d, k : ℕ`. -/
theorem choose_le_pow_real (d k : ℕ) : (d.choose k : ℝ) ≤ (d : ℝ) ^ k :=
  (Nat.choose_le_pow_div (α := ℝ) k d).trans
    (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k))

/-- **Polarizing PRG fooling theorem for bounded-depth decision trees**: any `T`-step polarizing
walk with `δ`-biased steps at step size `p` fools every `[-1, 1]`-valued function of a depth-`d`
decision tree with explicit error `T * δ * ((1 + p)^d - 1) + |ι| * (1 - p² / 8 + p δ)^T`. -/
theorem fools_polarizingPRG_decisionTree {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 ≤ δ)
    {T : ℕ} {D : Fin T → PMF (ι → Bool)} (hD : ∀ s, IsSmallBias δ (D s))
    (g : β → ℝ) (hg : ∀ b, |g b| ≤ 1) (t : DecisionTree ι β) :
    Fools ((PMF.piFin D).map (polarizingPRG p T))
      ((T : ℝ) * (δ * ((1 + p) ^ t.depth - 1)) +
        Fintype.card ι * (1 - p ^ 2 / 8 + p * δ) ^ T) (fun x => g (t.eval x)) := by
  have h := fools_polarizingPRG_of_oneStep_bound hp0 hp1 hδ
    (f := fun x => g (t.eval x)) (fun x => abs_le.mp (hg (t.eval x))) D
    (fun _ => δ * ((1 + p) ^ t.depth - 1))
    (fun s i => hD s {i} (singleton_nonempty i))
    (fun s u hu => by
      refine (abs_sum_mul_multilinearExt_shift_sub_le_of_isSmallBias
        (fun x => g (t.eval x)) (polarizingEnvelope_valid hu) hp0 hδ (hD s)
        (B := fun j => (t.depth.choose j : ℝ))
        (fun j _ ρ => fourierL1Level_decisionTree_restrict_le g hg t ρ j)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hδ
      have hbinom : (1 + p) ^ t.depth =
          ∑ j ∈ range (t.depth + 1), p ^ j * (t.depth.choose j : ℝ) := by
        rw [add_comm, add_pow]
        exact sum_congr rfl fun j _ => by simp only [one_pow, mul_one]
      have hsplit : ∑ j ∈ range (t.depth + 1), p ^ j * (t.depth.choose j : ℝ) =
          1 + ∑ j ∈ Icc 1 t.depth, p ^ j * (t.depth.choose j : ℝ) := by
        have hIcc : range (t.depth + 1) = insert 0 (Icc 1 t.depth) := by
          ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hIcc, sum_insert (by simp)]
        simp
      have hsub : ∑ j ∈ Icc 1 (Fintype.card ι), p ^ j * (t.depth.choose j : ℝ) ≤
          ∑ j ∈ Icc 1 t.depth, p ^ j * (t.depth.choose j : ℝ) := by
        rcases le_or_gt (Fintype.card ι) t.depth with hle | hlt
        · exact sum_le_sum_of_subset_of_nonneg
            (fun j hj => mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hle⟩)
            (fun _ _ _ => by positivity)
        · have hIcc_split : Icc 1 (Fintype.card ι) =
              Icc 1 t.depth ∪ Ioc t.depth (Fintype.card ι) := by
            ext j; simp only [mem_Icc, mem_union, mem_Ioc]; omega
          rw [hIcc_split, sum_union (by rw [disjoint_left]; intro j h1 h2; simp at h1 h2; omega)]
          have hzero : ∑ j ∈ Ioc t.depth (Fintype.card ι), p ^ j * (t.depth.choose j : ℝ) = 0 :=
            sum_eq_zero fun j hj => by
              rw [Nat.choose_eq_zero_of_lt (mem_Ioc.mp hj).1, Nat.cast_zero, mul_zero]
          rw [hzero, add_zero]
      linarith)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (1 - (-1 : ℝ)) / 2 = 1 by norm_num, one_mul] using h

/-- **Fourier `L₁` bound for restricted Boolean circuits**: if every primitive gate `op` has
spectral norm at most `2 ^ cost op`, then every restriction of a circuit output has level-`k`
Fourier `L₁` norm at most `2 ^ c.program.cost cost`. -/
theorem fourierL1Level_circuit_restrict_le {σ : Signature} {n m : ℕ}
    (c : Circuit σ n m) (I : Interpretation σ Bool) (cost : σ.Op → ℕ)
    (hgate : ∀ op, ∑ S, |fourierCoeff (fun y => signVal (I op y)) S| ≤ (2 : ℝ) ^ cost op)
    (j : Fin m) (ρ : PartialAssignment (Fin n)) (k : ℕ) :
    fourierL1Level k (fun x => signVal (c.eval I (ρ.fill x) j)) ≤
      (2 : ℝ) ^ c.program.cost cost := by
  have htail := fourierL1Level_comp_fill_le_tail k (fun x => signVal (c.eval I x j)) ρ
  have hall : fourierL1Tail k (fun x => signVal (c.eval I x j)) ≤
      ∑ S, |fourierCoeff (fun x => signVal (c.eval I x j)) S| :=
    sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
  exact htail.trans
    (hall.trans (c.sum_abs_fourierCoeff_signVal_eval_le_two_pow_cost I cost hgate j))

/-- Every De Morgan primitive operation has spectral norm at most `2 ^ 1 = 2`. -/
theorem sum_abs_fourierCoeff_deMorgan_op_le (op : Circuits.Boolean.Op) :
    ∑ S, |fourierCoeff (fun y => signVal (Circuits.Boolean.interpretation op y)) S| ≤
      (2 : ℝ) ^ (1 : ℕ) := by
  have hcard : Fintype.card (Fin (Circuits.Boolean.signature.Arity op)) ≤ 2 := by
    cases op <;> simp [Circuits.Boolean.signature]
  simpa only [pow_one] using
    sum_abs_fourierCoeff_signVal_le_two_of_card_le_two hcard
      (Circuits.Boolean.interpretation op)

/-- **Polarizing PRG fooling theorem for De Morgan Boolean circuits**: a `T`-step polarizing walk
with `δ`-biased steps at step size `p < 1` fools any De Morgan circuit `c` of size `c.size` with
explicit error `T * δ * 2 ^ c.size * (p / (1 - p)) + n * (1 - p² / 8 + p δ)^T`. -/
theorem fools_polarizingPRG_circuit {n : ℕ} {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hδ : 0 ≤ δ)
    {T : ℕ} {D : Fin T → PMF (BitString n)} (hD : ∀ s, IsSmallBias δ (D s))
    (c : Circuit Circuits.Boolean.signature n 1) :
    Fools ((PMF.piFin D).map (polarizingPRG p T))
      ((T : ℝ) * (δ * ((2 : ℝ) ^ c.size * (p / (1 - p)))) +
        (n : ℝ) * (1 - p ^ 2 / 8 + p * δ) ^ T)
      (fun x => signVal (c.eval Circuits.Boolean.interpretation x 0)) := by
  have hcost : c.program.cost (fun _ => 1) = c.size := by
    have hprog : ∀ {g : ℕ} (P : Program Circuits.Boolean.signature n g),
        P.cost (fun _ => 1) = g := by
      intro g P
      induction P with
      | empty => rfl
      | gate P line ih => rw [Program.cost_gate, ih]
    exact hprog c.program
  have hL1 : ∀ k, 1 ≤ k → ∀ ρ : PartialAssignment (Fin n),
      fourierL1Level k (fun x => signVal (c.eval Circuits.Boolean.interpretation (ρ.fill x) 0)) ≤
        (2 : ℝ) ^ c.size * (1 : ℝ) ^ k := by
    intro k _ ρ
    rw [one_pow, mul_one, ← hcost]
    exact fourierL1Level_circuit_restrict_le c Circuits.Boolean.interpretation (fun _ => 1)
      sum_abs_fourierCoeff_deMorgan_op_le 0 ρ k
  have h := fools_polarizingPRG_of_isSmallBias_geometric (ι := Fin n) hp0 hp1.le hδ
    (by positivity) zero_le_one (by simpa using hp1)
    (f := fun x => signVal (c.eval Circuits.Boolean.interpretation x 0))
    (fun x => abs_le.mp (abs_signVal _).le) hL1 hD
  simpa only [mul_one, Fintype.card_fin, show (1 - (-1 : ℝ)) / 2 = 1 by norm_num, one_mul] using h

/-! ### Concrete non-vacuity witnesses -/

/-- The 3-variable multiplexer `mux3 x = if x 0 then x 2 else x 1`, realized as a depth-2 decision
tree. -/
@[expose] def mux3Tree : DecisionTree (Fin 3) Bool :=
  DecisionTree.node 0
    (DecisionTree.node 1 (DecisionTree.leaf false) (DecisionTree.leaf true))
    (DecisionTree.node 2 (DecisionTree.leaf false) (DecisionTree.leaf true))

@[simp] theorem depth_mux3Tree : mux3Tree.depth = 2 :=
  rfl

/-- Concrete non-vacuity witness: the explicit-seed polarizing random walk PRG achieves advantage
at most `1/4` against `mux3Tree`, a concrete `3`-variable depth-`2` decision tree. -/
theorem exists_polarizingGenerator_mux3_nonvacuous :
    let T := polarizingStepCount 3 2 (1 / 4)
    let m := polarizingStepHalfSeed 3 T 1 2 (1 / 4)
    ∃ G : Cslib.Crypto.PRG.Generator (BitString (T * (2 * m))) (BitString 3),
      G.advantage (fun x => PMF.pure (mux3Tree.eval x)) ≤ 1 / 4 := by
  intro T m
  obtain ⟨G, hG⟩ := exists_polarizingGenerator_secure_of_geometric_L1 3
    (C := 1) (t := 2) (ε := 1 / 4) one_pos (by norm_num) (by norm_num)
  refine ⟨G, ?_⟩
  have h := hG (fun x => PMF.pure (mux3Tree.eval x)) ⟨mux3Tree.eval, fun j hj ρ => ?_, rfl⟩
  · exact h
  · rw [fourierL1Level_bitVal_eq_half_signVal hj]
    have hdt := fourierL1Level_decisionTree_restrict_le signVal (fun b => (abs_signVal b).le)
      mux3Tree ρ j
    rw [depth_mux3Tree] at hdt
    have hpow : (Nat.choose 2 j : ℝ) ≤ (2 : ℝ) ^ j := by
      simpa only [Nat.cast_ofNat] using choose_le_pow_real 2 j
    have hnonneg : 0 ≤ fourierL1Level j (fun x => signVal (mux3Tree.eval (ρ.fill x))) :=
      fourierL1Level_nonneg j _
    linarith

/-- The 2-input binary conjunction gate as a size-1 De Morgan Boolean circuit. -/
@[expose] def and2Circuit : Circuit Circuits.Boolean.signature 2 1 where
  size := 1
  program := Program.empty.gate ⟨Circuits.Boolean.Op.and, fun i => Wire.input i⟩
  outputs := fun _ => Wire.gate 0

@[simp] theorem eval_and2Circuit (x : BitString 2) :
    and2Circuit.eval Circuits.Boolean.interpretation x 0 = (x 0 && x 1) := by
  rfl

@[simp] theorem size_and2Circuit : and2Circuit.size = 1 :=
  rfl

/-- Concrete non-vacuity witness for Boolean circuits: the explicit-seed polarizing PRG achieves
advantage at most `1/4` against the size-1 De Morgan circuit `and2Circuit`. -/
theorem exists_polarizingGenerator_and2Circuit_nonvacuous :
    let T := polarizingStepCount 2 1 (1 / 4)
    let m := polarizingStepHalfSeed 2 T 1 1 (1 / 4)
    ∃ G : Cslib.Crypto.PRG.Generator (BitString (T * (2 * m))) (BitString 2),
      G.advantage (fun x => PMF.pure (and2Circuit.eval Circuits.Boolean.interpretation x 0)) ≤
        1 / 4 := by
  intro T m
  obtain ⟨G, hG⟩ := exists_polarizingGenerator_secure_of_geometric_L1 2
    (C := 1) (t := 1) (ε := 1 / 4) one_pos le_rfl (by norm_num)
  refine ⟨G, ?_⟩
  have h := hG (fun x => PMF.pure (and2Circuit.eval Circuits.Boolean.interpretation x 0))
    ⟨fun x => and2Circuit.eval Circuits.Boolean.interpretation x 0, fun j hj ρ => ?_, rfl⟩
  · exact h
  · rw [fourierL1Level_bitVal_eq_half_signVal hj]
    have hcirc := fourierL1Level_circuit_restrict_le and2Circuit Circuits.Boolean.interpretation
      (fun _ => 1) sum_abs_fourierCoeff_deMorgan_op_le 0 ρ j
    have hcost : and2Circuit.program.cost (fun _ => 1) = 1 := rfl
    rw [hcost, pow_one] at hcirc
    rw [one_pow, mul_one]
    linarith

end ConcreteClasses

end Cslib.Derandomization
