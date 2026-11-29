/-
Copyright (c) 2026 cslib-frontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: cslib-frontier contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.MarkovWarrenRealBounds.AlgebraicSard
public import CslibFrontier.Computability.Circuit.Arithmetic.MarkovWarrenRealBounds.MilnorThom
public import CslibFrontier.Computability.Circuit.Arithmetic.MarkovWarrenRealBounds.Warren
public import CslibFrontier.Foundations.AlgebraicGeometry.Semialgebraic
public import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Foundations.Analysis.MvPolynomial.CoordinateDerivative
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.Card
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Markov brothers derivative inequality, Warren sign-pattern bounds, and real algebraic complexity

This module collects classical real-polynomial complexity inequalities and their applications to
algebraic decision trees:

1. **Chebyshev extremality and Markov brothers' derivative bounds**:
   - The uniform supremum norm `unitIntervalSupNorm p = sup_{x ∈ [-1, 1]} |p(x)|` of a real
     polynomial `p : ℝ[X]` is attained on `[-1, 1]` (`exists_abs_eval_eq_unitIntervalSupNorm`).
   - Every monic polynomial of degree `d` satisfies `1 / 2 ^ (d - 1) ≤ unitIntervalSupNorm p`, with
     equality if and only if `p = (1 / 2 ^ (d - 1)) * T_d`
     (`one_div_two_pow_le_unitIntervalSupNorm_of_monic`,
     `unitIntervalSupNorm_eq_one_div_two_pow_iff_of_monic`).
   - Outside `(-1, 1)`, Chebyshev polynomials maximize the value and every iterated derivative of
     degree-`d` polynomials bounded on `[-1, 1]`
     (`abs_eval_iterate_derivative_le_chebyshev_mul`, `abs_eval_le_chebyshev_mul`).
   - Markov brothers' derivative inequality in supremum form:
     `unitIntervalSupNorm (derivative p) ≤ d ^ 2 * unitIntervalSupNorm p`
     (`unitIntervalSupNorm_derivative_le`), sharp at every degree `d` via `T_d`
     (`unitIntervalSupNorm_chebyshev_T`, `unitIntervalSupNorm_derivative_chebyshev_T`), together
     with the iterated derivative bound (`unitIntervalSupNorm_iterate_derivative_le`) and the
     multivariate coordinate-derivative bound on `[-1, 1]ⁿ`
     (`abs_eval_pderiv_le_sq_mul_of_cube_bound`).

2. **Milnor–Thom component bounds and Warren sign-pattern bounds** (publicly re-exported from the
   submodules `MilnorThom` and `Warren`):
   - `card_clopen_commonZeroSet_le`: real zero sets of degree-`≤ d` polynomials in `n` variables
     have at most `(2 * d + 1) ^ n` pairwise disjoint nonempty relatively clopen pieces.
   - `ncard_strictSignPatterns_le`, `ncard_strictSignPatterns_le_pow`: `s` polynomials of degree
     at most `d` in `n` variables realize at most `(3 * exp 1 * s * d / n) ^ n` strict sign
     patterns (for `1 ≤ n ≤ s`, `1 ≤ d`).
   - `ncard_signPatterns_le`, `ncard_signPatterns_le_pow`: the same family realizes at most
     `(6 * exp 1 * s * d / n) ^ n` full `{-1, 0, +1}` sign patterns (for `1 ≤ n ≤ 2 * s`, `1 ≤ d`).
   - `exists_hyperplane_family_signPatterns`: concrete non-vacuity and sharpness witness with
     axis-aligned linear forms realizing `(k + 1) ^ n` strict and `(2 * k + 1) ^ n` full sign
     patterns.

3. **Algebraic decision trees and lower bounds**:
   - `AlgebraicDecisionTree n β`: three-way sign-branching decision trees over multivariate real
     polynomials, whose output fibers are semialgebraic (`isSemialgebraic_preimage_eval`).
   - `benOr_component_bound`: any degree-`≤ d` algebraic decision tree of depth `h` deciding a
     set `W ⊆ ℝⁿ` with `M` pairwise disjoint nonempty relatively clopen pieces satisfies
     `M ≤ 3 ^ h * (2 * max d 2 + 1) ^ (n + h)`.
   - `elementDistinctness_factorial_le`, `elementDistinctness_depth_log_lower_bound`: any
     degree-`≤ d` algebraic decision tree deciding `elementDistinctness n` requires `Ω(n log n)`
     depth, paired with a concrete degree-`1` tree witness
     (`exists_algebraicDecisionTree_elementDistinctness`).
   - `warren_distinct_queries_bound`, `warren_sorting_queries_lower_bound`: Warren lower bounds
     on the number of distinct query polynomials used by an algebraic decision tree computing a
     many-valued function or a sorting permutation (`s ≥ n ^ 2 / (6 * exp 1 ^ 2 * d)`).

## Main definitions

* `Cslib.Circuits.Arithmetic.unitIntervalSupNorm`: uniform norm `sup_{x ∈ [-1, 1]} |p(x)|`.
* `Cslib.Circuits.Arithmetic.AlgebraicDecisionTree`: real algebraic decision trees with three-way
  sign tests.
* `Cslib.Circuits.Arithmetic.elementDistinctness`: the open set of injective tuples in `ℝⁿ`.

## Main results

* `Cslib.Circuits.Arithmetic.one_div_two_pow_le_unitIntervalSupNorm_of_monic`,
  `Cslib.Circuits.Arithmetic.unitIntervalSupNorm_eq_one_div_two_pow_iff_of_monic`: Chebyshev
  minimal uniform norm for monic polynomials and uniqueness of the extremal polynomial.
* `Cslib.Circuits.Arithmetic.unitIntervalSupNorm_derivative_le`,
  `Cslib.Circuits.Arithmetic.unitIntervalSupNorm_derivative_chebyshev_T`: Markov brothers'
  supremum derivative inequality and its exact tightness at every degree.
* `Cslib.Circuits.Arithmetic.abs_eval_pderiv_le_sq_mul_of_cube_bound`: multivariate coordinate
  Markov derivative bound on `[-1, 1]ⁿ`.
* `Cslib.Circuits.Arithmetic.benOr_component_bound`,
  `Cslib.Circuits.Arithmetic.elementDistinctness_depth_log_lower_bound`: Milnor–Thom / Ben-Or
  depth lower bounds for algebraic decision trees.
* `Cslib.Circuits.Arithmetic.warren_distinct_queries_bound`,
  `Cslib.Circuits.Arithmetic.warren_sorting_queries_lower_bound`: Warren lower bounds on distinct
  polynomial queries in algebraic decision trees.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Polynomial MvPolynomial Set

/-! ### Uniform norm on `[-1, 1]`, Chebyshev extremality, and Markov brothers' inequality -/

/-- The uniform supremum norm `sup_{x ∈ [-1, 1]} |p(x)|` of a univariate real polynomial `p`. -/
@[expose] noncomputable def unitIntervalSupNorm (p : ℝ[X]) : ℝ :=
  sSup ((fun x : ℝ => |p.eval x|) '' Icc (-1 : ℝ) 1)

/-- The image of `[-1, 1]` under `x ↦ |p(x)|` is bounded above. -/
private theorem bddAbove_abs_eval_unitInterval (p : ℝ[X]) :
    BddAbove ((fun x : ℝ => |p.eval x|) '' Icc (-1 : ℝ) 1) :=
  (isCompact_Icc.image (continuous_abs.comp p.continuous)).bddAbove

/-- The image of `[-1, 1]` under `x ↦ |p(x)|` is nonempty. -/
private theorem nonempty_abs_eval_unitInterval (p : ℝ[X]) :
    ((fun x : ℝ => |p.eval x|) '' Icc (-1 : ℝ) 1).Nonempty :=
  ⟨|p.eval 0|, 0, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- The supremum norm of `p` on `[-1, 1]` is attained at some point of `[-1, 1]`. -/
theorem exists_abs_eval_eq_unitIntervalSupNorm (p : ℝ[X]) :
    ∃ x ∈ Icc (-1 : ℝ) 1, |p.eval x| = unitIntervalSupNorm p := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    (continuous_abs.comp p.continuous).continuousOn
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · exact le_csSup (bddAbove_abs_eval_unitInterval p) ⟨x, hx, rfl⟩
  · refine csSup_le (nonempty_abs_eval_unitInterval p) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy

/-- Pointwise values on `[-1, 1]` are bounded by `unitIntervalSupNorm`. -/
theorem abs_eval_le_unitIntervalSupNorm (p : ℝ[X]) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |p.eval x| ≤ unitIntervalSupNorm p :=
  le_csSup (bddAbove_abs_eval_unitInterval p) ⟨x, hx, rfl⟩

/-- `unitIntervalSupNorm p` is always nonnegative. -/
theorem unitIntervalSupNorm_nonneg (p : ℝ[X]) : 0 ≤ unitIntervalSupNorm p :=
  (abs_nonneg (p.eval 0)).trans (abs_eval_le_unitIntervalSupNorm p ⟨by norm_num, by norm_num⟩)

/-- `unitIntervalSupNorm p ≤ M` holds iff `|p(x)| ≤ M` on `[-1, 1]`. -/
theorem unitIntervalSupNorm_le_iff (p : ℝ[X]) {M : ℝ} :
    unitIntervalSupNorm p ≤ M ↔ ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ M := by
  constructor
  · intro h x hx
    exact (abs_eval_le_unitIntervalSupNorm p hx).trans h
  · intro h
    refine csSup_le (nonempty_abs_eval_unitInterval p) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

/-- Positive homogeneity of `unitIntervalSupNorm` under scalar multiplication. -/
theorem unitIntervalSupNorm_C_mul (c : ℝ) (p : ℝ[X]) :
    unitIntervalSupNorm (Polynomial.C c * p) = |c| * unitIntervalSupNorm p := by
  apply le_antisymm
  · rw [unitIntervalSupNorm_le_iff]
    intro x hx
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_eval_le_unitIntervalSupNorm p hx) (abs_nonneg c)
  · obtain ⟨x, hx, hxmax⟩ := exists_abs_eval_eq_unitIntervalSupNorm p
    calc |c| * unitIntervalSupNorm p
        = |c| * |p.eval x| := by rw [hxmax]
      _ = |(Polynomial.C c * p).eval x| := by
          rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
      _ ≤ unitIntervalSupNorm (Polynomial.C c * p) :=
          abs_eval_le_unitIntervalSupNorm (Polynomial.C c * p) hx

/-- A real polynomial has zero supremum norm on `[-1, 1]` iff it is the zero polynomial. -/
theorem unitIntervalSupNorm_eq_zero_iff (p : ℝ[X]) : unitIntervalSupNorm p = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    have hinf : (Icc (-1 : ℝ) 1).Infinite := Icc_infinite (by norm_num)
    have hroots : {x : ℝ | p.eval x = 0}.Finite := Polynomial.finite_setOfPred_isRoot hp
    obtain ⟨x, hxIcc, hxne⟩ := (hinf.sdiff hroots).nonempty
    have hle : |p.eval x| ≤ 0 := h ▸ abs_eval_le_unitIntervalSupNorm p hxIcc
    exact hxne (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  · rintro rfl
    apply le_antisymm _ (unitIntervalSupNorm_nonneg 0)
    rw [unitIntervalSupNorm_le_iff]
    intro x _
    simp

/-- Every Chebyshev polynomial `T_d` has exact uniform norm `1` on `[-1, 1]`. -/
theorem unitIntervalSupNorm_chebyshev_T (d : ℕ) :
    unitIntervalSupNorm (Chebyshev.T ℝ d) = 1 := by
  apply le_antisymm
  · rw [unitIntervalSupNorm_le_iff]
    intro x hx
    exact Chebyshev.abs_eval_T_real_le_one d (abs_le.mpr hx)
  · have h1 : |(Chebyshev.T ℝ d).eval 1| ≤ unitIntervalSupNorm (Chebyshev.T ℝ d) :=
      abs_eval_le_unitIntervalSupNorm (Chebyshev.T ℝ d) ⟨by norm_num, le_rfl⟩
    simpa only [Chebyshev.T_eval_one, abs_one] using h1

/-- **Chebyshev minimal uniform norm**: every monic real polynomial of degree `d` has supremum
norm on `[-1, 1]` at least `1 / 2 ^ (d - 1)`. -/
theorem one_div_two_pow_le_unitIntervalSupNorm_of_monic {d : ℕ} {p : ℝ[X]}
    (hm : p.Monic) (hdeg : p.natDegree = d) :
    (1 : ℝ) / 2 ^ (d - 1) ≤ unitIntervalSupNorm p := by
  have hpne : p ≠ 0 := hm.ne_zero
  have hMpos : 0 < unitIntervalSupNorm p :=
    lt_of_le_of_ne (unitIntervalSupNorm_nonneg p)
      (Ne.symm ((unitIntervalSupNorm_eq_zero_iff p).not.mpr hpne))
  let q : ℝ[X] := Polynomial.C (unitIntervalSupNorm p)⁻¹ * p
  have hqdeg : q.degree ≤ d := by
    have h1 : q.degree ≤ (Polynomial.C (unitIntervalSupNorm p)⁻¹).degree + p.degree :=
      degree_mul_le _ _
    have hC : (Polynomial.C (unitIntervalSupNorm p)⁻¹).degree ≤ 0 := degree_C_le
    have hp : p.degree ≤ d := hdeg ▸ degree_le_natDegree
    exact h1.trans (by
      calc (Polynomial.C (unitIntervalSupNorm p)⁻¹).degree + p.degree
          ≤ 0 + (d : WithBot ℕ) := add_le_add hC hp
        _ = d := zero_add _)
  have hqbnd : ∀ x ∈ Icc (-1 : ℝ) 1, |q.eval x| ≤ 1 := by
    intro x hx
    dsimp only [q]
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_inv, abs_of_pos hMpos]
    exact (inv_mul_le_iff₀ hMpos).mpr (by
      rw [mul_one]
      exact abs_eval_le_unitIntervalSupNorm p hx)
  have hcoeff : q.coeff d = (unitIntervalSupNorm p)⁻¹ := by
    dsimp only [q]
    rw [Polynomial.coeff_C_mul, ← hdeg, hm.coeff_natDegree, mul_one]
  have hcheb : (unitIntervalSupNorm p)⁻¹ ≤ (2 : ℝ) ^ (d - 1) := by
    rw [← hcoeff]
    exact Chebyshev.coeff_le_of_forall_abs_le_one hqdeg hqbnd
  rw [one_div]
  exact inv_le_of_inv_le₀ hMpos hcheb

/-- The normalized Chebyshev polynomial `(1 / 2 ^ (d - 1)) * T_d` is monic of degree `d` and
attains the minimal uniform norm `1 / 2 ^ (d - 1)` on `[-1, 1]`. -/
theorem monic_chebyshev_T_unitIntervalSupNorm (d : ℕ) :
    let q : ℝ[X] := Polynomial.C ((1 : ℝ) / 2 ^ (d - 1)) * Chebyshev.T ℝ d
    q.Monic ∧ q.natDegree = d ∧ unitIntervalSupNorm q = (1 : ℝ) / 2 ^ (d - 1) := by
  intro q
  have hcpos : (0 : ℝ) < (1 : ℝ) / 2 ^ (d - 1) := by positivity
  have hdegT : (Chebyshev.T ℝ d).natDegree = d := by
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hlcT : (Chebyshev.T ℝ d).leadingCoeff = (2 : ℝ) ^ (d - 1) := by
    rw [Chebyshev.leadingCoeff_T, Int.natAbs_natCast]
  have hqdeg : q.natDegree = d := by
    dsimp only [q]
    rw [natDegree_C_mul hcpos.ne', hdegT]
  have hqmonic : q.Monic := by
    rw [Monic, leadingCoeff, hqdeg]
    dsimp only [q]
    have hcoeffT : (Chebyshev.T ℝ d).coeff d = (Chebyshev.T ℝ d).leadingCoeff := by
      rw [leadingCoeff, hdegT]
    rw [Polynomial.coeff_C_mul, hcoeffT, hlcT]
    field_simp
  have hqnorm : unitIntervalSupNorm q = (1 : ℝ) / 2 ^ (d - 1) := by
    dsimp only [q]
    rw [unitIntervalSupNorm_C_mul, abs_of_pos hcpos, unitIntervalSupNorm_chebyshev_T, mul_one]
  exact ⟨hqmonic, hqdeg, hqnorm⟩

/-- **Uniqueness of the Chebyshev extremal monic polynomial**: a monic real polynomial `p` of
degree `d` achieves `unitIntervalSupNorm p = 1 / 2 ^ (d - 1)` iff `p = (1 / 2 ^ (d - 1)) * T_d`.
-/
theorem unitIntervalSupNorm_eq_one_div_two_pow_iff_of_monic {d : ℕ} {p : ℝ[X]}
    (hm : p.Monic) (hdeg : p.natDegree = d) :
    unitIntervalSupNorm p = (1 : ℝ) / 2 ^ (d - 1) ↔
      p = Polynomial.C ((1 : ℝ) / 2 ^ (d - 1)) * Chebyshev.T ℝ d := by
  constructor
  · intro hnorm
    let q : ℝ[X] := Polynomial.C ((2 : ℝ) ^ (d - 1)) * p
    have hcpos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
    have hqdeg : q.degree ≤ d := by
      have h1 : q.degree ≤ (Polynomial.C ((2 : ℝ) ^ (d - 1))).degree + p.degree :=
        degree_mul_le _ _
      exact h1.trans (by
        calc (Polynomial.C ((2 : ℝ) ^ (d - 1))).degree + p.degree
            ≤ 0 + (d : WithBot ℕ) := add_le_add degree_C_le (hdeg ▸ degree_le_natDegree)
          _ = d := zero_add _)
    have hqbnd : ∀ x ∈ Icc (-1 : ℝ) 1, |q.eval x| ≤ 1 := by
      intro x hx
      dsimp only [q]
      rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos hcpos]
      have hpx : |p.eval x| ≤ (1 : ℝ) / 2 ^ (d - 1) :=
        hnorm ▸ abs_eval_le_unitIntervalSupNorm p hx
      calc (2 : ℝ) ^ (d - 1) * |p.eval x|
          ≤ (2 : ℝ) ^ (d - 1) * ((1 : ℝ) / 2 ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left hpx hcpos.le
        _ = 1 := by field_simp
    have hqcoeff : q.coeff d = (2 : ℝ) ^ (d - 1) := by
      dsimp only [q]
      rw [Polynomial.coeff_C_mul, ← hdeg, hm.coeff_natDegree, mul_one]
    have hqeq : q = Chebyshev.T ℝ d :=
      (Chebyshev.coeff_eq_iff_of_forall_abs_le_one hqdeg hqbnd).mp hqcoeff
    calc p = Polynomial.C ((1 : ℝ) / 2 ^ (d - 1)) * q := by
          dsimp only [q]
          rw [← mul_assoc, ← map_mul]
          have h1 : (1 : ℝ) / 2 ^ (d - 1) * 2 ^ (d - 1) = 1 := by field_simp
          rw [h1, map_one, one_mul]
      _ = Polynomial.C ((1 : ℝ) / 2 ^ (d - 1)) * Chebyshev.T ℝ d := by rw [hqeq]
  · rintro rfl
    exact (monic_chebyshev_T_unitIntervalSupNorm d).2.2

/-- Iterated derivative of the reflection `p.comp (-X)`. -/
private theorem iterate_derivative_comp_neg_X (p : ℝ[X]) :
    ∀ k : ℕ, (derivative^[k] (p.comp (-Polynomial.X))) =
      Polynomial.C ((-1 : ℝ) ^ k) * (derivative^[k] p).comp (-Polynomial.X)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_derivative_comp_neg_X p k, derivative_C_mul,
      derivative_comp, derivative_neg, derivative_X, Function.iterate_succ_apply',
      pow_succ, map_mul, map_neg, map_one]
    ring

/-- **Chebyshev exterior and boundary iterated-derivative extremality**: for any real polynomial
`p` of degree at most `d` and any `x` with `1 ≤ |x|`, every `k`-th derivative satisfies
`|p⁽ᵏ⁾(x)| ≤ T_d⁽ᵏ⁾(|x|) * unitIntervalSupNorm p`. -/
theorem abs_eval_iterate_derivative_le_chebyshev_mul {d k : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d) {x : ℝ} (hx : 1 ≤ |x|) :
    |(derivative^[k] p).eval x| ≤
      (derivative^[k] (Chebyshev.T ℝ d)).eval |x| * unitIntervalSupNorm p := by
  by_cases hp0 : p = 0
  · subst hp0
    have h0 : derivative^[k] (0 : ℝ[X]) = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, derivative_zero]
    simp [h0, (unitIntervalSupNorm_eq_zero_iff 0).mpr rfl]
  have hMpos : 0 < unitIntervalSupNorm p :=
    lt_of_le_of_ne (unitIntervalSupNorm_nonneg p)
      (Ne.symm ((unitIntervalSupNorm_eq_zero_iff p).not.mpr hp0))
  have hbound_pos : ∀ (q : ℝ[X]), q.natDegree ≤ d →
      (∀ y ∈ Icc (-1 : ℝ) 1, |q.eval y| ≤ 1) →
      ∀ y : ℝ, 1 ≤ y → |(derivative^[k] q).eval y| ≤ (derivative^[k] (Chebyshev.T ℝ d)).eval y := by
    intro q hqdeg hqbnd y hy
    rw [abs_le]
    have hdeg1 : q.degree ≤ d := degree_le_natDegree.trans (Nat.cast_le.mpr hqdeg)
    have hdeg2 : (-q).degree ≤ d := by
      rw [degree_neg]
      exact hdeg1
    have hneg : derivative^[k] (-q) = -(derivative^[k] q) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, derivative_neg,
          Function.iterate_succ_apply']
    have h1 := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := k) hy hdeg1 hqbnd
    have h2 := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := k) hy hdeg2
      (fun z hz => by simpa only [eval_neg, abs_neg] using hqbnd z hz)
    rw [hneg, eval_neg] at h2
    exact ⟨by linarith, h1⟩
  let q : ℝ[X] := Polynomial.C (unitIntervalSupNorm p)⁻¹ * p
  have hqdeg : q.natDegree ≤ d := (natDegree_C_mul_le _ _).trans hp
  have hqbnd : ∀ y ∈ Icc (-1 : ℝ) 1, |q.eval y| ≤ 1 := by
    intro y hy
    dsimp only [q]
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_inv, abs_of_pos hMpos]
    exact (inv_mul_le_iff₀ hMpos).mpr (by
      rw [mul_one]
      exact abs_eval_le_unitIntervalSupNorm p hy)
  have hqderiv : ∀ y : ℝ, (derivative^[k] q).eval y =
      (unitIntervalSupNorm p)⁻¹ * (derivative^[k] p).eval y := by
    intro y
    have hdk : ∀ m : ℕ,
        derivative^[m] q = Polynomial.C (unitIntervalSupNorm p)⁻¹ * derivative^[m] p := by
      intro m
      dsimp only [q]
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, derivative_C_mul,
          Function.iterate_succ_apply']
    rw [hdk k, Polynomial.eval_mul, Polynomial.eval_C]
  have hstep : |(derivative^[k] q).eval x| ≤ (derivative^[k] (Chebyshev.T ℝ d)).eval |x| := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx ⊢
      exact hbound_pos q hqdeg hqbnd x hx
    · rw [abs_of_neg hx0] at hx ⊢
      let q' : ℝ[X] := q.comp (-Polynomial.X)
      have hq'deg : q'.natDegree ≤ d := by
        dsimp only [q']
        rwa [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
      have hq'bnd : ∀ y ∈ Icc (-1 : ℝ) 1, |q'.eval y| ≤ 1 := fun y hy => by
        dsimp only [q']
        rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
        exact hqbnd (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hres := hbound_pos q' hq'deg hq'bnd (-x) hx
      dsimp only [q'] at hres
      rw [iterate_derivative_comp_neg_X, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_neg,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hres
      exact hres
  rw [hqderiv, abs_mul, abs_inv, abs_of_pos hMpos] at hstep
  simpa only [mul_comm] using (inv_mul_le_iff₀ hMpos).mp hstep

/-- **Chebyshev exterior growth bound**: for any real polynomial `p` of degree at most `d` and any
`x` with `1 ≤ |x|`, `|p(x)| ≤ T_d(|x|) * unitIntervalSupNorm p`. -/
theorem abs_eval_le_chebyshev_mul {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) {x : ℝ}
    (hx : 1 ≤ |x|) :
    |p.eval x| ≤ (Chebyshev.T ℝ d).eval |x| * unitIntervalSupNorm p :=
  abs_eval_iterate_derivative_le_chebyshev_mul (k := 0) hp hx

/-- **Markov brothers' derivative inequality (supremum form)**: every real polynomial `p` of degree
at most `d` satisfies `sup_{[-1, 1]} |p'(x)| ≤ d ^ 2 * sup_{[-1, 1]} |p(x)|`. -/
theorem unitIntervalSupNorm_derivative_le {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    unitIntervalSupNorm (derivative p) ≤ (d : ℝ) ^ 2 * unitIntervalSupNorm p := by
  rw [unitIntervalSupNorm_le_iff]
  intro x hx
  exact Polynomial.abs_eval_derivative_le_sq_mul hp
    (fun y hy => abs_eval_le_unitIntervalSupNorm p hy) hx

/-- **Tightness of Markov's inequality**: for every degree `d`, the Chebyshev polynomial `T_d`
satisfies `sup_{[-1, 1]} |T_d'(x)| = d ^ 2 = d ^ 2 * sup_{[-1, 1]} |T_d(x)|`. -/
theorem unitIntervalSupNorm_derivative_chebyshev_T (d : ℕ) :
    unitIntervalSupNorm (derivative (Chebyshev.T ℝ d)) = (d : ℝ) ^ 2 := by
  have hdeg : (Chebyshev.T ℝ d).natDegree ≤ d := by
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  apply le_antisymm
  · simpa only [unitIntervalSupNorm_chebyshev_T, mul_one] using
      unitIntervalSupNorm_derivative_le hdeg
  · have h1 : |(derivative (Chebyshev.T ℝ d)).eval 1| ≤
        unitIntervalSupNorm (derivative (Chebyshev.T ℝ d)) :=
      abs_eval_le_unitIntervalSupNorm _ ⟨by norm_num, le_rfl⟩
    rw [Chebyshev.derivative_T_eval_one, abs_of_nonneg (by positivity)] at h1
    exact_mod_cast h1

private theorem natDegree_iterate_derivative_le :
    ∀ (k : ℕ) (p : ℝ[X]), (derivative^[k] p).natDegree ≤ p.natDegree - k
  | 0, p => by simp
  | k + 1, p => by
    rw [Function.iterate_succ_apply']
    have h1 := natDegree_derivative_le (derivative^[k] p)
    have h2 := natDegree_iterate_derivative_le k p
    omega

/-- **Iterated Markov derivative inequality**: for every real polynomial `p` of degree at most `d`
and every derivative order `k`,
`sup_{[-1, 1]} |p⁽ᵏ⁾(x)| ≤ (∏ j < k, (d - j) ^ 2) * sup_{[-1, 1]} |p(x)|`. -/
theorem unitIntervalSupNorm_iterate_derivative_le {d : ℕ} :
    ∀ (k : ℕ) {p : ℝ[X]}, p.natDegree ≤ d →
      unitIntervalSupNorm (derivative^[k] p) ≤
        (∏ j ∈ Finset.range k, ((d - j : ℕ) : ℝ) ^ 2) * unitIntervalSupNorm p
  | 0, p, _ => by simp
  | k + 1, p, hp => by
    rw [Function.iterate_succ_apply', Finset.prod_range_succ]
    have hdegk : (derivative^[k] p).natDegree ≤ d - k :=
      (natDegree_iterate_derivative_le k p).trans (Nat.sub_le_sub_right hp k)
    have hstep := unitIntervalSupNorm_derivative_le hdegk
    have hih := unitIntervalSupNorm_iterate_derivative_le k hp
    calc unitIntervalSupNorm (derivative (derivative^[k] p))
        ≤ ((d - k : ℕ) : ℝ) ^ 2 * unitIntervalSupNorm (derivative^[k] p) := hstep
      _ ≤ ((d - k : ℕ) : ℝ) ^ 2 *
            ((∏ j ∈ Finset.range k, ((d - j : ℕ) : ℝ) ^ 2) * unitIntervalSupNorm p) :=
          mul_le_mul_of_nonneg_left hih (sq_nonneg _)
      _ = (∏ j ∈ Finset.range k, ((d - j : ℕ) : ℝ) ^ 2) * ((d - k : ℕ) : ℝ) ^ 2 *
            unitIntervalSupNorm p := by ring

/-- **Multivariate Markov coordinate-derivative inequality on `[-1, 1]ⁿ`**: a multivariate real
polynomial `f` of total degree at most `d` bounded in absolute value by `M` on `[-1, 1]ⁿ` has
every partial derivative bounded by `d ^ 2 * M` on `[-1, 1]ⁿ`. -/
theorem abs_eval_pderiv_le_sq_mul_of_cube_bound {n d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.totalDegree ≤ d) {M : ℝ}
    (hM : ∀ y : Fin n → ℝ, (∀ j, y j ∈ Icc (-1 : ℝ) 1) → |eval y f| ≤ M)
    {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Icc (-1 : ℝ) 1) (i : Fin n) :
    |eval x (pderiv i f)| ≤ (d : ℝ) ^ 2 * M := by
  classical
  let q : ℝ[X] := eval₂ Polynomial.C (fun j => if j = i then Polynomial.X else Polynomial.C (x j)) f
  have hqeval : ∀ t : ℝ, q.eval t = eval (Function.update x i t) f := by
    intro t
    have hgen : ∀ g : MvPolynomial (Fin n) ℝ,
        (eval₂ Polynomial.C
            (fun j => if j = i then Polynomial.X else Polynomial.C (x j)) g).eval t =
          MvPolynomial.eval (Function.update x i t) g := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
      | mul_X p j hp =>
        by_cases hji : j = i
        · subst hji
          simp [hp]
        · simp [hp, hji]
    exact hgen f
  have hqdeg : q.natDegree ≤ d := by
    have hsum : q = ∑ m ∈ f.support,
        Polynomial.C (f.coeff m) *
          ∏ j ∈ Finset.univ, (if j = i then Polynomial.X else Polynomial.C (x j)) ^ m j := by
      dsimp only [q]
      rw [eval₂_eq']
    rw [hsum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, fun m hm => ?_⟩
    have hmdeg : ∑ j : Fin n, m j ≤ d := by
      have hle := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hle
      exact hle.trans hf
    have hprod : (∏ j : Fin n,
        (if j = i then Polynomial.X else Polynomial.C (x j)) ^ m j).natDegree ≤ m i := by
      have hfactor : ∀ j : Fin n,
          ((if j = i then Polynomial.X else Polynomial.C (x j)) ^ m j).natDegree ≤
            if j = i then m i else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji
          simp only [ite_true]
          exact Polynomial.natDegree_X_pow_le (m j)
        · simp only [hji, ite_false]
          rw [← map_pow]
          exact (Polynomial.natDegree_C _).le
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hfactor j).trans_eq ?_
      simp
    have hmi : m i ≤ ∑ j : Fin n, m j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
    exact ((Polynomial.natDegree_C_mul_le _ _).trans hprod).trans (hmi.trans hmdeg)
  have hqderiv : (derivative q).eval (x i) = eval x (pderiv i f) := by
    have h1 : HasDerivAt (fun t => q.eval t) ((derivative q).eval (x i)) (x i) := q.hasDerivAt (x i)
    have h2 : HasDerivAt (fun t => eval (Function.update x i t) f) (eval x (pderiv i f)) (x i) :=
      MvPolynomial.hasDerivAt_eval_update f x i
    have hfun : (fun t => q.eval t) = (fun t => eval (Function.update x i t) f) := funext hqeval
    rw [hfun] at h1
    exact h1.unique h2
  rw [← hqderiv]
  refine Polynomial.abs_eval_derivative_le_sq_mul hqdeg (fun y hy => ?_) (hx i)
  rw [hqeval y]
  refine hM (Function.update x i y) fun j => ?_
  by_cases hji : j = i
  · subst hji
    simpa only [Function.update_self] using hy
  · simpa only [Function.update_of_ne hji] using hx j

/-! ### Algebraic decision trees and lower bounds -/

/-- An **algebraic decision tree** over `n` real variables with outputs in `β`: each leaf returns a
value in `β`, and each internal node evaluates a polynomial `poly : MvPolynomial (Fin n) ℝ` and
branches three ways according to the sign of `poly(x)` (`< 0`, `= 0`, `> 0`). -/
inductive AlgebraicDecisionTree (n : ℕ) (β : Type*) where
  /-- A leaf outputting `out`. -/
  | leaf (out : β)
  /-- Query `poly` and branch on `< 0`, `= 0`, or `> 0`. -/
  | branch (poly : MvPolynomial (Fin n) ℝ)
      (lt eq gt : AlgebraicDecisionTree n β)

namespace AlgebraicDecisionTree

variable {n : ℕ} {β : Type*}

/-- Evaluate an algebraic decision tree on an input `x : Fin n → ℝ`. -/
@[expose] noncomputable def eval : AlgebraicDecisionTree n β → (Fin n → ℝ) → β
  | leaf out, _ => out
  | branch p lt eq gt, x =>
    match SignType.sign (MvPolynomial.eval x p) with
    | SignType.neg => lt.eval x
    | SignType.zero => eq.eval x
    | SignType.pos => gt.eval x

/-- The depth (height) of an algebraic decision tree. -/
@[expose] def depth : AlgebraicDecisionTree n β → ℕ
  | leaf _ => 0
  | branch _ lt eq gt => max (max lt.depth eq.depth) gt.depth + 1

/-- The number of leaves of an algebraic decision tree. -/
@[expose] def leafCount : AlgebraicDecisionTree n β → ℕ
  | leaf _ => 1
  | branch _ lt eq gt => lt.leafCount + eq.leafCount + gt.leafCount

/-- The maximum total degree of all query polynomials in an algebraic decision tree. -/
@[expose] noncomputable def maxDegree : AlgebraicDecisionTree n β → ℕ
  | leaf _ => 0
  | branch p lt eq gt => max p.totalDegree (max (max lt.maxDegree eq.maxDegree) gt.maxDegree)

/-- The finite set of distinct query polynomials appearing in an algebraic decision tree. -/
@[expose] noncomputable def querySet : AlgebraicDecisionTree n β → Finset (MvPolynomial (Fin n) ℝ)
  | leaf _ => ∅
  | branch p lt eq gt => by
      classical
      exact insert p (lt.querySet ∪ eq.querySet ∪ gt.querySet)

/-- An algebraic decision tree computes `f` if it agrees with `f` on every input. -/
@[expose] def Computes (t : AlgebraicDecisionTree n β) (f : (Fin n → ℝ) → β) : Prop :=
  ∀ x, t.eval x = f x

/-- A Boolean algebraic decision tree decides a subset `W ⊆ ℝⁿ`. -/
@[expose] def Decides (t : AlgebraicDecisionTree n Bool) (W : Set (Fin n → ℝ)) : Prop :=
  ∀ x, t.eval x = true ↔ x ∈ W

/-- Every algebraic decision tree has at most `3 ^ depth` leaves. -/
theorem leafCount_le_three_pow_depth (t : AlgebraicDecisionTree n β) :
    t.leafCount ≤ 3 ^ t.depth := by
  induction t with
  | leaf _ => simp [leafCount, depth]
  | branch _ lt eq gt ihlt iheq ihgt =>
    simp only [leafCount, depth]
    set m := max (max lt.depth eq.depth) gt.depth
    have h1 : lt.leafCount ≤ 3 ^ m :=
      ihlt.trans (Nat.pow_le_pow_right (by omega) ((le_max_left _ _).trans (le_max_left _ _)))
    have h2 : eq.leafCount ≤ 3 ^ m :=
      iheq.trans (Nat.pow_le_pow_right (by omega) ((le_max_right _ _).trans (le_max_left _ _)))
    have h3 : gt.leafCount ≤ 3 ^ m :=
      ihgt.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    rw [pow_succ]
    omega

/-- Every output fiber `{x | t.eval x = b}` of an algebraic decision tree is semialgebraic. -/
theorem isSemialgebraic_preimage_eval (t : AlgebraicDecisionTree n β) (b : β) :
    Cslib.IsSemialgebraic {x : Fin n → ℝ | t.eval x = b} := by
  induction t with
  | leaf out =>
    by_cases h : out = b
    · subst h
      simpa only [eval, eq_self_iff_true, Set.ofPred_true] using Cslib.IsSemialgebraic.univ
    · simpa only [eval, h, Set.ofPred_false] using Cslib.IsSemialgebraic.empty
  | branch p lt eq gt ihlt iheq ihgt =>
    have hset : {x : Fin n → ℝ | (branch p lt eq gt).eval x = b} =
        ({x | MvPolynomial.eval x p < 0} ∩ {x | lt.eval x = b}) ∪
        ({x | MvPolynomial.eval x p = 0} ∩ {x | eq.eval x = b}) ∪
        ({x | 0 < MvPolynomial.eval x p} ∩ {x | gt.eval x = b}) := by
      ext x
      simp only [eval, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      rcases lt_trichotomy (MvPolynomial.eval x p) 0 with hneg | hzero | hpos
      · rw [sign_neg hneg]
        simp [hneg, hneg.ne, not_lt.mpr hneg.le]
      · rw [hzero, sign_zero]
        simp
      · rw [sign_pos hpos]
        simp [hpos, hpos.ne', not_lt.mpr hpos.le]
    rw [hset]
    have hlt : Cslib.IsSemialgebraic {x : Fin n → ℝ | MvPolynomial.eval x p < 0} := by
      simpa only [map_zero] using Cslib.IsSemialgebraic.setOf_lt p (0 : MvPolynomial (Fin n) ℝ)
    have heq : Cslib.IsSemialgebraic {x : Fin n → ℝ | MvPolynomial.eval x p = 0} :=
      Cslib.IsSemialgebraic.setOf_eq_zero p
    have hgt : Cslib.IsSemialgebraic {x : Fin n → ℝ | 0 < MvPolynomial.eval x p} :=
      Cslib.IsSemialgebraic.setOf_pos p
    exact ((hlt.inter ihlt).union (heq.inter iheq)).union (hgt.inter ihgt)

/-- The list of `(path, output)` pairs for all root-to-leaf paths in `t`. -/
private def leafPaths : AlgebraicDecisionTree n β →
    List (List (MvPolynomial (Fin n) ℝ × SignType) × β)
  | leaf out => [([], out)]
  | branch p lt eq gt =>
    (lt.leafPaths.map fun c => ((p, SignType.neg) :: c.1, c.2)) ++
    (eq.leafPaths.map fun c => ((p, SignType.zero) :: c.1, c.2)) ++
    (gt.leafPaths.map fun c => ((p, SignType.pos) :: c.1, c.2))

private theorem length_leafPaths (t : AlgebraicDecisionTree n β) :
    t.leafPaths.length = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | branch _ lt eq gt ihlt iheq ihgt =>
    simp only [leafPaths, leafCount, List.length_append, List.length_map, ihlt, iheq, ihgt]

private theorem leafPaths_depth_le (t : AlgebraicDecisionTree n β) :
    ∀ c ∈ t.leafPaths, c.1.length ≤ t.depth := by
  induction t with
  | leaf _ =>
    intro c hc
    simp only [leafPaths, List.mem_singleton] at hc
    subst hc
    simp [depth]
  | branch p lt eq gt ihlt iheq ihgt =>
    intro c hc
    simp only [leafPaths, List.mem_append, List.mem_map] at hc
    rcases hc with (⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩) | ⟨c', hc', rfl⟩
    · simp only [List.length_cons, depth]
      have := ihlt c' hc'
      omega
    · simp only [List.length_cons, depth]
      have := iheq c' hc'
      omega
    · simp only [List.length_cons, depth]
      have := ihgt c' hc'
      omega

private theorem leafPaths_degree_le (t : AlgebraicDecisionTree n β) :
    ∀ c ∈ t.leafPaths, ∀ q ∈ c.1, q.1.totalDegree ≤ t.maxDegree := by
  induction t with
  | leaf _ =>
    intro c hc q hq
    simp only [leafPaths, List.mem_singleton] at hc
    subst hc
    simp at hq
  | branch p lt eq gt ihlt iheq ihgt =>
    intro c hc q hq
    simp only [leafPaths, List.mem_append, List.mem_map] at hc
    rcases hc with (⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩) | ⟨c', hc', rfl⟩
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact le_max_left _ _
      · exact (ihlt c' hc' q hq').trans
          (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact le_max_left _ _
      · exact (iheq c' hc' q hq').trans
          (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact le_max_left _ _
      · exact (ihgt c' hc' q hq').trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The sign-condition region cut out by a root-to-leaf constraint list. -/
private noncomputable def pathRegion (L : List (MvPolynomial (Fin n) ℝ × SignType)) :
    Set (Fin n → ℝ) :=
  {x | ∀ c ∈ L, SignType.sign (MvPolynomial.eval x c.1) = c.2}

private theorem exists_mem_leafPaths (t : AlgebraicDecisionTree n β) (x : Fin n → ℝ) :
    ∃ c ∈ t.leafPaths, x ∈ pathRegion c.1 ∧ t.eval x = c.2 := by
  induction t with
  | leaf out =>
    exact ⟨([], out), by simp [leafPaths], fun _ h => by simp at h, rfl⟩
  | branch p lt eq gt ihlt iheq ihgt =>
    cases hsign : SignType.sign (MvPolynomial.eval x p) with
    | neg =>
      obtain ⟨c, hc, hreg, hev⟩ := ihlt
      refine ⟨((p, SignType.neg) :: c.1, c.2), ?_, ?_, ?_⟩
      · simp only [leafPaths, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl ⟨c, hc, rfl⟩)
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact hsign
        · exact hreg q hq'
      · simp only [eval, hsign]
        exact hev
    | zero =>
      obtain ⟨c, hc, hreg, hev⟩ := iheq
      refine ⟨((p, SignType.zero) :: c.1, c.2), ?_, ?_, ?_⟩
      · simp only [leafPaths, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨c, hc, rfl⟩)
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact hsign
        · exact hreg q hq'
      · simp only [eval, hsign]
        exact hev
    | pos =>
      obtain ⟨c, hc, hreg, hev⟩ := ihgt
      refine ⟨((p, SignType.pos) :: c.1, c.2), ?_, ?_, ?_⟩
      · simp only [leafPaths, List.mem_append, List.mem_map]
        exact Or.inr ⟨c, hc, rfl⟩
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact hsign
        · exact hreg q hq'
      · simp only [eval, hsign]
        exact hev

private theorem eval_eq_of_mem_leafPaths (t : AlgebraicDecisionTree n β) :
    ∀ c ∈ t.leafPaths, ∀ x ∈ pathRegion c.1, t.eval x = c.2 := by
  induction t with
  | leaf out =>
    intro c hc x _
    simp only [leafPaths, List.mem_singleton] at hc
    subst hc
    rfl
  | branch p lt eq gt ihlt iheq ihgt =>
    intro c hc x hx
    simp only [leafPaths, List.mem_append, List.mem_map] at hc
    rcases hc with (⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩) | ⟨c', hc', rfl⟩
    · have hp : SignType.sign (MvPolynomial.eval x p) = SignType.neg :=
        hx (p, SignType.neg) (List.mem_cons_self ..)
      have hx' : x ∈ pathRegion c'.1 := fun q hq => hx q (List.mem_cons_of_mem _ hq)
      simp only [eval, hp]
      exact ihlt c' hc' x hx'
    · have hp : SignType.sign (MvPolynomial.eval x p) = SignType.zero :=
        hx (p, SignType.zero) (List.mem_cons_self ..)
      have hx' : x ∈ pathRegion c'.1 := fun q hq => hx q (List.mem_cons_of_mem _ hq)
      simp only [eval, hp]
      exact iheq c' hc' x hx'
    · have hp : SignType.sign (MvPolynomial.eval x p) = SignType.pos :=
        hx (p, SignType.pos) (List.mem_cons_self ..)
      have hx' : x ∈ pathRegion c'.1 := fun q hq => hx q (List.mem_cons_of_mem _ hq)
      simp only [eval, hp]
      exact ihgt c' hc' x hx'

/-- Ben-Or's slack-variable Milnor–Thom bound for a single leaf region: at most
`(2 * max d 2 + 1) ^ (n + L.length)` pairwise disjoint clopen subsets of `W` can meet a leaf
region `pathRegion L ⊆ W` defined by polynomials of total degree at most `d`. -/
private theorem card_clopen_meet_pathRegion_le {d r : ℕ} {W : Set (Fin n → ℝ)}
    (L : List (MvPolynomial (Fin n) ℝ × SignType)) (hdeg : ∀ c ∈ L, c.1.totalDegree ≤ d)
    (hsub : pathRegion L ⊆ W)
    (C : Fin r → Set W) (hClopen : ∀ a, IsClopen (C a))
    (hDisj : Pairwise fun a b => Disjoint (C a) (C b))
    (hMeet : ∀ a : Fin r, ∃ x : W, x ∈ C a ∧ x.1 ∈ pathRegion L) :
    r ≤ (2 * max d 2 + 1) ^ (n + L.length) := by
  classical
  let k := L.length
  choose x hxC hxreg using hMeet
  -- Choose `ε > 0` strictly below all nonzero `|(L.get j).1(x a)|`.
  let vals : Finset ℝ :=
    (Finset.univ.biUnion fun a : Fin r =>
      Finset.univ.image fun j : Fin k => |MvPolynomial.eval (x a).1 (L.get j).1|).filter (0 < ·)
  have hexε : ∃ ε : ℝ, 0 < ε ∧
      ∀ (a : Fin r) (j : Fin k), (L.get j).2 ≠ SignType.zero →
        ε < |MvPolynomial.eval (x a).1 (L.get j).1| := by
    have hnz : ∀ (a : Fin r) (j : Fin k), (L.get j).2 ≠ SignType.zero →
        MvPolynomial.eval (x a).1 (L.get j).1 ≠ 0 := by
      intro a j hσ h0
      have hs := hxreg a (L.get j) (List.get_mem L j)
      rw [h0, sign_zero] at hs
      exact hσ hs.symm
    by_cases hne : vals.Nonempty
    · let m := vals.min' hne
      have hmpos : 0 < m := (Finset.mem_filter.mp (Finset.min'_mem vals hne)).2
      refine ⟨m / 2, by positivity, fun a j hσ => ?_⟩
      have hmem : |MvPolynomial.eval (x a).1 (L.get j).1| ∈ vals :=
        Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩, abs_pos.mpr (hnz a j hσ)⟩
      have hle : m ≤ |MvPolynomial.eval (x a).1 (L.get j).1| := Finset.min'_le vals _ hmem
      linarith
    · refine ⟨1, zero_lt_one, fun a j hσ => ?_⟩
      exact absurd ⟨|MvPolynomial.eval (x a).1 (L.get j).1|,
        Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩, abs_pos.mpr (hnz a j hσ)⟩⟩ hne
  obtain ⟨ε, hεpos, hεlt⟩ := hexε
  -- Build the slack-variable polynomial `F` in `n + k` variables.
  let liftX (q : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin (n + k)) ℝ :=
    rename (Fin.castAdd k) q
  let slack (j : Fin k) : MvPolynomial (Fin (n + k)) ℝ := X (Fin.natAdd n j)
  let base (j : Fin k) : MvPolynomial (Fin (n + k)) ℝ :=
    match (L.get j).2 with
    | SignType.zero => liftX (L.get j).1
    | SignType.pos => liftX (L.get j).1 - MvPolynomial.C ε - slack j ^ 2
    | SignType.neg => -liftX (L.get j).1 - MvPolynomial.C ε - slack j ^ 2
  let F : MvPolynomial (Fin (n + k)) ℝ := ∑ j : Fin k, base j ^ 2
  have hFeval : ∀ z : Fin (n + k) → ℝ, MvPolynomial.eval z F =
      ∑ j : Fin k, (MvPolynomial.eval z (base j)) ^ 2 := by
    intro z
    simp [F]
  have hFnonneg : ∀ z : Fin (n + k) → ℝ, 0 ≤ MvPolynomial.eval z F := fun z => by
    rw [hFeval]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hneg_deg : ∀ q : MvPolynomial (Fin (n + k)) ℝ, (-q).totalDegree ≤ q.totalDegree := by
    intro q
    rw [neg_eq_neg_one_mul]
    have h1 : (-1 : MvPolynomial (Fin (n + k)) ℝ) = MvPolynomial.C (-1 : ℝ) := by simp
    rw [h1]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])
  have hbase_deg : ∀ j : Fin k, (base j).totalDegree ≤ max d 2 := by
    intro j
    have hqdeg : (liftX (L.get j).1).totalDegree ≤ d :=
      (totalDegree_rename_le _ _).trans (hdeg (L.get j) (List.get_mem L j))
    have hslack : (slack j ^ 2).totalDegree ≤ 2 :=
      (totalDegree_pow (slack j) 2).trans
        (by simpa only [mul_one] using
          Nat.mul_le_mul_left 2 (totalDegree_X_le (R := ℝ) (Fin.natAdd n j)))
    dsimp only [base]
    cases (L.get j).2 <;> dsimp only
    · exact hqdeg.trans (le_max_left _ _)
    · rw [sub_eq_add_neg, sub_eq_add_neg]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_add _ _).trans
          (max_le ((hneg_deg _).trans (hqdeg.trans (le_max_left _ _)))
            ((hneg_deg _).trans (by rw [totalDegree_C]; omega)))
      · exact (hneg_deg _).trans (hslack.trans (le_max_right _ _))
    · rw [sub_eq_add_neg, sub_eq_add_neg]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_add _ _).trans
          (max_le (hqdeg.trans (le_max_left _ _))
            ((hneg_deg _).trans (by rw [totalDegree_C]; omega)))
      · exact (hneg_deg _).trans (hslack.trans (le_max_right _ _))
  have hFdeg : F.totalDegree ≤ 2 * max d 2 + 1 := by
    have hle : F.totalDegree ≤ 2 * max d 2 :=
      totalDegree_finsetSum_le fun j _ =>
        (totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 (hbase_deg j))
    omega
  have hzero_mem : ∀ z : Fin (n + k) → ℝ, MvPolynomial.eval z F = 0 →
      (fun i : Fin n => z (Fin.castAdd k i)) ∈ pathRegion L := by
    intro z hz c hc
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
    rw [hFeval, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hz
    have hbj : MvPolynomial.eval z (base j) = 0 := sq_eq_zero_iff.mp (hz j (Finset.mem_univ j))
    have hlift : MvPolynomial.eval z (liftX (L.get j).1) =
        MvPolynomial.eval (fun i : Fin n => z (Fin.castAdd k i)) (L.get j).1 := by
      simp [liftX, eval_rename, Function.comp_def]
    dsimp only [base] at hbj
    cases hσ : (L.get j).2
    · rw [hσ] at hbj
      dsimp only at hbj
      rw [hlift] at hbj
      rw [hbj, sign_zero]
      rfl
    · rw [hσ] at hbj
      dsimp only at hbj
      simp only [map_sub, map_neg, MvPolynomial.eval_C, map_pow, slack,
        MvPolynomial.eval_X, hlift] at hbj
      have hneg : MvPolynomial.eval (fun i => z (Fin.castAdd k i)) (L.get j).1 < 0 := by
        nlinarith [sq_nonneg (z (Fin.natAdd n j))]
      exact sign_neg hneg
    · rw [hσ] at hbj
      dsimp only at hbj
      simp only [map_sub, MvPolynomial.eval_C, map_pow, slack,
        MvPolynomial.eval_X, hlift] at hbj
      have hpos : 0 < MvPolynomial.eval (fun i => z (Fin.castAdd k i)) (L.get j).1 := by
        nlinarith [sq_nonneg (z (Fin.natAdd n j))]
      exact sign_pos hpos
  let Z := realZeroSet F
  let proj : Z → W := fun z => ⟨fun i : Fin n => z.1 (Fin.castAdd k i), hsub (hzero_mem z.1 z.2)⟩
  have hproj_cont : Continuous proj :=
    Continuous.subtype_mk
      (continuous_pi fun i =>
        (continuous_apply (Fin.castAdd k i)).comp
          (continuous_subtype_val : Continuous (Subtype.val : Z → Fin (n + k) → ℝ)))
      _
  let D (a : Fin r) : Set Z := proj ⁻¹' C a
  have hDclopen (a : Fin r) : IsClopen (D a) :=
    ⟨(hClopen a).isClosed.preimage hproj_cont, (hClopen a).isOpen.preimage hproj_cont⟩
  have hDdisj : Pairwise fun a b => Disjoint (D a) (D b) := fun a b hab =>
    (hDisj hab).preimage proj
  have hDne (a : Fin r) : (D a).Nonempty := by
    let z : Fin (n + k) → ℝ := fun idx =>
      if h : idx.1 < n then (x a).1 ⟨idx.1, h⟩
      else
        let j : Fin k := ⟨idx.1 - n, by omega⟩
        match (L.get j).2 with
        | SignType.zero => 0
        | SignType.pos => Real.sqrt (MvPolynomial.eval (x a).1 (L.get j).1 - ε)
        | SignType.neg => Real.sqrt (-MvPolynomial.eval (x a).1 (L.get j).1 - ε)
    have hzcast : (fun i : Fin n => z (Fin.castAdd k i)) = (x a).1 := by
      ext i
      simp [z, i.2]
    have hzF : MvPolynomial.eval z F = 0 := by
      rw [hFeval]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hlift : MvPolynomial.eval z (liftX (L.get j).1) =
          MvPolynomial.eval (x a).1 (L.get j).1 := by
        simp [liftX, eval_rename, Function.comp_def, hzcast]
      have hzslack : MvPolynomial.eval z (slack j) = z (Fin.natAdd n j) := by simp [slack]
      have hidx : (⟨n + j.1 - n, by omega⟩ : Fin k) = j := Fin.ext (Nat.add_sub_cancel_left n j.1)
      have hs := hxreg a (L.get j) (List.get_mem L j)
      dsimp only [base]
      cases hσ : (L.get j).2
      · rw [hlift]
        rw [hσ] at hs
        have h0 : MvPolynomial.eval (x a).1 (L.get j).1 = 0 := sign_eq_zero_iff.mp hs
        rw [h0, sq, mul_zero]
      · rw [hσ] at hs
        have hneg : MvPolynomial.eval (x a).1 (L.get j).1 < 0 := sign_eq_neg_one_iff.mp hs
        have hlt := hεlt a j (by rw [hσ]; decide)
        rw [abs_of_neg hneg] at hlt
        have hnn : 0 ≤ -MvPolynomial.eval (x a).1 (L.get j).1 - ε := by linarith
        simp only [map_sub, map_neg, MvPolynomial.eval_C, map_pow, hlift, hzslack]
        have hzval : z (Fin.natAdd n j) =
            Real.sqrt (-MvPolynomial.eval (x a).1 (L.get j).1 - ε) := by
          dsimp only [z]
          rw [dite_eq_right (by simp [Fin.val_natAdd])]
          simp only [Fin.val_natAdd, hidx, hσ]
        rw [hzval, Real.sq_sqrt hnn]
        ring
      · rw [hσ] at hs
        have hpos : 0 < MvPolynomial.eval (x a).1 (L.get j).1 := sign_eq_one_iff.mp hs
        have hlt := hεlt a j (by rw [hσ]; decide)
        rw [abs_of_pos hpos] at hlt
        have hnn : 0 ≤ MvPolynomial.eval (x a).1 (L.get j).1 - ε := by linarith
        simp only [map_sub, MvPolynomial.eval_C, map_pow, hlift, hzslack]
        have hzval : z (Fin.natAdd n j) =
            Real.sqrt (MvPolynomial.eval (x a).1 (L.get j).1 - ε) := by
          dsimp only [z]
          rw [dite_eq_right (by simp [Fin.val_natAdd])]
          simp only [Fin.val_natAdd, hidx, hσ]
        rw [hzval, Real.sq_sqrt hnn]
        ring
    refine ⟨⟨z, hzF⟩, ?_⟩
    change proj ⟨z, hzF⟩ ∈ C a
    have hpeq : proj ⟨z, hzF⟩ = x a := Subtype.ext hzcast
    rw [hpeq]
    exact hxC a
  exact card_clopen_zeroSet_le (ell := 2 * max d 2 + 1) (by omega) ⟨max d 2 + 1, by omega⟩
    F hFdeg hFnonneg D hDclopen hDne hDdisj

/-- **Ben-Or / Milnor–Thom connected-component lower bound for algebraic decision trees**:
if a degree-`≤ d` algebraic decision tree `t` decides a set `W ⊆ ℝⁿ` admitting `M` pairwise
disjoint nonempty relatively clopen subsets, then
`M ≤ 3 ^ t.depth * (2 * max d 2 + 1) ^ (n + t.depth)`. -/
theorem benOr_component_bound {d M : ℕ} {W : Set (Fin n → ℝ)}
    (t : AlgebraicDecisionTree n Bool) (hdec : t.Decides W) (hdeg : t.maxDegree ≤ d)
    (C : Fin M → Set W) (hClopen : ∀ a, IsClopen (C a)) (hNonempty : ∀ a, (C a).Nonempty)
    (hDisj : Pairwise fun a b => Disjoint (C a) (C b)) :
    M ≤ 3 ^ t.depth * (2 * max d 2 + 1) ^ (n + t.depth) := by
  classical
  -- Map each piece `a : Fin M` to an accepting leaf path met by a witness point in `C a`.
  let paths := t.leafPaths
  have hexLeaf : ∀ a : Fin M, ∃ idx : Fin paths.length,
      (paths.get idx).2 = true ∧ ∃ x : W, x ∈ C a ∧ x.1 ∈ pathRegion (paths.get idx).1 := by
    intro a
    obtain ⟨x, hxC⟩ := hNonempty a
    obtain ⟨c, hc, hreg, hev⟩ := t.exists_mem_leafPaths x.1
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hc
    refine ⟨idx, ?_, x, hxC, hidx ▸ hreg⟩
    have ht : t.eval x.1 = true := (hdec x.1).mpr x.2
    rw [hidx]
    exact hev.symm.trans ht
  choose leafIdx hleafTrue hleafMeet using hexLeaf
  have hfiber : ∀ idx : Fin paths.length,
      (Finset.univ.filter fun a : Fin M => leafIdx a = idx).card ≤
        (2 * max d 2 + 1) ^ (n + t.depth) := by
    intro idx
    let S : Finset (Fin M) := Finset.univ.filter fun a => leafIdx a = idx
    by_cases hSne : S.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hSne
      have ha₀idx : leafIdx a₀ = idx := (Finset.mem_filter.mp ha₀).2
      have htrue : (paths.get idx).2 = true := ha₀idx ▸ hleafTrue a₀
      have hmem : paths.get idx ∈ t.leafPaths := List.get_mem paths idx
      have hlen : (paths.get idx).1.length ≤ t.depth := t.leafPaths_depth_le _ hmem
      have hsub : pathRegion (paths.get idx).1 ⊆ W := by
        intro x hx
        exact (hdec x).mp ((t.eval_eq_of_mem_leafPaths _ hmem x hx).trans htrue)
      have hdegL : ∀ q ∈ (paths.get idx).1, q.1.totalDegree ≤ d := fun q hq =>
        (t.leafPaths_degree_le _ hmem q hq).trans hdeg
      let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      have hbound := card_clopen_meet_pathRegion_le (paths.get idx).1 hdegL hsub
        (fun i : Fin S.card => C (eS i).1)
        (fun i => hClopen (eS i).1)
        (fun i j hij => hDisj (fun h => hij (eS.injective (Subtype.ext h))))
        (fun i => by
          have hi : leafIdx (eS i).1 = idx := (Finset.mem_filter.mp (eS i).2).2
          simpa only [hi] using hleafMeet (eS i).1)
      exact hbound.trans (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_left hlen n))
    · change S.card ≤ (2 * max d 2 + 1) ^ (n + t.depth)
      rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
      exact Nat.zero_le _
  have hpart : M = ∑ idx : Fin paths.length,
      (Finset.univ.filter fun a : Fin M => leafIdx a = idx).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := leafIdx) (s := Finset.univ)
      (t := Finset.univ) (fun a _ => Finset.mem_univ _)
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  calc M = ∑ idx : Fin paths.length,
          (Finset.univ.filter fun a : Fin M => leafIdx a = idx).card := hpart
    _ ≤ ∑ _idx : Fin paths.length, (2 * max d 2 + 1) ^ (n + t.depth) :=
        Finset.sum_le_sum fun idx _ => hfiber idx
    _ = paths.length * (2 * max d 2 + 1) ^ (n + t.depth) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = t.leafCount * (2 * max d 2 + 1) ^ (n + t.depth) := by
        rw [length_leafPaths]
    _ ≤ 3 ^ t.depth * (2 * max d 2 + 1) ^ (n + t.depth) :=
        Nat.mul_le_mul_right _ t.leafCount_le_three_pow_depth

/-- An algebraic decision tree's output depends only on the sign vector of its query polynomials. -/
private theorem eval_eq_of_sign_querySet_eq (t : AlgebraicDecisionTree n β) {x y : Fin n → ℝ}
    (h : ∀ p ∈ t.querySet, SignType.sign (MvPolynomial.eval x p) =
      SignType.sign (MvPolynomial.eval y p)) :
    t.eval x = t.eval y := by
  classical
  induction t with
  | leaf _ => rfl
  | branch p lt eq gt ihlt iheq ihgt =>
    have hp : SignType.sign (MvPolynomial.eval x p) = SignType.sign (MvPolynomial.eval y p) :=
      h p (by simp [querySet])
    have hlt : ∀ q ∈ lt.querySet, SignType.sign (MvPolynomial.eval x q) =
        SignType.sign (MvPolynomial.eval y q) := fun q hq =>
      h q (by simp [querySet, hq])
    have heq : ∀ q ∈ eq.querySet, SignType.sign (MvPolynomial.eval x q) =
        SignType.sign (MvPolynomial.eval y q) := fun q hq =>
      h q (by simp [querySet, hq])
    have hgt : ∀ q ∈ gt.querySet, SignType.sign (MvPolynomial.eval x q) =
        SignType.sign (MvPolynomial.eval y q) := fun q hq =>
      h q (by simp [querySet, hq])
    simp only [eval, hp]
    cases SignType.sign (MvPolynomial.eval y p)
    · exact iheq heq
    · exact ihlt hlt
    · exact ihgt hgt

private theorem totalDegree_le_maxDegree_of_mem_querySet (t : AlgebraicDecisionTree n β) :
    ∀ p ∈ t.querySet, p.totalDegree ≤ t.maxDegree := by
  classical
  induction t with
  | leaf _ =>
    intro p hp
    simp [querySet] at hp
  | branch q lt eq gt ihlt iheq ihgt =>
    intro p hp
    simp only [querySet, Finset.mem_insert, Finset.mem_union] at hp
    rcases hp with rfl | ((h | h) | h)
    · exact le_max_left _ _
    · exact (ihlt p h).trans
        (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
    · exact (iheq p h).trans
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
    · exact (ihgt p h).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **Warren distinct-query lower bound (combinatorial form)**: an algebraic decision tree with at
most `s` distinct query polynomials of degree at most `d` realizes at most
`(2 * d + 1) ^ n * ∑ k ≤ n, (2 * s).choose k` distinct outputs. -/
theorem warren_distinct_queries_bound {s d : ℕ} (t : AlgebraicDecisionTree n β)
    (hs : t.querySet.card ≤ s) (hd : t.maxDegree ≤ d) :
    (Set.range t.eval).ncard ≤
      (2 * d + 1) ^ n * ∑ k ∈ Finset.range (n + 1), (2 * s).choose k := by
  classical
  let m := t.querySet.card
  let e : Fin m ≃ t.querySet := (Fintype.equivFinOfCardEq (Fintype.card_coe t.querySet)).symm
  let P : Fin m → MvPolynomial (Fin n) ℝ := fun i => (e i).1
  have hPdeg : ∀ i, (P i).totalDegree ≤ d := fun i =>
    (t.totalDegree_le_maxDegree_of_mem_querySet (e i).1 (e i).2).trans hd
  have hrange_le : (Set.range t.eval).ncard ≤ (signPatterns P).ncard := by
    -- Map each realized sign pattern `σ` to `t.eval x` for a witness `x` realizing `σ`.
    have hwit : ∀ σ : signPatterns P, ∃ x : Fin n → ℝ, signVector P x = σ.1 := fun σ => σ.2
    choose x hx using hwit
    let g : signPatterns P → Set.range t.eval := fun σ => ⟨t.eval (x σ), ⟨x σ, rfl⟩⟩
    have hgsurj : Function.Surjective g := by
      rintro ⟨b, y, rfl⟩
      let σ : signPatterns P := ⟨signVector P y, ⟨y, rfl⟩⟩
      refine ⟨σ, Subtype.ext ?_⟩
      apply t.eval_eq_of_sign_querySet_eq
      intro q hq
      have hi := congrFun (hx σ) (e.symm ⟨q, hq⟩)
      simpa only [σ, signVector, P, Equiv.apply_symm_apply] using hi
    have hcard := Nat.card_le_card_of_surjective g hgsurj
    rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcard
  have hwarren := ncard_signPatterns_le P hPdeg
  have hmono : ∑ k ∈ Finset.range (n + 1), (2 * m).choose k ≤
      ∑ k ∈ Finset.range (n + 1), (2 * s).choose k :=
    Finset.sum_le_sum fun k _ => Nat.choose_le_choose k (by omega)
  exact hrange_le.trans (hwarren.trans (Nat.mul_le_mul_left _ hmono))

/-- **Warren distinct-query lower bound (`(O(s d / n)) ^ n` form)**: for `1 ≤ n ≤ 2 * s` and
`1 ≤ d`, an algebraic decision tree with at most `s` distinct query polynomials of degree at most
`d` realizes at most `(6 * exp 1 * s * d / n) ^ n` distinct outputs. -/
theorem warren_distinct_queries_bound_pow {s d : ℕ} (hn : 1 ≤ n) (hns : n ≤ 2 * s) (hd : 1 ≤ d)
    (t : AlgebraicDecisionTree n β) (hs : t.querySet.card ≤ s) (hdeg : t.maxDegree ≤ d) :
    ((Set.range t.eval).ncard : ℝ) ≤ (6 * Real.exp 1 * s * d / n) ^ n := by
  have hcomb : ((Set.range t.eval).ncard : ℝ) ≤
      ((2 * d + 1 : ℕ) : ℝ) ^ n * ((∑ k ∈ Finset.range (n + 1), (2 * s).choose k : ℕ) : ℝ) := by
    exact_mod_cast warren_distinct_queries_bound t hs hdeg
  have htail := sum_choose_le_exp_mul_div_pow hn hns
  have hd3 : ((2 * d + 1 : ℕ) : ℝ) ≤ 3 * (d : ℝ) := by
    have : 2 * d + 1 ≤ 3 * d := by omega
    exact_mod_cast this
  calc ((Set.range t.eval).ncard : ℝ)
      ≤ ((2 * d + 1 : ℕ) : ℝ) ^ n * (Real.exp 1 * ((2 * s : ℕ) : ℝ) / n) ^ n :=
        hcomb.trans (mul_le_mul_of_nonneg_left htail (by positivity))
    _ = (((2 * d + 1 : ℕ) : ℝ) * (Real.exp 1 * ((2 * s : ℕ) : ℝ) / n)) ^ n :=
        (mul_pow _ _ _).symm
    _ ≤ (6 * Real.exp 1 * s * d / n) ^ n := by
        refine pow_le_pow_left₀ (by positivity) ?_ n
        have hfac : 6 * Real.exp 1 * s * d / n =
            (3 * d) * (Real.exp 1 * ((2 * s : ℕ) : ℝ) / n) := by push_cast; ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_right hd3 (by positivity)

end AlgebraicDecisionTree

/-! ### Element distinctness `Ω(n log n)` lower bound and concrete witnesses -/

/-- The **element distinctness** set in `ℝⁿ`: tuples with pairwise distinct coordinates. -/
@[expose] def elementDistinctness (n : ℕ) : Set (Fin n → ℝ) :=
  {x | Function.Injective x}

/-- **Ben-Or factorial lower bound for Element Distinctness**: every algebraic decision tree of
degree at most `d` deciding `elementDistinctness n` satisfies
`n ! ≤ 3 ^ t.depth * (2 * max d 2 + 1) ^ (n + t.depth)`. -/
theorem elementDistinctness_factorial_le {n d : ℕ} (t : AlgebraicDecisionTree n Bool)
    (hdec : t.Decides (elementDistinctness n)) (hdeg : t.maxDegree ≤ d) :
    n.factorial ≤ 3 ^ t.depth * (2 * max d 2 + 1) ^ (n + t.depth) := by
  classical
  let ePerm : Fin n.factorial ≃ Equiv.Perm (Fin n) :=
    (Fintype.equivFinOfCardEq (Fintype.card_perm.trans (by simp))).symm
  let chamber (π : Equiv.Perm (Fin n)) : Set (elementDistinctness n) :=
    {x | ∀ i j : Fin n, i < j → x.1 (π i) < x.1 (π j)}
  have hopen (π : Equiv.Perm (Fin n)) : IsOpen (chamber π) := by
    have hEq : chamber π =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j),
          {x : elementDistinctness n | x.1 (π i) < x.1 (π j)} := by
      ext x
      simp [chamber]
    rw [hEq]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt ((continuous_apply (π i)).comp continuous_subtype_val)
      ((continuous_apply (π j)).comp continuous_subtype_val)
  have hne (π : Equiv.Perm (Fin n)) : (chamber π).Nonempty := by
    let x : Fin n → ℝ := fun k => ((π.symm k).1 : ℝ)
    have hxinj : Function.Injective x := fun a b hab => by
      dsimp only [x] at hab
      have hnat : (π.symm a).1 = (π.symm b).1 := by exact_mod_cast hab
      exact π.symm.injective (Fin.ext hnat)
    refine ⟨⟨x, hxinj⟩, fun i j hij => ?_⟩
    dsimp only [x]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Nat.cast_lt.mpr hij
  have hdisj : Pairwise fun π₁ π₂ : Equiv.Perm (Fin n) => Disjoint (chamber π₁) (chamber π₂) := by
    intro π₁ π₂ hne
    rw [Set.disjoint_left]
    intro x h₁ h₂
    apply hne
    have hsm₁ : StrictMono (x.1 ∘ π₁) := fun i j hij => h₁ i j hij
    have hsm₂ : StrictMono (x.1 ∘ π₂) := fun i j hij => h₂ i j hij
    have hmon₁ : Monotone (x.1 ∘ π₁) := hsm₁.monotone
    have hmon₂ : Monotone (x.1 ∘ π₂) := hsm₂.monotone
    have heq : x.1 ∘ π₁ = x.1 ∘ π₂ := Tuple.unique_monotone hmon₁ hmon₂
    exact Equiv.ext fun i => x.2 (congrFun heq i)
  have hcover : ∀ x : elementDistinctness n, ∃ π : Equiv.Perm (Fin n), x ∈ chamber π := by
    intro x
    refine ⟨Tuple.sort x.1, fun i j hij => ?_⟩
    have hle : x.1 (Tuple.sort x.1 i) ≤ x.1 (Tuple.sort x.1 j) := Tuple.monotone_sort x.1 hij.le
    refine lt_of_le_of_ne hle fun hEq => hij.ne ((Tuple.sort x.1).injective (x.2 hEq))
  have hclopen (π : Equiv.Perm (Fin n)) : IsClopen (chamber π) := by
    refine ⟨?_, hopen π⟩
    rw [← isOpen_compl_iff]
    have hcompl : (chamber π)ᶜ = ⋃ (π' : Equiv.Perm (Fin n)) (_ : π' ≠ π), chamber π' := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
      constructor
      · intro hx
        obtain ⟨π', hπ'⟩ := hcover x
        refine ⟨π', fun h => hx (h ▸ hπ'), hπ'⟩
      · rintro ⟨π', hne', hπ'⟩ hx
        exact Set.disjoint_left.mp (hdisj hne') hπ' hx
    rw [hcompl]
    exact isOpen_iUnion fun π' => isOpen_iUnion fun _ => hopen π'
  exact t.benOr_component_bound hdec hdeg (fun idx => chamber (ePerm idx))
    (fun idx => hclopen (ePerm idx)) (fun idx => hne (ePerm idx))
    (fun a b hab => hdisj fun h => hab (ePerm.injective h))

/-- Elementary Stirling lower bound `(n / exp 1) ^ n ≤ n !`. -/
private theorem div_exp_pow_le_factorial (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hexp : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at h
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (Real.exp 1) ^ n)]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_iff₀ hfac] at h
  linarith

/-- **Logarithmic `Ω(n log n)` depth lower bound for Element Distinctness**: for every `n ≥ 1`, any
degree-`≤ d` algebraic decision tree deciding `elementDistinctness n` satisfies
`n * log (n / (exp 1 * (2 * max d 2 + 1))) ≤ t.depth * log (3 * (2 * max d 2 + 1))`. -/
theorem elementDistinctness_depth_log_lower_bound {n d : ℕ} (hn : 1 ≤ n)
    (t : AlgebraicDecisionTree n Bool) (hdec : t.Decides (elementDistinctness n))
    (hdeg : t.maxDegree ≤ d) :
    (n : ℝ) * Real.log ((n : ℝ) / (Real.exp 1 * (2 * max d 2 + 1 : ℕ))) ≤
      (t.depth : ℝ) * Real.log (3 * (2 * max d 2 + 1 : ℕ)) := by
  set B : ℝ := ((2 * max d 2 + 1 : ℕ) : ℝ)
  have hBpos : 0 < B := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac : ((n : ℝ) / Real.exp 1) ^ n ≤ (3 : ℝ) ^ t.depth * B ^ (n + t.depth) := by
    refine (div_exp_pow_le_factorial n).trans ?_
    dsimp only [B]
    exact_mod_cast elementDistinctness_factorial_le t hdec hdeg
  have hdiv : ((n : ℝ) / (Real.exp 1 * B)) ^ n ≤ (3 * B) ^ t.depth := by
    have hBnpos : 0 < B ^ n := pow_pos hBpos n
    rw [show (n : ℝ) / (Real.exp 1 * B) = ((n : ℝ) / Real.exp 1) / B by ring, div_pow,
      div_le_iff₀ hBnpos]
    calc ((n : ℝ) / Real.exp 1) ^ n
        ≤ (3 : ℝ) ^ t.depth * B ^ (n + t.depth) := hfac
      _ = (3 * B) ^ t.depth * B ^ n := by rw [pow_add, mul_pow]; ring
  have hlog := Real.log_le_log (by positivity) hdiv
  rw [Real.log_pow, Real.log_pow] at hlog
  exact hlog

/-- Helper decision tree testing pairwise distinctness along a list of coordinate pairs. -/
private noncomputable def checkPairsTree (n : ℕ) :
    List (Fin n × Fin n) → AlgebraicDecisionTree n Bool
  | [] => .leaf true
  | p :: rest =>
    .branch (X p.1 - X p.2) (checkPairsTree n rest) (.leaf false) (checkPairsTree n rest)

/-- **Non-vacuity witness for Element Distinctness**: for every `n`, there exists a degree-`1`
algebraic decision tree deciding `elementDistinctness n`. -/
theorem exists_algebraicDecisionTree_elementDistinctness (n : ℕ) :
    ∃ t : AlgebraicDecisionTree n Bool,
      t.Decides (elementDistinctness n) ∧ t.maxDegree ≤ 1 := by
  classical
  have heval : ∀ (L : List (Fin n × Fin n)) (x : Fin n → ℝ),
      (checkPairsTree n L).eval x = true ↔ ∀ p ∈ L, x p.1 ≠ x p.2 := by
    intro L x
    induction L with
    | nil => simp [checkPairsTree, AlgebraicDecisionTree.eval]
    | cons p rest ih =>
      simp only [checkPairsTree, AlgebraicDecisionTree.eval, List.mem_cons, forall_eq_or_imp]
      have hsub : MvPolynomial.eval x (X p.1 - X p.2) = x p.1 - x p.2 := by simp
      rw [hsub]
      rcases lt_trichotomy (x p.1 - x p.2) 0 with hneg | hzero | hpos
      · rw [sign_neg hneg]
        exact ⟨fun h => ⟨sub_ne_zero.mp hneg.ne, ih.mp h⟩, fun h => ih.mpr h.2⟩
      · rw [hzero, sign_zero]
        simp only [Bool.false_eq_true, false_iff, not_and]
        intro hne
        exact absurd (sub_eq_zero.mp hzero) hne
      · rw [sign_pos hpos]
        exact ⟨fun h => ⟨sub_ne_zero.mp hpos.ne', ih.mp h⟩, fun h => ih.mpr h.2⟩
  have hdeg : ∀ L : List (Fin n × Fin n), (checkPairsTree n L).maxDegree ≤ 1 := by
    intro L
    induction L with
    | nil => simp [checkPairsTree, AlgebraicDecisionTree.maxDegree]
    | cons p rest ih =>
      simp only [checkPairsTree, AlgebraicDecisionTree.maxDegree]
      have hdiff : (X p.1 - X p.2 : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := by
        rw [sub_eq_add_neg, neg_eq_neg_one_mul]
        have h1 : (-1 : MvPolynomial (Fin n) ℝ) = MvPolynomial.C (-1 : ℝ) := by simp
        rw [h1]
        refine (totalDegree_add _ _).trans (max_le (totalDegree_X_le _) ?_)
        exact (totalDegree_mul _ _).trans
          (by rw [totalDegree_C, zero_add]; exact totalDegree_X_le _)
      omega
  let pairs : List (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2).toList
  refine ⟨checkPairsTree n pairs, fun x => ?_, hdeg pairs⟩
  rw [heval]
  constructor
  · intro h i j hij
    by_contra hne
    exact h (i, j) (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) hij
  · intro hinj p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
    exact fun h => hne (hinj h)

/-- **Warren quadratic query lower bound for sorting**: any algebraic decision tree of degree at
most `d ≥ 1` whose output takes at least `n !` distinct values (for instance, computing the sorting
permutation of `n` real numbers) using `s ≥ t.querySet.card` distinct query polynomials with
`1 ≤ n ≤ 2 * s` satisfies `n ^ 2 / (6 * exp 1 ^ 2 * d) ≤ s`. -/
theorem warren_sorting_queries_lower_bound {n s d : ℕ} {β : Type*}
    (hn : 1 ≤ n) (hns : n ≤ 2 * s) (hd : 1 ≤ d)
    (t : AlgebraicDecisionTree n β) (hs : t.querySet.card ≤ s) (hdeg : t.maxDegree ≤ d)
    (hsurj : n.factorial ≤ (Set.range t.eval).ncard) :
    (n : ℝ) ^ 2 / (6 * Real.exp 1 ^ 2 * d) ≤ s := by
  have hpow : ((n : ℝ) / Real.exp 1) ^ n ≤ (6 * Real.exp 1 * s * d / n) ^ n := by
    refine (div_exp_pow_le_factorial n).trans ?_
    have h1 : (n.factorial : ℝ) ≤ ((Set.range t.eval).ncard : ℝ) := by exact_mod_cast hsurj
    exact h1.trans (t.warren_distinct_queries_bound_pow hn hns hd hs hdeg)
  have hbase : (n : ℝ) / Real.exp 1 ≤ 6 * Real.exp 1 * s * d / n := by
    by_contra hlt
    push Not at hlt
    have hstrict := pow_lt_pow_left₀ hlt (by positivity) (by omega : n ≠ 0)
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have heR : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [div_le_div_iff₀ heR hnR] at hbase
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Non-vacuity and sharpness witness for Warren sign patterns**: the `n * k` axis-aligned linear
forms `Xᵢ - j` (`i : Fin n`, `j : Fin k`) of degree `1` realize at least `(k + 1) ^ n` strict sign
patterns and at least `(2 * k + 1) ^ n` full `{-1, 0, +1}` sign patterns. -/
theorem exists_hyperplane_family_signPatterns (n k : ℕ) :
    ∃ P : Fin (n * k) → MvPolynomial (Fin n) ℝ,
      (∀ r, (P r).totalDegree ≤ 1) ∧
      (k + 1) ^ n ≤ (strictSignPatterns P).ncard ∧
      (2 * k + 1) ^ n ≤ (signPatterns P).ncard := by
  classical
  let e : Fin (n * k) ≃ Fin n × Fin k := finProdFinEquiv.symm
  let P : Fin (n * k) → MvPolynomial (Fin n) ℝ := fun r =>
    X (e r).1 - MvPolynomial.C (((e r).2.1 : ℕ) : ℝ)
  have hdeg : ∀ r, (P r).totalDegree ≤ 1 := fun r => by
    dsimp only [P]
    rw [sub_eq_add_neg, ← map_neg]
    exact (totalDegree_add _ _).trans
      (max_le (totalDegree_X_le _) (by rw [totalDegree_C]; omega))
  -- Strict witness points: `a : Fin n → Fin (k + 1)` maps to `x_a(i) = a(i) - 1/2`.
  let xStrict (a : Fin n → Fin (k + 1)) : Fin n → ℝ := fun i => ((a i).1 : ℝ) - 1 / 2
  have hstrict_nz : ∀ (a : Fin n → Fin (k + 1)) (r : Fin (n * k)),
      MvPolynomial.eval (xStrict a) (P r) ≠ 0 := by
    intro a r h0
    simp only [P, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, xStrict] at h0
    have h2 : (2 : ℝ) * ((a (e r).1).1 : ℝ) = 2 * ((e r).2.1 : ℝ) + 1 := by linarith
    have hnat : 2 * (a (e r).1).1 = 2 * (e r).2.1 + 1 := by exact_mod_cast h2
    omega
  let fStrict : (Fin n → Fin (k + 1)) → strictSignPatterns P :=
    fun a => ⟨signVector P (xStrict a), ⟨xStrict a, hstrict_nz a, rfl⟩⟩
  have hfStrict_inj : Function.Injective fStrict := by
    intro a b hab
    ext i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let j : Fin k := ⟨(a i).1, by omega⟩
      let r : Fin (n * k) := e.symm (i, j)
      have hr : e r = (i, j) := e.apply_symm_apply (i, j)
      have hsign := congrFun (congrArg Subtype.val hab) r
      simp only [fStrict, signVector, P, hr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        xStrict, j] at hsign
      have ha_neg : ((a i).1 : ℝ) - 1 / 2 - ((a i).1 : ℝ) < 0 := by linarith
      have hb_pos : 0 < ((b i).1 : ℝ) - 1 / 2 - ((a i).1 : ℝ) := by
        have h1 : ((a i).1 : ℝ) + 1 ≤ ((b i).1 : ℝ) := by exact_mod_cast hlt
        linarith
      rw [sign_neg ha_neg, sign_pos hb_pos] at hsign
      exact absurd hsign (by decide)
    · let j : Fin k := ⟨(b i).1, by omega⟩
      let r : Fin (n * k) := e.symm (i, j)
      have hr : e r = (i, j) := e.apply_symm_apply (i, j)
      have hsign := congrFun (congrArg Subtype.val hab) r
      simp only [fStrict, signVector, P, hr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        xStrict, j] at hsign
      have hb_neg : ((b i).1 : ℝ) - 1 / 2 - ((b i).1 : ℝ) < 0 := by linarith
      have ha_pos : 0 < ((a i).1 : ℝ) - 1 / 2 - ((b i).1 : ℝ) := by
        have h1 : ((b i).1 : ℝ) + 1 ≤ ((a i).1 : ℝ) := by exact_mod_cast hgt
        linarith
      rw [sign_pos ha_pos, sign_neg hb_neg] at hsign
      exact absurd hsign (by decide)
  -- Full witness points: `a : Fin n → Fin (2 * k + 1)` maps to `x_a(i) = (a(i) - 1) / 2`.
  let xFull (a : Fin n → Fin (2 * k + 1)) : Fin n → ℝ := fun i => (((a i).1 : ℝ) - 1) / 2
  let fFull : (Fin n → Fin (2 * k + 1)) → signPatterns P :=
    fun a => ⟨signVector P (xFull a), ⟨xFull a, rfl⟩⟩
  have hfFull_inj : Function.Injective fFull := by
    intro a b hab
    ext i
    by_contra hne
    wlog hlt : (a i).1 < (b i).1 generalizing a b
    · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    -- Separate `a i < b i` using the hyperplane at `j = (a i).1 / 2` (or `b i` when `a i` is even).
    have hsep : ∃ j : Fin k,
        SignType.sign ((((a i).1 : ℝ) - 1) / 2 - (j.1 : ℝ)) ≠
          SignType.sign ((((b i).1 : ℝ) - 1) / 2 - (j.1 : ℝ)) := by
      by_cases ha : (a i).1 < 2 * k
      · refine ⟨⟨(a i).1 / 2, by omega⟩, ?_⟩
        by_cases heven : (a i).1 % 2 = 0
        · have ha_eq : (a i).1 = 2 * ((a i).1 / 2) := by omega
          have h1 : (((a i).1 : ℝ) - 1) / 2 - (((a i).1 / 2 : ℕ) : ℝ) < 0 := by
            have : ((a i).1 : ℝ) = 2 * (((a i).1 / 2 : ℕ) : ℝ) := by exact_mod_cast ha_eq
            linarith
          have h2 : 0 ≤ (((b i).1 : ℝ) - 1) / 2 - (((a i).1 / 2 : ℕ) : ℝ) := by
            have : 2 * ((a i).1 / 2) + 1 ≤ (b i).1 := by omega
            have : (2 : ℝ) * (((a i).1 / 2 : ℕ) : ℝ) + 1 ≤ ((b i).1 : ℝ) := by exact_mod_cast this
            linarith
          rw [sign_neg h1]
          intro heq
          have := sign_eq_neg_one_iff.mp heq.symm
          linarith
        · have ha_eq : (a i).1 = 2 * ((a i).1 / 2) + 1 := by omega
          have h1 : (((a i).1 : ℝ) - 1) / 2 - (((a i).1 / 2 : ℕ) : ℝ) = 0 := by
            have : ((a i).1 : ℝ) = 2 * (((a i).1 / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast ha_eq
            linarith
          have h2 : 0 < (((b i).1 : ℝ) - 1) / 2 - (((a i).1 / 2 : ℕ) : ℝ) := by
            have : 2 * ((a i).1 / 2) + 2 ≤ (b i).1 := by omega
            have : (2 : ℝ) * (((a i).1 / 2 : ℕ) : ℝ) + 2 ≤ ((b i).1 : ℝ) := by exact_mod_cast this
            linarith
          rw [h1, sign_zero, sign_pos h2]
          decide
      · omega
    obtain ⟨j, hj⟩ := hsep
    let r : Fin (n * k) := e.symm (i, j)
    have hr : e r = (i, j) := e.apply_symm_apply (i, j)
    have hsign := congrFun (congrArg Subtype.val hab) r
    simp only [fFull, signVector, P, hr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      xFull] at hsign
    exact hj hsign
  have hcardStrict : (k + 1) ^ n ≤ (strictSignPatterns P).ncard := by
    have h := Nat.card_le_card_of_injective fStrict hfStrict_inj
    rw [Nat.card_coe_set_eq] at h
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using h
  have hcardFull : (2 * k + 1) ^ n ≤ (signPatterns P).ncard := by
    have h := Nat.card_le_card_of_injective fFull hfFull_inj
    rw [Nat.card_coe_set_eq] at h
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using h
  exact ⟨P, hdeg, hcardStrict, hcardFull⟩

end Cslib.Circuits.Arithmetic
