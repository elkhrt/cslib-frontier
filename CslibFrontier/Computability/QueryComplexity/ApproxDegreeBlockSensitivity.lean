module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.ExactDegreeBlockSensitivity

import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Topology.Algebra.Polynomial

/-!
# Approximate polynomial degree vs. block sensitivity and Chebyshev upper bounds

This module proves an unconditional quadratic lower bound on `1/3`-approximate polynomial degree
in terms of block sensitivity, together with a matching Chebyshev upper bound for the all-equal
and not-all-equal Boolean functions:

* **Lower bound** (`approxDegree_sq_ge_sqrt_six_div_101_mul_blockSensitivity`): for every Boolean
  function `f : {0, 1}ⁿ → {0, 1}`, `adeg_{1/3}(f)² ≥ √(6 / 101) * bs(f)`.
* **Upper bound** (`allEqual_approxDegree_upper_bound`, `notAllEqual_approxDegree_upper_bound`):
  for every `n ≥ 3` and `c > 0` with `2 c + (2 / 3) c² - 2 c / (3 (n - 2)) > 1`, the
  `1/3`-approximate degree of the all-equal and not-all-equal functions on `n` bits is at most the
  smallest even integer `≥ ⌈√(c (n - 2))⌉`.

## Main definitions

* `allEqualFunction`
* `notAllEqualFunction`

## Main results

* `approxDegree_sq_ge_sqrt_six_div_101_mul_blockSensitivity`
* `chebyshev_second_deriv_ge_eval_one`
* `exists_allEqual_approx_poly`
* `allEqual_approxDegree_upper_bound`
* `notAllEqual_approxDegree_upper_bound`
-/

public section

namespace CslibFrontier.Computability.QueryComplexity.ApproxDegreeBlockSensitivity

open Cslib Cslib.BitString Cslib.QueryComplexity
open CslibFrontier.Foundations.Analysis.MarkovBrothersHigher
open CslibFrontier.Foundations.Analysis.PolynomialGridBounds
open CslibFrontier.Computability.QueryComplexity.ExactDegreeBlockSensitivity
open Finset Polynomial Real
open scoped NNReal

/-- The all-equal Boolean function on `n` bits: `true` iff `x = 0ⁿ` or `x = 1ⁿ`. -/
@[expose] public def allEqualFunction (n : ℕ) : BooleanFunction n :=
  fun x ↦ decide (x = (fun _ ↦ false) ∨ x = (fun _ ↦ true))

/-- The standard not-all-equal Boolean function (`!allEqualFunction n x`): it equals `false` iff
`x = 0ⁿ` or `x = 1ⁿ`. -/
@[expose] public def notAllEqualFunction (n : ℕ) : BooleanFunction n :=
  fun x ↦ !(allEqualFunction n x)

theorem notAllEqualFunction_apply (n : ℕ) (x : BitString n) :
    notAllEqualFunction n x = !(allEqualFunction n x) := rfl

theorem allEqualFunction_eq_true_iff {n : ℕ} (x : BitString n) :
    allEqualFunction n x = true ↔ weight x = 0 ∨ weight x = n := by
  classical
  simp only [allEqualFunction, decide_eq_true_eq, weight]
  constructor
  · rintro (rfl | rfl)
    · left; simp
    · right; simp [Fintype.card_fin]
  · rintro (h0 | hn)
    · left
      funext i
      by_contra h
      have hi : i ∈ univ.filter (fun j : Fin n ↦ x j = true) := by
        simp [Bool.eq_true_of_not_eq_false h]
      rw [card_eq_zero.mp h0] at hi
      exact notMem_empty i hi
    · right
      funext i
      have hcard : #(univ : Finset (Fin n)) ≤ #(univ.filter fun j : Fin n ↦ x j = true) := by
        rw [hn, card_univ, Fintype.card_fin]
      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ univ) hcard
      have hi : i ∈ univ.filter (fun j : Fin n ↦ x j = true) := heq.symm ▸ mem_univ i
      exact (mem_filter.mp hi).2

theorem notAllEqualFunction_eq_false_iff {n : ℕ} (x : BitString n) :
    notAllEqualFunction n x = false ↔ weight x = 0 ∨ weight x = n := by
  simp [notAllEqualFunction, allEqualFunction_eq_true_iff]

/-! ### Approximate degree vs. block sensitivity lower bound -/

/-- A nonconstant Boolean function has `1/3`-approximate degree at least `1`. -/
private theorem one_le_approxDegree_of_blockSensitivity_pos {n : ℕ} {f : BooleanFunction n}
    (hbs : 0 < blockSensitivity f) : 1 ≤ approxDegree (1 / 3) f := by
  by_contra hlt
  have h0 : approxDegree (1 / 3) f = 0 := by omega
  obtain ⟨p, hp_deg, hp_err⟩ := exists_mem_lowDegree_approxDegree (ε := (1 / 3 : ℝ≥0)) (f := f)
  rw [h0] at hp_deg
  -- Any degree-0 function is constant
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x : BitString n, p x = c := by
    have hsub : lowDegree ℝ (Fin n) 0 ≤ Submodule.span ℝ {fun _ : BitString n ↦ (1 : ℝ)} := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨S, hS, rfl⟩
      have hS0 : S = ∅ := card_eq_zero.mp (Nat.le_zero.mp hS)
      subst hS0
      exact Submodule.subset_span (Set.mem_singleton_iff.mpr (funext fun _ ↦ by simp))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsub hp_deg)
    exact ⟨c, fun x ↦ by simpa [smul_eq_mul] using (congrFun hc x).symm⟩
  -- Since `bs(f) > 0`, some `x` has a sensitive block `B`, so `f (flipBlock B x) ≠ f x`
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup univ univ_nonempty (blockSensitivityAt f)
  obtain ⟨F, hF, hFcard⟩ := exists_mem_eq_sup (sensitiveFamilies f x)
    ⟨∅, mem_sensitiveFamilies.mpr ⟨by simp, by simp⟩⟩ card
  have hFcard_eq : blockSensitivity f = #F := hx.trans hFcard
  have hFne : F.Nonempty := card_pos.mp (hFcard_eq ▸ hbs)
  obtain ⟨B, hBF⟩ := hFne
  have hsens : f (flipBlock B x) ≠ f x := (mem_sensitiveFamilies.mp hF).1 B hBF
  have h1 := hp_err x
  have h2 := hp_err (flipBlock B x)
  rw [hc x] at h1
  rw [hc (flipBlock B x)] at h2
  have h13 : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
  rw [h13] at h1 h2
  cases hfx : f x <;> cases hfy : f (flipBlock B x)
  · exact hsens (hfy.trans hfx.symm)
  · simp [hfx] at h1; simp [hfy] at h2
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
  · simp [hfx] at h1; simp [hfy] at h2
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
  · exact hsens (hfy.trans hfx.symm)

/-- **Approximate polynomial degree vs. block sensitivity**:
for every Boolean function `f : {0, 1}ⁿ → {0, 1}`,
`deg_{1/3}(f)² ≥ √(6 / 101) * bs(f)`. -/
theorem approxDegree_sq_ge_sqrt_six_div_101_mul_blockSensitivity {n : ℕ} (f : BooleanFunction n) :
    √(6 / 101 : ℝ) * (blockSensitivity f : ℝ) ≤ (approxDegree (1 / 3) f : ℝ) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos (blockSensitivity f) with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero]; positivity
  -- Case `1 ≤ bs(f) ≤ 4`: `adeg_{1/3}(f) ≥ 1`, while `4 √(6 / 101) = √(96 / 101) < 1`
  by_cases hm5 : blockSensitivity f < 5
  · have hd1 : (1 : ℝ) ≤ approxDegree (1 / 3) f := by
      exact_mod_cast one_le_approxDegree_of_blockSensitivity_pos hpos
    have hbs4 : (blockSensitivity f : ℝ) ≤ 4 := by
      exact_mod_cast (by omega : blockSensitivity f ≤ 4)
    have h4sqrt : √(6 / 101 : ℝ) * 4 ≤ 1 := by
      have hsq : (√(6 / 101 : ℝ) * 4) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 6 / 101)]; norm_num
      nlinarith [sqrt_nonneg (6 / 101 : ℝ)]
    have hmul : √(6 / 101 : ℝ) * (blockSensitivity f : ℝ) ≤ √(6 / 101 : ℝ) * 4 :=
      mul_le_mul_of_nonneg_left hbs4 (sqrt_nonneg _)
    nlinarith
  push Not at hm5
  -- Case `bs(f) ≥ 5`: reduce to fully sensitive `g` on `m = bs(f)` variables
  set m : ℕ := blockSensitivity f
  have hmR : (0 : ℝ) < m := by exact_mod_cast hpos
  obtain ⟨g, hg_fs, -, hg_approx⟩ := exists_fullySensitiveAtZero_reduction f
  obtain ⟨h, hh_deg, hh_err⟩ := exists_mem_lowDegree_approxDegree (ε := (1 / 3 : ℝ≥0)) (f := g)
  have h13 : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
  have hh_deg_f : h ∈ lowDegree ℝ (Fin m) (approxDegree (1 / 3) f) :=
    lowDegree_mono (hg_approx (1 / 3)) hh_deg
  obtain ⟨p, hp_deg, hp_eq⟩ := exists_natDegree_le_eval_eq_layerAverage hh_deg_f
  have hp_layer : ∀ k : ℕ, k ≤ m → p.eval (k : ℝ) = layerAverage h k :=
    fun k hk ↦ hp_eq k (by simpa using hk)
  -- Layer-average bounds: `p(0) ∈ [-1/3, 1/3]`, `p(1) ∈ [2/3, 4/3]`, `p(k) ∈ [-1/3, 4/3]`
  have hpI : ∀ k : ℕ, k ≤ m → p.eval (k : ℝ) ∈ Set.Icc (-(1 / 3) : ℝ) (4 / 3) := by
    intro k hk
    rw [hp_layer k hk, layerAverage]
    have hne : ({y : BitString m | weight y = k} : Finset (BitString m)).Nonempty :=
      weightLayer_nonempty (n := m) hk
    refine ⟨Finset.le_expect hne fun y _ ↦ ?_, Finset.expect_le hne fun y _ ↦ ?_⟩
    · have hy := abs_le.mp (h13 ▸ hh_err y)
      cases hgy : g y <;> simp [hgy] at hy <;> linarith
    · have hy := abs_le.mp (h13 ▸ hh_err y)
      cases hgy : g y <;> simp [hgy] at hy <;> linarith
  have hp0 : p.eval 0 ≤ 1 / 3 := by
    rw [← Nat.cast_zero, hp_layer 0 (Nat.zero_le m), layerAverage]
    have hne : ({y : BitString m | weight y = 0} : Finset (BitString m)).Nonempty :=
      weightLayer_nonempty (n := m) (Nat.zero_le m)
    refine Finset.expect_le hne fun y hy ↦ ?_
    have hy0 : y = fun _ ↦ false := by
      have hw : weight y = 0 := (mem_filter.mp hy).2
      funext i
      by_contra hne'
      have hi : i ∈ univ.filter (fun j : Fin m ↦ y j = true) := by
        simp [Bool.eq_true_of_not_eq_false hne']
      rw [card_eq_zero.mp hw] at hi
      exact notMem_empty i hi
    have hgy : g y = false := hy0 ▸ hg_fs.1
    have herr := abs_le.mp (h13 ▸ hh_err y)
    simp only [hgy, bitVal_false, sub_zero] at herr
    exact herr.2
  have hp1 : 2 / 3 ≤ p.eval 1 := by
    conv_rhs => rw [← Nat.cast_one, hp_layer 1 (by omega), layerAverage]
    have hne : ({y : BitString m | weight y = 1} : Finset (BitString m)).Nonempty :=
      weightLayer_nonempty (n := m) (by omega)
    refine Finset.le_expect hne fun y hy ↦ ?_
    have hgy : g y = true := hg_fs.eval_of_weight_eq_one (mem_filter.mp hy).2
    have herr := abs_le.mp (h13 ▸ hh_err y)
    simp only [hgy, bitVal_true] at herr
    linarith
  have hp5 : p.eval 5 ∈ Set.Icc (-(1 / 3) : ℝ) (4 / 3) := by simpa using hpI 5 hm5
  -- Two quadratic interpolants on `{0, 1, 2}` and `{0, 2, 5}` give `sup_{[0, m]} |p''| ≥ 1/15`
  have hξ1 : ∃ ξ ∈ Set.Ioo (0 : ℝ) 2,
      (derivative^[2] p).eval ξ = p.eval 0 - 2 * p.eval 1 + p.eval 2 := by
    let y0 := p.eval 0
    let y1 := p.eval 1
    let y2 := p.eval 2
    let q : ℝ[X] :=
      C ((y0 - 2 * y1 + y2) / 2) * X ^ 2 + C ((-3 * y0 + 4 * y1 - y2) / 2) * X + C y0
    have hq2 : derivative^[2] q = C (y0 - 2 * y1 + y2) := by
      ext r
      rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
      cases r with
      | zero =>
        simp only [zero_add, q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C_zero,
          coeff_C_succ]
        norm_num [Nat.descFactorial]; ring
      | succ s =>
        rw [coeff_C_succ]
        simp [q]
    let pts : Fin 3 → ℝ := ![0, 1, 2]
    have hmono : StrictMono pts :=
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [pts]
    have hmem : ∀ i : Fin 3, pts i ∈ Set.Icc (0 : ℝ) 2 := by
      intro i; fin_cases i <;> simp [pts]
    have hroot : ∀ i : Fin 3, (p - q).eval (pts i) = 0 := by
      intro i; fin_cases i
      · simp [pts, q, y0]
      · simp [pts, q, y1]; ring
      · simp [pts, q, y2]; ring
    obtain ⟨ξ, hξ_mem, hξ_root⟩ := exists_iterate_derivative_eq_zero (k := 2) (by omega)
      hmono hmem hroot
    have hlin : derivative^[2] (p - q) = derivative^[2] p - derivative^[2] q := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        derivative_sub]
    rw [hlin, eval_sub, hq2, eval_C, sub_eq_zero] at hξ_root
    exact ⟨ξ, hξ_mem, hξ_root⟩
  have hξ2 : ∃ ξ ∈ Set.Ioo (0 : ℝ) 5,
      (derivative^[2] p).eval ξ =
        (1 / 5 : ℝ) * p.eval 0 - (1 / 3 : ℝ) * p.eval 2 + (2 / 15 : ℝ) * p.eval 5 := by
    let y0 := p.eval 0
    let y2 := p.eval 2
    let y5 := p.eval 5
    let q : ℝ[X] :=
      C (y0 / 10 - y2 / 6 + y5 / 15) * X ^ 2 +
      C (-(7 * y0 / 10) + 5 * y2 / 6 - 2 * y5 / 15) * X + C y0
    have hq2 : derivative^[2] q = C ((1 / 5 : ℝ) * y0 - (1 / 3 : ℝ) * y2 + (2 / 15 : ℝ) * y5) := by
      ext r
      rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
      cases r with
      | zero =>
        simp only [zero_add, q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C_zero,
          coeff_C_succ]
        norm_num [Nat.descFactorial]; ring
      | succ s =>
        rw [coeff_C_succ]
        simp [q]
    let pts : Fin 3 → ℝ := ![0, 2, 5]
    have hmono : StrictMono pts :=
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [pts]
    have hmem : ∀ i : Fin 3, pts i ∈ Set.Icc (0 : ℝ) 5 := by
      intro i; fin_cases i <;> (dsimp [pts]; norm_num)
    have hroot : ∀ i : Fin 3, (p - q).eval (pts i) = 0 := by
      intro i; fin_cases i
      · simp [pts, q, y0]
      · simp [pts, q, y2]; ring
      · simp [pts, q, y5]; ring
    obtain ⟨ξ, hξ_mem, hξ_root⟩ := exists_iterate_derivative_eq_zero (k := 2) (by omega)
      hmono hmem hroot
    have hlin : derivative^[2] (p - q) = derivative^[2] p - derivative^[2] q := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        derivative_sub]
    rw [hlin, eval_sub, hq2, eval_C, sub_eq_zero] at hξ_root
    exact ⟨ξ, hξ_mem, hξ_root⟩
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := hξ1
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := hξ2
  have h5m : (5 : ℝ) ≤ m := by exact_mod_cast hm5
  have hder : (1 / 15 : ℝ) ≤ intervalSupNorm (derivative^[2] p) 0 m := by
    rcases le_or_gt (p.eval 2) (14 / 15) with hp2 | hp2
    · have hle := abs_eval_le_intervalSupNorm (derivative^[2] p) (a := 0) (b := m)
        ⟨hξ₁_mem.1.le, by linarith [hξ₁_mem.2]⟩
      rw [hξ₁_eq] at hle
      have hneg : p.eval 0 - 2 * p.eval 1 + p.eval 2 ≤ -(1 / 15 : ℝ) := by linarith
      have habs : (1 / 15 : ℝ) ≤ |p.eval 0 - 2 * p.eval 1 + p.eval 2| := by
        rw [abs_of_neg (by linarith)]; linarith
      exact habs.trans hle
    · have hle := abs_eval_le_intervalSupNorm (derivative^[2] p) (a := 0) (b := m)
        ⟨hξ₂_mem.1.le, hξ₂_mem.2.le.trans h5m⟩
      rw [hξ₂_eq] at hle
      have hneg : (1 / 5 : ℝ) * p.eval 0 - (1 / 3 : ℝ) * p.eval 2 + (2 / 15 : ℝ) * p.eval 5 ≤
          -(1 / 15 : ℝ) := by linarith [hp5.2]
      have habs : (1 / 15 : ℝ) ≤
          |(1 / 5 : ℝ) * p.eval 0 - (1 / 3 : ℝ) * p.eval 2 + (2 / 15 : ℝ) * p.eval 5| := by
        rw [abs_of_neg (by linarith)]; linarith
      exact habs.trans hle
  -- Apply the `[-1/3, 4/3]` grid derivative ratio bound with `k = 2`, `c = 1 / 15`
  have happ := approx_derivative_ratio_bound hpos (k := 2) (by omega) hp_deg (by norm_num) hpI hder
  rcases happ with hlarge | hrat
  · have hle : √(6 / 101 : ℝ) ≤ √6 := sqrt_le_sqrt (by norm_num)
    exact (mul_le_mul_of_nonneg_right hle hmR.le).trans hlarge
  · rw [oddDoubleFactorial_two] at hrat
    set x : ℝ := (approxDegree (1 / 3) f : ℝ) ^ 2 / (m : ℝ)
    have hx_nn : 0 ≤ x := by positivity
    have hx_sq : (6 / 101 : ℝ) < x ^ 2 := by
      have h1 : (1 - x ^ 2 / 6) * (3 / 50) < x ^ 2 := by
        convert hrat using 1; norm_num; ring
      linarith
    have hx_ge : √(6 / 101 : ℝ) ≤ x := by
      rw [← sqrt_sq hx_nn]
      exact sqrt_le_sqrt hx_sq.le
    exact (le_div_iff₀ hmR).mp hx_ge

/-! ### Chebyshev approximate-degree upper bound for all-equal / not-all-equal -/

/-- For every `k : ℕ` and `θ ≥ 1`, the second derivative of the `k`-th Chebyshev polynomial
satisfies `T_k''(1) ≤ T_k''(θ)`. -/
theorem chebyshev_second_deriv_ge_eval_one (k : ℕ) {θ : ℝ} (hθ : 1 ≤ θ) :
    (derivative^[2] (Chebyshev.T ℝ k)).eval 1 ≤ (derivative^[2] (Chebyshev.T ℝ k)).eval θ := by
  have hmem := Chebyshev.T_iterate_derivative_mem_span_T (R := ℝ) k 2
  obtain ⟨f, hfsupp, hfderiv⟩ := Submodule.mem_span_set.mp hmem
  have hf_eq : ∀ y : ℝ, ∑ p ∈ f.support, f p • p.eval y =
      (derivative^[2] (Chebyshev.T ℝ k)).eval y := fun y ↦ by
    have hsum : ∑ p ∈ f.support, f p • p = derivative^[2] (Chebyshev.T ℝ k) := by
      rw [← hfderiv]; rfl
    rw [← hsum, Polynomial.eval_finsetSum]
    simp_rw [Polynomial.eval_smul]
  rw [← hf_eq 1, ← hf_eq θ]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  obtain ⟨m, -, rfl⟩ := hfsupp hp
  simp only [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Chebyshev.T_eval_one]
  exact Chebyshev.one_le_eval_T_real m hθ

/-- Second-order Taylor remainder for a real polynomial at `1`: for `1 < y`, there exists
`θ ∈ (1, y)` with `p(y) = p(1) + (y - 1) p'(1) + ((y - 1)² / 2) p''(θ)`. -/
private theorem exists_second_deriv_taylor_at_one (p : ℝ[X]) {y : ℝ} (hy : 1 < y) :
    ∃ θ ∈ Set.Ioo (1 : ℝ) y,
      p.eval y = p.eval 1 + (y - 1) * (derivative p).eval 1 +
        ((y - 1) ^ 2 / 2) * (derivative^[2] p).eval θ := by
  set A : ℝ := (p.eval y - p.eval 1 - (y - 1) * (derivative p).eval 1) / (y - 1) ^ 2
  let g : ℝ[X] := p - C (p.eval 1) - C ((derivative p).eval 1) * (X - 1) - C A * (X - 1) ^ 2
  have hg1 : g.eval 1 = 0 := by simp [g]
  have hgy : g.eval y = 0 := by
    have hsq : (y - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hy.ne')
    simp only [g, eval_sub, eval_C, eval_mul, eval_pow, eval_X, eval_one, A]
    rw [div_mul_cancel₀ _ hsq]; ring
  have hg'1 : (derivative g).eval 1 = 0 := by
    simp [g, derivative_sub, derivative_C, derivative_mul, derivative_pow, derivative_X,
      derivative_one]
  obtain ⟨c, hc_mem, hc_root⟩ := exists_hasDerivAt_eq_zero hy g.continuous.continuousOn
    (hg1.trans hgy.symm) fun t _ ↦ g.hasDerivAt t
  obtain ⟨θ, hθ_mem, hθ_root⟩ := exists_hasDerivAt_eq_zero hc_mem.1
    (derivative g).continuous.continuousOn (hg'1.trans hc_root.symm)
    fun t _ ↦ (derivative g).hasDerivAt t
  refine ⟨θ, ⟨hθ_mem.1, hθ_mem.2.trans hc_mem.2⟩, ?_⟩
  have hg'' : (derivative (derivative g)).eval θ = (derivative^[2] p).eval θ - 2 * A := by
    have hd1 : derivative g = derivative p - C ((derivative p).eval 1) - C (2 * A) * (X - 1) := by
      simp only [g, derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_pow,
        derivative_X, derivative_one, mul_one, zero_mul, zero_add]
      simp only [map_mul, map_ofNat, Nat.cast_ofNat]
      ring
    rw [hd1, derivative_sub, derivative_sub, derivative_C, sub_zero, derivative_C_mul,
      derivative_sub, derivative_X, derivative_one, sub_zero, mul_one, eval_sub, eval_C]
    rfl
  rw [hg''] at hθ_root
  have hsq : (y - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hy.ne')
  have hA : (derivative^[2] p).eval θ = 2 * A := by linarith
  rw [hA]; simp only [A]; field_simp [hsq]; ring

/-- Lower bound `2 ≤ T_k(n / (n - 2))` for the even Chebyshev degree `k` above `√(c (n - 2))`
whenever `2 c + (2 / 3) c² - 2 c / (3 (n - 2)) > 1`. -/
private theorem two_le_chebyshev_eval_of_const_ineq {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 < c)
    (hineq : 1 < 2 * c + (2 / 3 : ℝ) * c ^ 2 - 2 * c / (3 * ((n : ℝ) - 2))) :
    let d : ℕ := Nat.ceil (√(c * ((n : ℝ) - 2)))
    let k : ℕ := if Even d then d else d + 1
    2 ≤ (Chebyshev.T ℝ k).eval ((n : ℝ) / ((n : ℝ) - 2)) := by
  intro d k
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcn2_ge_half : (1 / 2 : ℝ) ≤ c * ((n : ℝ) - 2) := by
    by_cases hn3 : n = 3
    · subst hn3
      norm_num at hineq
      nlinarith
    · have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
      have hc_gt : (1 / 4 : ℝ) < c := by
        by_contra hle; push Not at hle
        have : 2 * c + (2 / 3 : ℝ) * c ^ 2 ≤ 2 * (1 / 4) + (2 / 3) * (1 / 4) ^ 2 := by nlinarith
        have hpos : 0 ≤ 2 * c / (3 * ((n : ℝ) - 2)) := by positivity
        linarith
      nlinarith
  have hk_ge : √(c * ((n : ℝ) - 2)) ≤ (k : ℝ) := by
    have hd_ge : √(c * ((n : ℝ) - 2)) ≤ (d : ℝ) := Nat.le_ceil _
    have hdk : (d : ℝ) ≤ (k : ℝ) := by
      simp only [k]; split_ifs <;> [exact le_rfl; exact_mod_cast Nat.le_succ d]
    exact hd_ge.trans hdk
  have hk2_ge : c * ((n : ℝ) - 2) ≤ (k : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (sqrt_nonneg _) hk_ge 2
    rwa [sq_sqrt (by positivity)] at hsq
  have hk4_ge : (c * ((n : ℝ) - 2)) ^ 2 - c * ((n : ℝ) - 2) ≤ (k : ℝ) ^ 4 - (k : ℝ) ^ 2 := by
    -- `t ↦ t² - t` is increasing on `[1/2, ∞)`
    nlinarith
  -- Apply 2nd-order Taylor at `1` to `T_k` with `y = n / (n - 2) > 1`
  have hy_gt1 : (1 : ℝ) < (n : ℝ) / ((n : ℝ) - 2) := by
    rw [one_lt_div hn2]; linarith
  obtain ⟨θ, hθ_mem, htaylor⟩ := exists_second_deriv_taylor_at_one (Chebyshev.T ℝ k) hy_gt1
  have hprop3 := chebyshev_second_deriv_ge_eval_one k hθ_mem.1.le
  have hT1 : (Chebyshev.T ℝ k).eval 1 = 1 := Chebyshev.T_eval_one ℝ k
  have hT'1 : (derivative (Chebyshev.T ℝ k)).eval 1 = (k : ℝ) ^ 2 := by
    simpa [Int.cast_natCast] using (Chebyshev.derivative_T_eval_one (R := ℝ) k)
  have hT''1 : (derivative^[2] (Chebyshev.T ℝ k)).eval 1 = ((k : ℝ) ^ 4 - (k : ℝ) ^ 2) / 3 := by
    rw [Chebyshev.iterate_derivative_T_eval_one_eq_div]
    simp [Finset.prod_range_succ]
    ring
  have hym1 : (n : ℝ) / ((n : ℝ) - 2) - 1 = 2 / ((n : ℝ) - 2) := by
    field_simp [hn2.ne']; ring
  rw [htaylor, hT1, hT'1, hym1]
  have hstep1 : 1 + 2 / ((n : ℝ) - 2) * (k : ℝ) ^ 2 +
      (2 / ((n : ℝ) - 2)) ^ 2 / 2 * (((k : ℝ) ^ 4 - (k : ℝ) ^ 2) / 3) ≤
      1 + 2 / ((n : ℝ) - 2) * (k : ℝ) ^ 2 +
        (2 / ((n : ℝ) - 2)) ^ 2 / 2 * (derivative^[2] (Chebyshev.T ℝ k)).eval θ := by
    rw [← hT''1]
    gcongr
  have hstep2 : 1 + 2 * c + (2 / 3 : ℝ) * c ^ 2 - 2 * c / (3 * ((n : ℝ) - 2)) ≤
      1 + 2 / ((n : ℝ) - 2) * (k : ℝ) ^ 2 +
        (2 / ((n : ℝ) - 2)) ^ 2 / 2 * (((k : ℝ) ^ 4 - (k : ℝ) ^ 2) / 3) := by
    have h1 : 2 * c ≤ 2 / ((n : ℝ) - 2) * (k : ℝ) ^ 2 := by
      calc 2 * c = 2 / ((n : ℝ) - 2) * (c * ((n : ℝ) - 2)) := by field_simp [hn2.ne']
        _ ≤ 2 / ((n : ℝ) - 2) * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hk2_ge (by positivity)
    have h2 : (2 / 3 : ℝ) * c ^ 2 - 2 * c / (3 * ((n : ℝ) - 2)) =
        (2 / ((n : ℝ) - 2)) ^ 2 / 2 * (((c * ((n : ℝ) - 2)) ^ 2 - c * ((n : ℝ) - 2)) / 3) := by
      field_simp [hn2.ne']
    have h3 : (2 / ((n : ℝ) - 2)) ^ 2 / 2 * (((c * ((n : ℝ) - 2)) ^ 2 - c * ((n : ℝ) - 2)) / 3) ≤
        (2 / ((n : ℝ) - 2)) ^ 2 / 2 * (((k : ℝ) ^ 4 - (k : ℝ) ^ 2) / 3) := by
      gcongr
    linarith
  linarith

/-- Explicit Chebyshev `1/3`-approximating polynomial for `allEqualFunction n`:
for `n ≥ 3` and `c > 0` satisfying `2 c + (2/3) c² - 2 c / (3 (n - 2)) > 1`, setting
`d = ⌈√(c (n - 2))⌉` and `k = if Even d then d else d + 1`, there exists a real function on
`{0, 1}ⁿ` of degree at most `k` within `1/3` of `allEqualFunction n`. -/
theorem exists_allEqual_approx_poly {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 < c)
    (hineq : 1 < 2 * c + (2 / 3 : ℝ) * c ^ 2 - 2 * c / (3 * ((n : ℝ) - 2))) :
    let d : ℕ := Nat.ceil (√(c * ((n : ℝ) - 2)))
    let k : ℕ := if Even d then d else d + 1
    ∃ p : BitString n → ℝ, p ∈ lowDegree ℝ (Fin n) k ∧
      ∀ x : BitString n, |p x - bitVal ℝ (allEqualFunction n x)| ≤ 1 / 3 := by
  intro d k
  have hk_even : Even k := by
    simp only [k]
    split_ifs with he
    · exact he
    · exact (Nat.not_even_iff_odd.mp he).add_one
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hT_ge2 : 2 ≤ (Chebyshev.T ℝ k).eval ((n : ℝ) / ((n : ℝ) - 2)) :=
    two_le_chebyshev_eval_of_const_ineq hn hc hineq
  have hT_pos : 0 < (Chebyshev.T ℝ k).eval ((n : ℝ) / ((n : ℝ) - 2)) := by linarith
  -- Construct `q(w) = (2 / (3 * T_k(n / (n - 2)))) * T_k((2w - n) / (n - 2))`
  let L : ℝ[X] := C (2 / ((n : ℝ) - 2)) * X - C ((n : ℝ) / ((n : ℝ) - 2))
  let q : ℝ[X] := C (2 / (3 * (Chebyshev.T ℝ k).eval ((n : ℝ) / ((n : ℝ) - 2)))) *
    (Chebyshev.T ℝ k).comp L
  have hL_deg : L.natDegree ≤ 1 :=
    natDegree_sub_C.le.trans ((natDegree_C_mul_le _ _).trans natDegree_X_le)
  have hq_deg : q.natDegree ≤ k := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left k hL_deg).trans_eq (mul_one k)
  refine ⟨fun x ↦ q.eval (weight x : ℝ), lowDegree_mono hq_deg (eval_weight_mem_lowDegree q),
    fun x ↦ ?_⟩
  have hL_eval : ∀ w : ℝ, L.eval w = (2 * w - (n : ℝ)) / ((n : ℝ) - 2) := fun w ↦ by
    simp only [L, eval_sub, eval_mul, eval_C, eval_X]; ring
  by_cases hbdry : weight x = 0 ∨ weight x = n
  · have hfx : allEqualFunction n x = true := (allEqualFunction_eq_true_iff x).mpr hbdry
    rw [hfx, bitVal_true]
    have hTval : (Chebyshev.T ℝ k).eval (L.eval (weight x : ℝ)) =
        (Chebyshev.T ℝ k).eval ((n : ℝ) / ((n : ℝ) - 2)) := by
      rcases hbdry with hw0 | hwn
      · rw [hw0, Nat.cast_zero, hL_eval]
        have hneg : (2 * (0 : ℝ) - (n : ℝ)) / ((n : ℝ) - 2) = -((n : ℝ) / ((n : ℝ) - 2)) := by ring
        rw [hneg, Chebyshev.T_eval_neg, Int.cast_negOnePow_natCast, hk_even.neg_one_pow, one_mul]
      · rw [hwn, hL_eval]
        congr 1; ring
    have hqx : q.eval (weight x : ℝ) = 2 / 3 := by
      simp only [q, eval_mul, eval_C, eval_comp, hTval]
      field_simp [hT_pos.ne']
    dsimp only
    rw [hqx]; norm_num
  · push Not at hbdry
    have hfx : allEqualFunction n x = false :=
      Bool.eq_false_iff.mpr (mt (allEqualFunction_eq_true_iff x).mp (by tauto))
    rw [hfx, bitVal_false, sub_zero]
    have hw_le : weight x ≤ n := by
      simpa [weight, Fintype.card_fin] using
        (card_le_univ ({i : Fin n | x i = true} : Finset (Fin n)))
    have hw1 : 1 ≤ weight x := by omega
    have hwn1 : weight x ≤ n - 1 := by omega
    have hL_abs : |L.eval (weight x : ℝ)| ≤ 1 := by
      rw [hL_eval, abs_div, abs_of_pos hn2, div_le_one hn2, abs_le]
      have hw1R : (1 : ℝ) ≤ weight x := by exact_mod_cast hw1
      have hwn1R : (weight x : ℝ) ≤ (n : ℝ) - 1 := by
        have : (weight x : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hwn1
        rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
      constructor <;> linarith
    have hT_abs : |(Chebyshev.T ℝ k).eval (L.eval (weight x : ℝ))| ≤ 1 :=
      Chebyshev.abs_eval_T_real_le_one k hL_abs
    simp only [q, eval_mul, eval_C, eval_comp, abs_mul,
      abs_of_pos (by positivity : 0 < 2 / (3 * (Chebyshev.T ℝ k).eval ((n : ℝ) / ((n : ℝ) - 2))))]
    calc 2 / (3 * (Chebyshev.T ℝ k).eval ((n : ℝ) / ((n : ℝ) - 2))) *
          |(Chebyshev.T ℝ k).eval (L.eval (weight x : ℝ))|
        ≤ 2 / (3 * (Chebyshev.T ℝ k).eval ((n : ℝ) / ((n : ℝ) - 2))) * 1 :=
          mul_le_mul_of_nonneg_left hT_abs (by positivity)
      _ ≤ 2 / (3 * 2) := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ = 1 / 3 := by norm_num

/-- Upper bound on the `1/3`-approximate degree of `allEqualFunction n`. -/
theorem allEqual_approxDegree_upper_bound {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 < c)
    (hineq : 1 < 2 * c + (2 / 3 : ℝ) * c ^ 2 - 2 * c / (3 * ((n : ℝ) - 2))) :
    let d : ℕ := Nat.ceil (√(c * ((n : ℝ) - 2)))
    approxDegree (1 / 3) (allEqualFunction n) ≤ if Even d then d else d + 1 := by
  intro d
  obtain ⟨p, hp_deg, hp_err⟩ := exists_allEqual_approx_poly hn hc hineq
  exact approxDegree_le_of_mem_lowDegree hp_deg fun x ↦ by
    have : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
    rw [this]
    exact hp_err x

/-- Upper bound on the `1/3`-approximate degree of `notAllEqualFunction n`. -/
theorem notAllEqual_approxDegree_upper_bound {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 < c)
    (hineq : 1 < 2 * c + (2 / 3 : ℝ) * c ^ 2 - 2 * c / (3 * ((n : ℝ) - 2))) :
    let d : ℕ := Nat.ceil (√(c * ((n : ℝ) - 2)))
    approxDegree (1 / 3) (notAllEqualFunction n) ≤ if Even d then d else d + 1 := by
  intro d
  obtain ⟨p, hp_deg, hp_err⟩ := exists_allEqual_approx_poly hn hc hineq
  refine approxDegree_le_of_mem_lowDegree (one_sub_mem_lowDegree hp_deg) fun x ↦ ?_
  have h13 : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
  rw [h13]
  have h1 := hp_err x
  rw [← abs_neg] at h1
  convert h1 using 2
  simp only [notAllEqualFunction_apply, bitVal_not, Pi.sub_apply, Pi.one_apply]
  ring

end CslibFrontier.Computability.QueryComplexity.ApproxDegreeBlockSensitivity
