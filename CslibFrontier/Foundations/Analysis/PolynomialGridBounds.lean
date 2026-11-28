module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Foundations.Analysis.MarkovBrothersHigher
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomial grid bounds and higher-derivative ratio inequalities

This module derives integer-grid supremum bounds and higher-derivative ratio inequalities from
the higher-order Markov brothers' inequality:

* **Quadratic-step Ehlich–Zeller grid bound**: if `p` has degree at most `d` and
  `|p(-1 + 2 k / n)| ≤ 1` for `k = 0, …, n` with `ρ = d² (d² - 1) / (6 n²) < 1`, then
  `‖p‖ ≤ (1 - ρ)⁻¹`.
* **Higher-derivative ratio inequalities**: lower bounds on `d² / n` from a lower bound on
  `sup_{x ∈ [0, n]} |p^{(k)}(x)|` when `p` is bounded in `[0, 1]` or `[-1/3, 4/3]` at `{0, …, n}`.
* **Iterated Rolle's theorem**: a real polynomial with `k + 1` distinct roots in `[a, b]` has a
  `k`-th derivative root in `(a, b)`.

## Main definitions

* `CslibFrontier.Foundations.Analysis.PolynomialGridBounds.oddDoubleFactorial`

## Main results

* `CslibFrontier.Foundations.Analysis.PolynomialGridBounds.ehlich_zeller_bound`
* `CslibFrontier.Foundations.Analysis.PolynomialGridBounds.exact_derivative_ratio_bound`
* `CslibFrontier.Foundations.Analysis.PolynomialGridBounds.approx_derivative_ratio_bound`
* `CslibFrontier.Foundations.Analysis.PolynomialGridBounds.exists_iterate_derivative_eq_zero`
-/

public section

namespace CslibFrontier.Foundations.Analysis.PolynomialGridBounds

open CslibFrontier.Foundations.Analysis.MarkovBrothersHigher Finset Polynomial Real

/-! ### Iterated Rolle's theorem for real polynomials -/

/-- One step of Rolle's theorem: if a real polynomial vanishes at `m + 1` strictly increasing
points in `[a, b]`, its derivative vanishes at `m` strictly increasing points in `(a, b)`. -/
private theorem exists_derivative_roots_strictMono {m : ℕ} {p : ℝ[X]} {a b : ℝ}
    {x : Fin (m + 1) → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ i, x i ∈ Set.Icc a b)
    (hx_root : ∀ i, p.eval (x i) = 0) :
    ∃ y : Fin m → ℝ, StrictMono y ∧ (∀ j, y j ∈ Set.Ioo a b) ∧
      ∀ j, (derivative p).eval (y j) = 0 := by
  have hex : ∀ j : Fin m, ∃ c ∈ Set.Ioo (x j.castSucc) (x j.succ), (derivative p).eval c = 0 := by
    intro j
    have hlt : x j.castSucc < x j.succ := hx_mono Fin.castSucc_lt_succ
    exact exists_hasDerivAt_eq_zero hlt p.continuous.continuousOn
      ((hx_root j.castSucc).trans (hx_root j.succ).symm)
      fun t _ ↦ p.hasDerivAt t
  choose y hy_mem hy_root using hex
  refine ⟨y, ?_, ?_, hy_root⟩
  · intro i j hij
    have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
    calc y i < x i.succ := (hy_mem i).2
      _ ≤ x j.castSucc := hx_mono.monotone hle
      _ < y j := (hy_mem j).1
  · intro j
    exact ⟨lt_of_le_of_lt (hx_mem j.castSucc).1 (hy_mem j).1,
      lt_of_lt_of_le (hy_mem j).2 (hx_mem j.succ).2⟩

/-- Iterated Rolle's theorem: if a real polynomial vanishes at `k + 1` strictly increasing points
in `[a, b]` with `1 ≤ k`, then its `k`-th derivative vanishes at some point in `(a, b)`. -/
theorem exists_iterate_derivative_eq_zero {k : ℕ} (hk : 1 ≤ k) {p : ℝ[X]} {a b : ℝ}
    {x : Fin (k + 1) → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ i, x i ∈ Set.Icc a b)
    (hx_root : ∀ i, p.eval (x i) = 0) :
    ∃ ξ ∈ Set.Ioo a b, (derivative^[k] p).eval ξ = 0 := by
  induction k generalizing p with
  | zero => omega
  | succ m ih =>
    obtain ⟨y, hy_mono, hy_mem, hy_root⟩ :=
      exists_derivative_roots_strictMono hx_mono hx_mem hx_root
    cases m with
    | zero =>
      exact ⟨y 0, hy_mem 0, by simpa using hy_root 0⟩
    | succ r =>
      obtain ⟨ξ, hξ_mem, hξ_root⟩ := ih (Nat.succ_pos r) hy_mono
        (fun i ↦ Set.Ioo_subset_Icc_self (hy_mem i)) hy_root
      refine ⟨ξ, hξ_mem, ?_⟩
      simpa [Function.iterate_succ_apply] using hξ_root

/-! ### Odd double factorial -/

/-- The odd double factorial `(2 k - 1)!! = ∏ l ∈ range k, (2 l + 1)`. -/
@[expose] public def oddDoubleFactorial (k : ℕ) : ℕ :=
  ∏ l ∈ range k, (2 * l + 1)

theorem oddDoubleFactorial_zero : oddDoubleFactorial 0 = 1 := rfl

theorem oddDoubleFactorial_succ (k : ℕ) :
    oddDoubleFactorial (k + 1) = (2 * k + 1) * oddDoubleFactorial k := by
  rw [oddDoubleFactorial, Finset.prod_range_succ, mul_comm]; rfl

theorem oddDoubleFactorial_pos (k : ℕ) : 0 < oddDoubleFactorial k :=
  Finset.prod_pos fun _ _ ↦ by omega

theorem oddDoubleFactorial_one : oddDoubleFactorial 1 = 1 := by decide
theorem oddDoubleFactorial_two : oddDoubleFactorial 2 = 3 := by decide
theorem oddDoubleFactorial_three : oddDoubleFactorial 3 = 15 := by decide
theorem oddDoubleFactorial_four : oddDoubleFactorial 4 = 105 := by decide
theorem oddDoubleFactorial_five : oddDoubleFactorial 5 = 945 := by decide

/-! ### Ehlich–Zeller quadratic-step grid bound -/

/-- Second-order Taylor remainder for a real polynomial at a stationary point: if `p'(ξ) = 0`,
there exists `θ` between `ξ` and `x` with `p(x) - p(ξ) = ((x - ξ)² / 2) * p''(θ)`. -/
private theorem exists_second_deriv_taylor_of_deriv_eq_zero (p : ℝ[X]) {ξ x : ℝ}
    (hderiv : (derivative p).eval ξ = 0) (hne : x ≠ ξ) :
    ∃ θ ∈ Set.Ioo (min ξ x) (max ξ x),
      p.eval x - p.eval ξ = ((x - ξ) ^ 2 / 2) * (derivative^[2] p).eval θ := by
  set A : ℝ := (p.eval x - p.eval ξ) / (x - ξ) ^ 2
  let g : ℝ[X] := p - C (p.eval ξ) - C A * (X - C ξ) ^ 2
  have hgξ : g.eval ξ = 0 := by simp [g]
  have hgx : g.eval x = 0 := by
    have hsq : (x - ξ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
    simp only [g, eval_sub, eval_C, eval_mul, eval_pow, eval_X, A]
    rw [div_mul_cancel₀ _ hsq, sub_self]
  have hg'ξ : (derivative g).eval ξ = 0 := by
    simp [g, derivative_sub, derivative_C, derivative_mul, derivative_pow, hderiv]
  have hmin_lt : min ξ x < max ξ x := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
  have hgeq : g.eval (min ξ x) = g.eval (max ξ x) := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_right h.le, max_eq_left h.le, hgx, hgξ]
    · rw [min_eq_left h.le, max_eq_right h.le, hgξ, hgx]
  obtain ⟨c, hc_mem, hc_root⟩ := exists_hasDerivAt_eq_zero hmin_lt g.continuous.continuousOn
    hgeq fun t _ ↦ g.hasDerivAt t
  have hc_ne : c ≠ ξ := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [max_eq_left h.le] at hc_mem; exact hc_mem.2.ne
    · rw [min_eq_left h.le] at hc_mem; exact hc_mem.1.ne'
  have hmin2_lt : min ξ c < max ξ c := by
    rcases lt_or_gt_of_ne hc_ne with h | h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
  have hg'eq : (derivative g).eval (min ξ c) = (derivative g).eval (max ξ c) := by
    rcases lt_or_gt_of_ne hc_ne with h | h
    · rw [min_eq_right h.le, max_eq_left h.le, hc_root, hg'ξ]
    · rw [min_eq_left h.le, max_eq_right h.le, hg'ξ, hc_root]
  obtain ⟨θ, hθ_mem, hθ_root⟩ := exists_hasDerivAt_eq_zero hmin2_lt
    (derivative g).continuous.continuousOn hg'eq fun t _ ↦ (derivative g).hasDerivAt t
  have hθ_in : θ ∈ Set.Ioo (min ξ x) (max ξ x) := by
    constructor
    · exact lt_of_le_of_lt (le_min (min_le_left ξ x) hc_mem.1.le) hθ_mem.1
    · exact lt_of_lt_of_le hθ_mem.2 (max_le (le_max_left ξ x) hc_mem.2.le)
  refine ⟨θ, hθ_in, ?_⟩
  have hg'' : (derivative (derivative g)).eval θ = (derivative^[2] p).eval θ - 2 * A := by
    have hd1 : derivative g = derivative p - C (2 * A) * (X - C ξ) := by
      simp only [g, derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_pow,
        derivative_X, mul_one, zero_mul, zero_add]
      simp only [map_mul, map_ofNat, Nat.cast_ofNat]
      ring
    rw [hd1, derivative_sub, derivative_C_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one, eval_sub, eval_C]
    rfl
  rw [hg''] at hθ_root
  have hsq : (x - ξ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
  have hA : (derivative^[2] p).eval θ = 2 * A := by linarith
  rw [hA]
  simp only [A]
  field_simp [hsq]

/-- **Ehlich–Zeller quadratic-step grid bound**:
let `p : ℝ[X]` have degree at most `d`, and suppose `n > 0` satisfies
`ρ = d²(d² - 1) / (6 n²) < 1` and `|p(-1 + 2 k / n)| ≤ 1` for all `k = 0, …, n`.
Then `‖p‖ ≤ 1 / (1 - ρ)`. -/
theorem ehlich_zeller_bound {d n : ℕ} (hn : 0 < n) {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hρ : ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1)) / (6 * (n : ℝ) ^ 2) < 1)
    (hgrid : ∀ k : ℕ, k ≤ n → |p.eval (-1 + 2 * (k : ℝ) / (n : ℝ))| ≤ 1) :
    polySupNorm p ≤ (1 - ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1)) / (6 * (n : ℝ) ^ 2))⁻¹ := by
  set ρ : ℝ := ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1)) / (6 * (n : ℝ) ^ 2)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ_nn : 0 ≤ ρ := by
    refine div_nonneg ?_ (by positivity)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      exact mul_nonneg (sq_nonneg _) (by nlinarith)
  have h1mρ : 0 < 1 - ρ := by linarith
  have h1_le : (1 : ℝ) ≤ (1 - ρ)⁻¹ := by
    rw [one_le_inv₀ h1mρ]; linarith
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_mem_Icc_abs_eval_eq_polySupNorm p
  set M : ℝ := polySupNorm p
  -- Boundary points `ξ = -1` and `ξ = 1` are grid points (`k = 0` and `k = n`)
  by_cases hξm1 : ξ = -1
  · have h0 := hgrid 0 (Nat.zero_le n)
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero] at h0
    rw [← hξ_eq, hξm1]
    exact h0.trans h1_le
  by_cases hξ1 : ξ = 1
  · have hn' := hgrid n le_rfl
    have hpt : -1 + 2 * (n : ℝ) / (n : ℝ) = 1 := by field_simp [hnR.ne']; ring
    rw [hpt] at hn'
    rw [← hξ_eq, hξ1]
    exact hn'.trans h1_le
  -- Interior maximum `ξ ∈ (-1, 1)` forces `p'(ξ) = 0`
  have hξ_ioo : ξ ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hξ_mem.1 (Ne.symm hξm1), lt_of_le_of_ne hξ_mem.2 hξ1⟩
  have hderiv0 : (derivative p).eval ξ = 0 := by
    have hmax_abs : IsLocalMax (fun t ↦ |p.eval t|) ξ := by
      refine Filter.eventually_of_mem (Icc_mem_nhds hξ_ioo.1 hξ_ioo.2) fun t ht ↦ ?_
      exact (abs_eval_le_polySupNorm p ht).trans_eq hξ_eq.symm
    rcases le_or_gt 0 (p.eval ξ) with hpξ | hpξ
    · have hmax : IsLocalMax p.eval ξ := hmax_abs.mono fun t ht ↦
        (le_abs_self (p.eval t)).trans (ht.trans_eq (abs_of_nonneg hpξ))
      exact Polynomial.deriv (p := p) ▸ hmax.deriv_eq_zero
    · have hmin : IsLocalMin p.eval ξ := hmax_abs.mono fun t ht ↦ by
        have h1 : -p.eval t ≤ -p.eval ξ :=
          (neg_le_abs (p.eval t)).trans (ht.trans_eq (abs_of_neg hpξ))
        linarith
      exact Polynomial.deriv (p := p) ▸ hmin.deriv_eq_zero
  -- Nearest grid point `x_k = -1 + 2k/n` satisfies `|x_k - ξ| ≤ 1 / n`
  set k : ℕ := ⌊(n : ℝ) * (ξ + 1) / 2 + 1 / 2⌋₊
  have hk_nn : 0 ≤ (n : ℝ) * (ξ + 1) / 2 + 1 / 2 := by nlinarith [hξ_mem.1]
  have hk_le : (k : ℝ) ≤ (n : ℝ) * (ξ + 1) / 2 + 1 / 2 := Nat.floor_le hk_nn
  have hk_lt : (n : ℝ) * (ξ + 1) / 2 + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_n : k ≤ n := by
    have h1 : (k : ℝ) < (n : ℝ) + 1 := by nlinarith [hξ_mem.2]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h1)
  set xk : ℝ := -1 + 2 * (k : ℝ) / (n : ℝ)
  have hxk_mem : xk ∈ Set.Icc (-1 : ℝ) 1 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk_n
    refine ⟨by simp only [xk]; have : 0 ≤ 2 * (k : ℝ) / (n : ℝ) := (by positivity); linarith, ?_⟩
    simp only [xk]
    have : 2 * (k : ℝ) / (n : ℝ) ≤ 2 := by rw [div_le_iff₀ hnR]; linarith
    linarith
  have hdist : |xk - ξ| ≤ 1 / (n : ℝ) := by
    have hdiff : xk - ξ = (2 * (k : ℝ) - (n : ℝ) * (ξ + 1)) / (n : ℝ) := by
      simp only [xk]; field_simp [hnR.ne']; ring
    rw [hdiff, abs_div, abs_of_pos hnR]
    refine div_le_div_of_nonneg_right ?_ hnR.le
    rw [abs_le]
    constructor <;> linarith
  by_cases hxkeq : xk = ξ
  · rw [← hξ_eq, ← hxkeq]
    exact (hgrid k hk_n).trans h1_le
  -- Second-order Taylor remainder + higher-order Markov for `k = 2`
  obtain ⟨θ, hθ_mem, htaylor⟩ := exists_second_deriv_taylor_of_deriv_eq_zero p hderiv0 hxkeq
  have hθ_Icc : θ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(le_min hξ_mem.1 hxk_mem.1).trans hθ_mem.1.le,
      hθ_mem.2.le.trans (max_le hξ_mem.2 hxk_mem.2)⟩
  have hmarkov2 := abs_eval_iterate_derivative_le_chebyshev hp
    (fun _ hy ↦ abs_eval_le_polySupNorm p hy) 2 hθ_Icc
  have hT2 : (derivative^[2] (Chebyshev.T ℝ d)).eval 1 =
      ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1)) / 3 := by
    rw [Chebyshev.iterate_derivative_T_eval_one_eq_div]
    simp [Finset.prod_range_succ]
  rw [hT2] at hmarkov2
  have hsq_le : (xk - ξ) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
    have h : (xk - ξ) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]; exact hdist)
    simpa [div_pow] using h
  have hM_le : M ≤ 1 + ρ * M := by
    have hpξ : p.eval ξ = p.eval xk - ((xk - ξ) ^ 2 / 2) * (derivative^[2] p).eval θ := by
      linarith
    have h1 : M ≤ |p.eval xk| + ((xk - ξ) ^ 2 / 2) * |(derivative^[2] p).eval θ| := by
      rw [← hξ_eq, hpξ]
      calc |p.eval xk - ((xk - ξ) ^ 2 / 2) * (derivative^[2] p).eval θ|
          ≤ |p.eval xk| + |((xk - ξ) ^ 2 / 2) * (derivative^[2] p).eval θ| := abs_sub _ _
        _ = |p.eval xk| + ((xk - ξ) ^ 2 / 2) * |(derivative^[2] p).eval θ| := by
            rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg (xk - ξ)) (by norm_num))]
    have h2 : ((xk - ξ) ^ 2 / 2) * |(derivative^[2] p).eval θ| ≤ ρ * M := by
      have hterm : ((xk - ξ) ^ 2 / 2) * |(derivative^[2] p).eval θ| ≤
          ((1 / (n : ℝ) ^ 2) / 2) * (((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1)) / 3 * M) :=
        mul_le_mul (div_le_div_of_nonneg_right hsq_le (by norm_num)) hmarkov2 (abs_nonneg _)
          (by positivity)
      refine hterm.trans_eq ?_
      simp only [ρ]; ring
    linarith [hgrid k hk_n]
  rw [inv_eq_one_div, le_div_iff₀ h1mρ]
  linarith

/-! ### Higher-derivative ratio inequalities on integer grids -/

/-- General symmetric-box higher-derivative ratio inequality on `[0, n]`:
if `p` has degree at most `d`, `|p(i) - 1/2| ≤ B` for `i = 0, …, n` (`B > 0`), and
`sup_{x ∈ [0, n]} |p^{(k)}(x)| ≥ c > 0` (`1 ≤ k`), then either `d² ≥ √6 n` or
`(1 - x²/6) * ((2k - 1)!! / 2^k) * (c / B) < x^k` for `x = d² / n`. -/
private theorem symmetric_box_derivative_ratio_bound {d n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    {p : ℝ[X]} (hp : p.natDegree ≤ d) {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hgrid : ∀ i : ℕ, i ≤ n → |p.eval (i : ℝ) - 1 / 2| ≤ B)
    (hder : c ≤ intervalSupNorm (derivative^[k] p) 0 n) :
    √6 * (n : ℝ) ≤ (d : ℝ) ^ 2 ∨
      (1 - ((d : ℝ) ^ 2 / (n : ℝ)) ^ 2 / 6) *
        ((oddDoubleFactorial k : ℝ) / (2 : ℝ) ^ k) * (c / B) <
        ((d : ℝ) ^ 2 / (n : ℝ)) ^ k := by
  rcases le_or_gt (√6 * (n : ℝ)) ((d : ℝ) ^ 2) with hlarge | hsmall
  · exact Or.inl hlarge
  right
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- Since `c > 0` and `k ≥ 1`, `p` cannot have degree `0`, so `1 ≤ d`
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    subst h0
    have hdk : derivative^[k] p = 0 := Polynomial.iterate_derivative_eq_zero (by omega)
    have hnorm0 : intervalSupNorm (derivative^[k] p) 0 n = 0 := by
      rw [hdk]
      exact le_antisymm (intervalSupNorm_le 0 hnR.le fun _ _ ↦ by simp)
        (intervalSupNorm_nonneg 0 hnR.le)
    linarith
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
  set x : ℝ := (d : ℝ) ^ 2 / (n : ℝ)
  set ρ : ℝ := ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1)) / (6 * (n : ℝ) ^ 2)
  have hx2_lt6 : x ^ 2 / 6 < 1 := by
    rw [div_lt_one (by norm_num : (0 : ℝ) < 6)]
    have hsq : ((d : ℝ) ^ 2) ^ 2 < 6 * (n : ℝ) ^ 2 := by
      have := sq_lt_sq' (by nlinarith [sqrt_nonneg 6]) hsmall
      rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at this
      exact this
    simp only [x, div_pow]
    rwa [div_lt_iff₀ (sq_pos_of_pos hnR)]
  have hρ_lt_x2 : ρ < x ^ 2 / 6 := by
    simp only [ρ, x, div_pow]
    rw [div_div, mul_comm ((n : ℝ) ^ 2) 6]
    exact div_lt_div_of_pos_right (by nlinarith) (by positivity)
  have hρ_lt1 : ρ < 1 := hρ_lt_x2.trans hx2_lt6
  -- Rescale `P(t) = (p((n / 2)(t + 1)) - 1/2) / B`
  let L : ℝ[X] := C ((n : ℝ) / 2) * (X + 1)
  let P : ℝ[X] := C B⁻¹ * (p.comp L - C (1 / 2 : ℝ))
  have hL_deg : L.natDegree ≤ 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    exact natDegree_add_le_of_degree_le natDegree_X_le (natDegree_one.le.trans (by decide))
  have hP_deg : P.natDegree ≤ d := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_sub_C.le.trans ?_)
    exact (natDegree_comp_le.trans (Nat.mul_le_mul_left _ hL_deg)).trans (by omega)
  have hP_grid : ∀ i : ℕ, i ≤ n → |P.eval (-1 + 2 * (i : ℝ) / (n : ℝ))| ≤ 1 := by
    intro i hi
    have hLi : L.eval (-1 + 2 * (i : ℝ) / (n : ℝ)) = (i : ℝ) := by
      simp only [L, eval_mul, eval_C, eval_add, eval_X, eval_one]
      field_simp [hnR.ne']; ring
    simp only [P, eval_mul, eval_C, eval_sub, eval_comp, hLi, abs_mul, abs_inv, abs_of_pos hB]
    rw [inv_mul_le_iff₀ hB, mul_one]
    exact hgrid i hi
  have hP_norm : polySupNorm P ≤ (1 - ρ)⁻¹ := ehlich_zeller_bound hn hP_deg hρ_lt1 hP_grid
  -- Chain rule for `k`-th derivative of `P`
  have hP_iter : ∀ r : ℕ, 1 ≤ r →
      derivative^[r] P = C (B⁻¹ * ((n : ℝ) / 2) ^ r) * (derivative^[r] p).comp L := by
    intro r hr
    have hL' : derivative L = C ((n : ℝ) / 2) := by
      simp [L, derivative_add, derivative_X, derivative_one]
    induction r with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        rw [Function.iterate_succ_apply', Function.iterate_zero_apply,
          Function.iterate_succ_apply', Function.iterate_zero_apply]
        simp only [P, derivative_C_mul, derivative_sub, derivative_C, sub_zero,
          derivative_comp, hL']
        rw [← mul_assoc, ← map_mul, zero_add, pow_one]
      | succ s =>
        conv_lhs => rw [Function.iterate_succ_apply']
        conv_rhs => rw [Function.iterate_succ_apply']
        rw [ih (Nat.succ_pos s), derivative_C_mul, derivative_comp, hL', ← mul_assoc, ← map_mul]
        congr 2
        ring
  -- Lower bound `polySupNorm (derivative^[k] P) ≥ (c / B) * (n / 2)^k`
  have hPk_lower : (c / B) * ((n : ℝ) / 2) ^ k ≤ polySupNorm (derivative^[k] P) := by
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      exists_mem_Icc_abs_eval_eq_intervalSupNorm (derivative^[k] p) hnR.le
    set t : ℝ := 2 * ξ / (n : ℝ) - 1
    have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · simp only [t]
        have : 0 ≤ 2 * ξ / (n : ℝ) := div_nonneg (by linarith [hξ_mem.1]) hnR.le
        linarith
      · simp only [t]
        have : 2 * ξ / (n : ℝ) ≤ 2 := by rw [div_le_iff₀ hnR]; linarith [hξ_mem.2]
        linarith
    have hLt : L.eval t = ξ := by
      simp only [L, t, eval_mul, eval_C, eval_add, eval_X, eval_one]
      field_simp [hnR.ne']; ring
    have h1 := abs_eval_le_polySupNorm (derivative^[k] P) ht_mem
    conv_lhs at h1 => rw [hP_iter k hk]
    rw [eval_mul, eval_C, eval_comp, hLt, abs_mul,
      abs_of_pos (by positivity : 0 < B⁻¹ * ((n : ℝ) / 2) ^ k), hξ_eq] at h1
    calc (c / B) * ((n : ℝ) / 2) ^ k = (B⁻¹ * ((n : ℝ) / 2) ^ k) * c := by ring
      _ ≤ (B⁻¹ * ((n : ℝ) / 2) ^ k) * intervalSupNorm (derivative^[k] p) 0 n :=
          mul_le_mul_of_nonneg_left hder (by positivity)
      _ ≤ polySupNorm (derivative^[k] P) := h1
  -- Upper bound via sharp higher-order Markov: `T_d^{(k)}(1) ≤ d^{2k} / (2k - 1)!!`
  have hT_le : (derivative^[k] (Chebyshev.T ℝ d)).eval 1 ≤
      ((d : ℝ) ^ 2) ^ k / (oddDoubleFactorial k : ℝ) := by
    rw [Chebyshev.iterate_derivative_T_eval_one_eq_div]
    push_cast
    have hden_eq : (∏ l ∈ range k, (2 * (l : ℝ) + 1)) = (oddDoubleFactorial k : ℝ) := by
      simp [oddDoubleFactorial]
    rw [hden_eq]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    by_cases hkd : k ≤ d
    · calc ∏ l ∈ range k, ((d : ℝ) ^ 2 - (l : ℝ) ^ 2)
          ≤ ∏ _l ∈ range k, ((d : ℝ) ^ 2) := by
            refine Finset.prod_le_prod₀ (fun l hl ↦ ?_) (fun l _ ↦ ?_)
            · have : (l : ℝ) < d := by exact_mod_cast ((mem_range.mp hl).trans_le hkd)
              nlinarith [Nat.cast_nonneg (α := ℝ) l]
            · nlinarith [sq_nonneg (l : ℝ)]
        _ = ((d : ℝ) ^ 2) ^ k := by simp
    · have h0 : ∏ l ∈ range k, ((d : ℝ) ^ 2 - (l : ℝ) ^ 2) = 0 :=
        Finset.prod_eq_zero (mem_range.mpr (by omega : d < k)) (by simp)
      rw [h0]; positivity
  have hmarkov := markov_brothers_inequality_sharp hP_deg k
  have hchain : (c / B) * ((n : ℝ) / 2) ^ k ≤
      ((d : ℝ) ^ 2) ^ k / (oddDoubleFactorial k : ℝ) * (1 - ρ)⁻¹ := by
    calc (c / B) * ((n : ℝ) / 2) ^ k
        ≤ polySupNorm (derivative^[k] P) := hPk_lower
      _ ≤ (derivative^[k] (Chebyshev.T ℝ d)).eval 1 * polySupNorm P := hmarkov
      _ ≤ ((d : ℝ) ^ 2) ^ k / (oddDoubleFactorial k : ℝ) * (1 - ρ)⁻¹ :=
          mul_le_mul hT_le hP_norm (polySupNorm_nonneg P) (by positivity)
  have hodd_pos : (0 : ℝ) < (oddDoubleFactorial k : ℝ) := by
    exact_mod_cast oddDoubleFactorial_pos k
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  have h_le : (1 - ρ) * ((oddDoubleFactorial k : ℝ) / (2 : ℝ) ^ k) * (c / B) ≤ x ^ k := by
    have hmul := mul_le_mul_of_nonneg_left hchain (mul_pos h1mρ_pos hodd_pos).le
    have hlhs : (1 - ρ) * (oddDoubleFactorial k : ℝ) * ((c / B) * ((n : ℝ) / 2) ^ k) =
        ((1 - ρ) * ((oddDoubleFactorial k : ℝ) / (2 : ℝ) ^ k) * (c / B)) * (n : ℝ) ^ k := by
      rw [div_pow]; ring
    have hrhs : (1 - ρ) * (oddDoubleFactorial k : ℝ) *
        (((d : ℝ) ^ 2) ^ k / (oddDoubleFactorial k : ℝ) * (1 - ρ)⁻¹) = ((d : ℝ) ^ 2) ^ k := by
      field_simp [hodd_pos.ne', h1mρ_pos.ne']
    rw [hlhs, hrhs] at hmul
    simp only [x, div_pow]
    rwa [le_div_iff₀ (pow_pos hnR k)]
  have hstrict : (1 - x ^ 2 / 6) * ((oddDoubleFactorial k : ℝ) / (2 : ℝ) ^ k) * (c / B) <
      (1 - ρ) * ((oddDoubleFactorial k : ℝ) / (2 : ℝ) ^ k) * (c / B) := by
    have hfac_pos : 0 < ((oddDoubleFactorial k : ℝ) / (2 : ℝ) ^ k) * (c / B) := by positivity
    rw [mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) hfac_pos
  exact hstrict.trans_le h_le

/-- **Higher-derivative ratio bound on `[0, 1]` integer grids**:
let `p : ℝ[X]` have degree at most `d`, `0 ≤ p(i) ≤ 1` for all `i = 0, …, n` (`n > 0`), and
`sup_{x ∈ [0, n]} |p^{(k)}(x)| ≥ c > 0` (`k ≥ 1`). Then either `d² ≥ √6 n` or `x = d² / n`
satisfies `(1 - x²/6) * ((2k - 1)!! / 2^{k - 1}) * c < x^k`. -/
theorem exact_derivative_ratio_bound {d n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) {p : ℝ[X]}
    (hp : p.natDegree ≤ d) {c : ℝ} (hc : 0 < c)
    (hgrid : ∀ i : ℕ, i ≤ n → p.eval (i : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (hder : c ≤ intervalSupNorm (derivative^[k] p) 0 n) :
    √6 * (n : ℝ) ≤ (d : ℝ) ^ 2 ∨
      (1 - ((d : ℝ) ^ 2 / (n : ℝ)) ^ 2 / 6) *
        ((oddDoubleFactorial k : ℝ) / (2 : ℝ) ^ (k - 1)) * c <
        ((d : ℝ) ^ 2 / (n : ℝ)) ^ k := by
  have hbox := symmetric_box_derivative_ratio_bound hn hk hp (B := 1 / 2) (by norm_num) hc
    (fun i hi ↦ abs_le.mpr ⟨by linarith [(hgrid i hi).1], by linarith [(hgrid i hi).2]⟩) hder
  refine hbox.imp_right fun h ↦ ?_
  have h2pow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  convert h using 1
  rw [h2pow]
  field_simp

/-- **Higher-derivative ratio bound on `[-1/3, 4/3]` integer grids**:
let `p : ℝ[X]` have degree at most `d`, `-1/3 ≤ p(i) ≤ 4/3` for all `i = 0, …, n` (`n > 0`), and
`sup_{x ∈ [0, n]} |p^{(k)}(x)| ≥ c > 0` (`k ≥ 1`). Then either `d² ≥ √6 n` or `x = d² / n`
satisfies `(1 - x²/6) * ((2k - 1)!! / 2^k) * (6 c / 5) < x^k`. -/
theorem approx_derivative_ratio_bound {d n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) {p : ℝ[X]}
    (hp : p.natDegree ≤ d) {c : ℝ} (hc : 0 < c)
    (hgrid : ∀ i : ℕ, i ≤ n → p.eval (i : ℝ) ∈ Set.Icc (-(1 / 3) : ℝ) (4 / 3))
    (hder : c ≤ intervalSupNorm (derivative^[k] p) 0 n) :
    √6 * (n : ℝ) ≤ (d : ℝ) ^ 2 ∨
      (1 - ((d : ℝ) ^ 2 / (n : ℝ)) ^ 2 / 6) *
        ((oddDoubleFactorial k : ℝ) / (2 : ℝ) ^ k) * (6 * c / 5) <
        ((d : ℝ) ^ 2 / (n : ℝ)) ^ k := by
  have hbox := symmetric_box_derivative_ratio_bound hn hk hp (B := 5 / 6) (by norm_num) hc
    (fun i hi ↦ abs_le.mpr ⟨by linarith [(hgrid i hi).1], by linarith [(hgrid i hi).2]⟩) hder
  refine hbox.imp_right fun h ↦ ?_
  convert h using 1
  ring

end CslibFrontier.Foundations.Analysis.PolynomialGridBounds
