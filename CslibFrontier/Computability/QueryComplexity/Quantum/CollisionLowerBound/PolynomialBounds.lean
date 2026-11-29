/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete polynomial bounds for quantum query lower bounds

This module proves analytic inequalities for real univariate and multivariate polynomials bounded on
integer grids, building on Bernstein's, Markov's, and Ehlich–Zeller's inequalities in
`CslibFrontier.Foundations.Analysis.MarkovBrothersInequality`:

* **Chebyshev extremal growth outside `[-1, 1]`** (`Cslib.Quantum.abs_eval_le_mul_eval_T_of_one_le`,
  `Cslib.Quantum.eval_T_one_add_le_pow`, `Cslib.Quantum.eval_T_one_add_le_three`): a real polynomial
  `p` of degree at most `d` with `|p| ≤ B` on `[-1, 1]` satisfies `|p(x)| ≤ B * T_d(x)` for all
  `x ≥ 1`, and `T_d(1 + μ) ≤ 3` whenever `1 ≤ d` and `8 d² μ ≤ 1`.
* **Global discrete-to-continuous bound** (`Cslib.Quantum.abs_eval_le_two_pow_mul_of_forall_nat`):
  a real polynomial of degree at most `d` with `|p(k)| ≤ B` at the integers `0, …, L` (`d ≤ L`)
  satisfies `|p(x)| ≤ 2^d B` on `[0, L]`, by Lagrange interpolation on a window of `d + 1`
  consecutive integers.
* **Interior discrete-to-continuous and step bounds** (`Cslib.Quantum.localizedBell`,
  `Cslib.Quantum.abs_eval_le_two_mul_of_forall_nat`,
  `Cslib.Quantum.interior_step_bound_of_forall_nat`): multiplying `p` by the localized Bernstein
  bell polynomial `localizedBell t W (3 * d) = (1 - ((X - t) / W)²)^(3 d)` damps the boundary to
  `≤ B`, allowing Bernstein's inequality on the interior `[t - W, t + W] ⊆ [0, L]` to yield
  `|p(t)| ≤ 2 B` as soon as `14 d ≤ W` (linear rather than quadratic in `d`), and consequently
  `W |p(k₀ + 1) - p(k₀)| ≤ 56 B d`.
* **Trivariate divisibility-grid degree lower bound** (`Cslib.Quantum.IsDivisibilityGridPoint`,
  `Cslib.Quantum.trivariate_grid_degree_lower_bound`): a real polynomial `Q(m, a, b)` of total
  degree at most `D` taking values in `[0, 1]` at all integer triples `(m, a, b)` satisfying
  `IsDivisibilityGridPoint N m a b` (`m ≤ N`, `a > 0`, `b > 0`, `a ∣ m`, `b ∣ (N - m)`), whose
  values at `(m₀, r₀, r₀)` and `(m₀, 1, 1)` (for `m₀ = (N / r₀ / 2) * r₀`, `2 ≤ r₀`, `r₀ ∣ N`)
  differ by at least `δ > 0`, satisfies `δ N ≤ 1440 r₀ D³`.

## Main definitions

* `Cslib.Quantum.localizedBell`: the localized Bernstein bell polynomial `(1 - ((X - t) / W)²)^m`.
* `Cslib.Quantum.IsDivisibilityGridPoint`: the two-block divisibility lattice predicate
  `m ≤ N ∧ 0 < a ∧ 0 < b ∧ a ∣ m ∧ b ∣ (N - m)`.

## Main results

* `Cslib.Quantum.abs_eval_le_mul_eval_T_of_one_le`: Chebyshev extremal bound for `x ≥ 1`.
* `Cslib.Quantum.eval_T_one_add_le_three`: `T_d(1 + μ) ≤ 3` for `8 d² μ ≤ 1`.
* `Cslib.Quantum.abs_eval_le_two_pow_mul_of_forall_nat`: `|p(x)| ≤ 2^d B` on `[0, L]`.
* `Cslib.Quantum.abs_eval_le_two_mul_of_forall_nat`: `|p(t)| ≤ 2 B` on an interior point at
  distance `W ≥ 14 d` from the boundary of `[0, L]`.
* `Cslib.Quantum.interior_step_bound_of_forall_nat`: interior discrete derivative bound
  `W |p(k₀ + 1) - p(k₀)| ≤ 56 B d`.
* `Cslib.Quantum.trivariate_grid_degree_lower_bound`: `δ N ≤ 1440 r₀ D³` on the two-block
  divisibility grid.
-/

public section

namespace Cslib.Quantum

open Finset Polynomial Real
open Set (Icc Ioo)

/-! ### Chebyshev extremal growth outside `[-1, 1]` -/

section ChebyshevGrowth

/-- A real polynomial `p` of degree at most `d` bounded by `B` on `[-1, 1]` satisfies
`p(x) ≤ B * T_d(x)` for every `x ≥ 1` (signed half of the extremal bound). -/
private theorem eval_le_mul_eval_T_of_one_le {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) {B : ℝ}
    (hM : ∀ y ∈ Icc (-1 : ℝ) 1, |p.eval y| ≤ B) {x : ℝ} (hx : 1 ≤ x) :
    p.eval x ≤ B * (Chebyshev.T ℝ d).eval x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hp0 : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)
    have h0 := (abs_le.mp (hM 0 ⟨by norm_num, by norm_num⟩)).2
    rw [hp0, eval_C] at h0 ⊢
    simp only [Nat.cast_zero, Chebyshev.T_zero, eval_one, mul_one]
    exact h0
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · simpa using (abs_le.mp (hM 1 ⟨by norm_num, le_rfl⟩)).2
  by_contra hlt
  push Not at hlt
  have hT_ge : 1 ≤ (Chebyshev.T ℝ d).eval x := Chebyshev.one_le_eval_T_real d hx
  have hT_pos : 0 < (Chebyshev.T ℝ d).eval x := lt_of_lt_of_le zero_lt_one hT_ge
  set c : ℝ := p.eval x / (Chebyshev.T ℝ d).eval x
  have hBc : B < c := (lt_div_iff₀ hT_pos).mpr hlt
  set g : ℝ[X] := C c * Chebyshev.T ℝ d - p
  have hg_deg : g.natDegree ≤ d := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ hp)
    refine (natDegree_C_mul_le c _).trans ?_
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hd_ne : d ≠ 0 := hd.ne'
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let t : ℕ → ℝ := fun k => cos ((k : ℝ) * π / d)
  have ht_mem (k : ℕ) : t k ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_le_cos _, cos_le_one _⟩
  have ht_anti : ∀ {i j : ℕ}, i < j → j ≤ d → t j < t i := by
    intro i j hij hjd
    refine strictAntiOn_cos ?_ ?_ ?_
    · refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hdR]
      nlinarith [pi_pos, show (i : ℝ) ≤ d from mod_cast (hij.le.trans hjd)]
    · refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hdR]
      nlinarith [pi_pos, show (j : ℝ) ≤ d from mod_cast hjd]
    · exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) pi_pos) hdR
  have hg_sign (k : ℕ) :
      (Even k → 0 < g.eval (t k)) ∧ (Odd k → g.eval (t k) < 0) := by
    have hTk : (Chebyshev.T ℝ d).eval (t k) = (k : ℤ).negOnePow :=
      Chebyshev.eval_T_real_cos_int_mul_pi_div hd_ne
    have hpk := abs_le.mp (hM (t k) (ht_mem k))
    have hgev : g.eval (t k) = c * (k : ℤ).negOnePow - p.eval (t k) := by
      simp only [g, eval_sub, eval_mul, eval_C, hTk]
    refine ⟨fun hev => ?_, fun hodd => ?_⟩
    · rw [hgev, Int.negOnePow_even _ ((Int.even_natCast k).mpr hev)]
      simp only [Units.val_one, Int.cast_one, mul_one]
      linarith
    · rw [hgev, Int.negOnePow_odd _ ((Int.odd_natCast k).mpr hodd)]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
      linarith
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hpos := (hg_sign 0).1 Even.zero
    rw [hg0, eval_zero] at hpos
    exact lt_irrefl 0 hpos
  have hex_root (k : ℕ) (hk : k < d) : ∃ r ∈ Ioo (t (k + 1)) (t k), g.eval r = 0 := by
    have hord : t (k + 1) < t k := ht_anti (Nat.lt_succ_self k) (Nat.succ_le_of_lt hk)
    rcases Nat.even_or_odd k with hev | hodd
    · have h1 : g.eval (t (k + 1)) < 0 := (hg_sign (k + 1)).2 hev.add_one
      have h2 : 0 < g.eval (t k) := (hg_sign k).1 hev
      exact intermediate_value_Ioo hord.le g.continuous.continuousOn ⟨h1, h2⟩
    · have h1 : 0 < g.eval (t (k + 1)) := (hg_sign (k + 1)).1 hodd.add_one
      have h2 : g.eval (t k) < 0 := (hg_sign k).2 hodd
      exact intermediate_value_Ioo' hord.le g.continuous.continuousOn ⟨h2, h1⟩
  choose r hr_mem hr_zero using hex_root
  let rootFn : Fin (d + 1) → ℝ := fun i =>
    if h : i.1 < d then r i.1 h else x
  have hroot_mem (i : Fin (d + 1)) : rootFn i ∈ g.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hg_ne, IsRoot.def]
    dsimp only [rootFn]
    split_ifs with h
    · exact hr_zero i.1 h
    · simp only [g, eval_sub, eval_mul, eval_C, c, div_mul_cancel₀ _ hT_pos.ne', sub_self]
  have hroot_inj : Function.Injective rootFn := by
    have hne : ∀ {i j : Fin (d + 1)}, i < j → rootFn i ≠ rootFn j := by
      intro i j hij
      dsimp only [rootFn]
      by_cases hi : i.1 < d
      · by_cases hj : j.1 < d
        · simp only [hi, hj, ↓reduceDIte]
          have hj_le : t j.1 ≤ t (i.1 + 1) := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with hEq | hLt
            · rw [← hEq]
            · exact (ht_anti hLt hj.le).le
          exact ne_of_gt (lt_trans (hr_mem j.1 hj).2 (lt_of_le_of_lt hj_le (hr_mem i.1 hi).1))
        · simp only [hi, hj, ↓reduceDIte]
          exact ne_of_lt (lt_trans (hr_mem i.1 hi).2 (lt_of_le_of_lt (cos_le_one _) hx_gt))
      · omega
    intro i j heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd heq (hne hij)
    · rfl
    · exact absurd heq.symm (hne hji)
  have hcard : d + 1 ≤ g.roots.toFinset.card := by
    calc
      d + 1 = (univ.image rootFn).card := by
        rw [card_image_of_injective _ hroot_inj, card_univ, Fintype.card_fin]
      _ ≤ g.roots.toFinset.card := card_le_card fun y hy => by
        obtain ⟨i, -, rfl⟩ := mem_image.mp hy
        exact hroot_mem i
  have hbound : g.roots.toFinset.card ≤ d :=
    (Multiset.toFinset_card_le g.roots).trans ((card_roots' g).trans hg_deg)
  omega

/-- **Chebyshev extremal bound outside `[-1, 1]`**: a real polynomial `p` of degree at most `d` with
`|p| ≤ B` on `[-1, 1]` satisfies `|p(x)| ≤ B * T_d(x)` for all `x ≥ 1`. -/
theorem abs_eval_le_mul_eval_T_of_one_le {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) {B : ℝ}
    (hM : ∀ y ∈ Icc (-1 : ℝ) 1, |p.eval y| ≤ B) {x : ℝ} (hx : 1 ≤ x) :
    |p.eval x| ≤ B * (Chebyshev.T ℝ d).eval x := by
  refine abs_le.mpr ⟨?_, eval_le_mul_eval_T_of_one_le hp hM hx⟩
  have hneg := eval_le_mul_eval_T_of_one_le (d := d) (p := -p)
    (by rw [natDegree_neg]; exact hp)
    (fun y hy => by simpa only [eval_neg, abs_neg] using hM y hy) hx
  rw [eval_neg] at hneg
  linarith

/-- Explicit upper bound on `T_d(1 + μ)` for `μ ≥ 0`:
`T_d(1 + μ) ≤ (1 + μ + √(2 μ + μ²))^d`. -/
theorem eval_T_one_add_le_pow (d : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (Chebyshev.T ℝ d).eval (1 + μ) ≤ (1 + μ + √(2 * μ + μ ^ 2)) ^ d := by
  set r : ℝ := 1 + μ + √(2 * μ + μ ^ 2)
  have hr_ge : 1 ≤ r := by
    have : 0 ≤ √(2 * μ + μ ^ 2) := sqrt_nonneg _
    linarith
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge
  have hsq : √(2 * μ + μ ^ 2) ^ 2 = 2 * μ + μ ^ 2 := sq_sqrt (by positivity)
  have hr_inv : r + r⁻¹ = 2 * (1 + μ) := by
    have hmul : r * (1 + μ - √(2 * μ + μ ^ 2)) = 1 := by
      dsimp only [r]
      linear_combination -hsq
    have hinv : r⁻¹ = 1 + μ - √(2 * μ + μ ^ 2) :=
      inv_eq_of_mul_eq_one_right hmul
    rw [hinv]
    dsimp only [r]
    ring
  have hclosed : ∀ k : ℕ, (Chebyshev.T ℝ k).eval (1 + μ) = (r ^ k + (r⁻¹) ^ k) / 2 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 => simp
      | 1 =>
        simp only [Nat.cast_one, Chebyshev.T_one, eval_X, pow_one]
        linarith
      | k + 2 =>
        have h1 := ih k (by omega)
        have h2 := ih (k + 1) (by omega)
        have hrec : (Chebyshev.T ℝ (k + 2 : ℕ)).eval (1 + μ) =
            2 * (1 + μ) * (Chebyshev.T ℝ (k + 1 : ℕ)).eval (1 + μ) -
              (Chebyshev.T ℝ k).eval (1 + μ) := by
          simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Chebyshev.T_add_two, eval_sub,
            eval_mul, eval_ofNat, eval_X]
        rw [hrec, h1, h2, ← hr_inv]
        have hr1 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr_pos.ne'
        rw [pow_succ, pow_succ, pow_succ, pow_succ]
        calc
          (r + r⁻¹) * ((r ^ k * r + r⁻¹ ^ k * r⁻¹) / 2) - (r ^ k + r⁻¹ ^ k) / 2
              = (r ^ k * r * r + r⁻¹ ^ k * r⁻¹ * r⁻¹ +
                  (r ^ k + r⁻¹ ^ k) * (r * r⁻¹ - 1)) / 2 := by ring
          _ = (r ^ k * r * r + r⁻¹ ^ k * r⁻¹ * r⁻¹) / 2 := by rw [hr1]; ring
  rw [hclosed d]
  have hinv_le : (r⁻¹) ^ d ≤ r ^ d :=
    pow_le_pow_left₀ (by positivity) ((inv_le_one_of_one_le₀ hr_ge).trans hr_ge) d
  linarith

/-- For `1 ≤ d` and `0 ≤ μ` with `8 d² μ ≤ 1`, `T_d(1 + μ) ≤ 3`. -/
theorem eval_T_one_add_le_three {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 ≤ μ)
    (hbound : 8 * (d : ℝ) ^ 2 * μ ≤ 1) :
    (Chebyshev.T ℝ d).eval (1 + μ) ≤ 3 := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hd1
  have hd_sq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hμ_le_d : μ ≤ 1 / (8 * d) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hμ_le_1 : μ ≤ 1 := by nlinarith
  have hrad : 2 * μ + μ ^ 2 ≤ (3 / (4 * (d : ℝ))) ^ 2 := by
    have h1 : 2 * μ + μ ^ 2 ≤ 3 * μ := by nlinarith
    have h2 : 3 * μ ≤ 9 / (16 * (d : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc
      2 * μ + μ ^ 2 ≤ 3 * μ := h1
      _ ≤ 9 / (16 * (d : ℝ) ^ 2) := h2
      _ = (3 / (4 * (d : ℝ))) ^ 2 := by ring
  have hsqrt : √(2 * μ + μ ^ 2) ≤ 3 / (4 * d) :=
    (sqrt_le_sqrt hrad).trans_eq (sqrt_sq (by positivity))
  have hstep : 1 + μ + √(2 * μ + μ ^ 2) ≤ 1 + 1 / d := by
    have : 1 / (8 * (d : ℝ)) + 3 / (4 * d) ≤ 1 / d := by
      rw [div_add_div _ _ (by positivity) (by positivity)]
      rw [div_le_div_iff₀ (by positivity) hd_pos]
      nlinarith
    linarith
  calc
    (Chebyshev.T ℝ d).eval (1 + μ) ≤ (1 + μ + √(2 * μ + μ ^ 2)) ^ d :=
      eval_T_one_add_le_pow d hμ
    _ ≤ (1 + 1 / (d : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hstep d
    _ ≤ (Real.exp (1 / (d : ℝ))) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (d : ℝ))]) d
    _ = Real.exp ((d : ℝ) * (1 / d)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp 1 := by rw [mul_one_div_cancel hd_pos.ne']
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

end ChebyshevGrowth

/-! ### Global `2^d B` bound via Lagrange interpolation on consecutive integers -/

section GlobalDiscreteBound

/-- Combinatorial factorial inequality `(r + 1)! * (k + 1)! ≤ (r + k + 1)!`. -/
private theorem factorial_succ_mul_factorial_succ_le (r k : ℕ) :
    (r + 1).factorial * (k + 1).factorial ≤ (r + k + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (r + 1).factorial * (k + 2).factorial =
          (k + 2) * ((r + 1).factorial * (k + 1).factorial) := by
        rw [Nat.factorial_succ (k + 1)]
        ring
      _ ≤ (k + 2) * (r + k + 1).factorial := Nat.mul_le_mul_left _ ih
      _ ≤ (r + k + 2) * (r + k + 1).factorial := Nat.mul_le_mul_right _ (by omega)
      _ = (r + (k + 1) + 1).factorial := by
        rw [show r + (k + 1) + 1 = (r + k + 1) + 1 by omega, Nat.factorial_succ (r + k + 1)]

/-- For `y ∈ [0, d]` and `j ≤ d`, the product `∏_{i ∈ range (d + 1) \ {j}} |y - i|` is at most
`d!`. -/
private theorem prod_abs_sub_le_factorial {d j : ℕ} (hj : j ≤ d) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) d) :
    ∏ i ∈ (range (d + 1)).erase j, |y - (i : ℝ)| ≤ (d.factorial : ℝ) := by
  rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
  · by_cases hjd : j = d
    · subst hjd
      have hset : (range (j + 1)).erase j = range j := by
        ext i
        simp only [mem_erase, mem_range]
        omega
      rw [hset]
      have hprod : ∏ i ∈ range j, |(j : ℝ) - (i : ℝ)| = (j.factorial : ℝ) := by
        have h1 : ∏ i ∈ range j, |(j : ℝ) - (i : ℝ)| =
            ∏ i ∈ range j, ((j - i : ℕ) : ℝ) := by
          refine prod_congr rfl fun i hi => ?_
          have hij : i ≤ j := (mem_range.mp hi).le
          rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)), Nat.cast_sub hij]
        rw [h1, ← Nat.cast_prod]
        congr 1
        have hbij : ∏ i ∈ range j, (j - i) = ∏ k ∈ range j, (k + 1) := by
          refine Finset.prod_bij (fun i _ => j - 1 - i) (fun i hi => by
              rw [mem_range] at hi ⊢; omega)
            (fun i₁ hi₁ i₂ hi₂ h => by rw [mem_range] at hi₁ hi₂; omega)
            (fun k hk => ⟨j - 1 - k, by rw [mem_range] at hk ⊢; omega, by
              rw [mem_range] at hk; omega⟩)
            (fun i hi => by rw [mem_range] at hi; omega)
        rw [hbij, Finset.prod_range_add_one_eq_factorial]
      exact hprod.le
    · have hd_mem : d ∈ (range (d + 1)).erase j :=
        mem_erase.mpr ⟨Ne.symm hjd, mem_range.mpr (Nat.lt_succ_self d)⟩
      rw [Finset.prod_eq_zero hd_mem (by simp)]
      positivity
  · set r : ℕ := ⌊y⌋₊
    have hr_le : (r : ℝ) ≤ y := Nat.floor_le hy.1
    have hy_lt_r : y < (r : ℝ) + 1 := Nat.lt_floor_add_one y
    have hr_lt : r < d := (Nat.floor_lt hy.1).mpr hy_lt
    have hle_full : ∏ i ∈ (range (d + 1)).erase j, |y - (i : ℝ)| ≤
        ∏ i ∈ range (d + 1), if i ≤ r then ((r + 1 - i : ℕ) : ℝ) else ((i - r : ℕ) : ℝ) := by
      have hterm (i : ℕ) : |y - (i : ℝ)| ≤
          if i ≤ r then ((r + 1 - i : ℕ) : ℝ) else ((i - r : ℕ) : ℝ) := by
        split_ifs with hir
        · rw [abs_of_nonneg (by linarith [show (i : ℝ) ≤ r from Nat.cast_le.mpr hir]),
            Nat.cast_sub (by omega)]
          push_cast
          linarith
        · have hri : r + 1 ≤ i := by omega
          rw [abs_of_nonpos (by linarith [show (r : ℝ) + 1 ≤ i from by exact_mod_cast hri]),
            Nat.cast_sub (by omega)]
          linarith
      calc
        ∏ i ∈ (range (d + 1)).erase j, |y - (i : ℝ)| ≤
            ∏ i ∈ (range (d + 1)).erase j,
              (if i ≤ r then ((r + 1 - i : ℕ) : ℝ) else ((i - r : ℕ) : ℝ)) := by
          gcongr with i _
          exact hterm i
        _ ≤ ∏ i ∈ range (d + 1),
              (if i ≤ r then ((r + 1 - i : ℕ) : ℝ) else ((i - r : ℕ) : ℝ)) := by
          have hj_mem : j ∈ range (d + 1) := mem_range.mpr (Nat.lt_succ_of_le hj)
          rw [← mul_prod_erase (range (d + 1)) _ hj_mem]
          have hge1 : (1 : ℝ) ≤ if j ≤ r then ((r + 1 - j : ℕ) : ℝ) else ((j - r : ℕ) : ℝ) := by
            split_ifs with h <;> exact_mod_cast (by omega : 1 ≤ _)
          have hnn : 0 ≤ ∏ i ∈ (range (d + 1)).erase j,
              (if i ≤ r then ((r + 1 - i : ℕ) : ℝ) else ((i - r : ℕ) : ℝ)) :=
            prod_nonneg fun i _ => by split_ifs <;> positivity
          nlinarith
    have hsplit : (∏ i ∈ range (d + 1),
        if i ≤ r then ((r + 1 - i : ℕ) : ℝ) else ((i - r : ℕ) : ℝ)) =
        ((r + 1).factorial * (d - r).factorial : ℕ) := by
      have hcast : ∀ i : ℕ,
          (if i ≤ r then ((r + 1 - i : ℕ) : ℝ) else ((i - r : ℕ) : ℝ)) =
          ((if i ≤ r then r + 1 - i else i - r : ℕ) : ℝ) := fun i => by split_ifs <;> rfl
      simp_rw [hcast, ← Nat.cast_prod]
      congr 1
      have hunion : range (d + 1) = range (r + 1) ∪ Ico (r + 1) (d + 1) := by
        ext i; simp only [mem_range, mem_union, mem_Ico]; omega
      have hdisj : Disjoint (range (r + 1)) (Ico (r + 1) (d + 1)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        rw [mem_range] at hi1; rw [mem_Ico] at hi2; omega
      rw [hunion, Finset.prod_union hdisj]
      congr 1
      · have h1 : ∏ i ∈ range (r + 1), (if i ≤ r then r + 1 - i else i - r) =
            ∏ i ∈ range (r + 1), (r + 1 - i) :=
          prod_congr rfl fun i hi => by
            have hle : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
            simp only [hle, ↓reduceIte]
        rw [h1]
        have hbij : ∏ i ∈ range (r + 1), (r + 1 - i) = ∏ k ∈ range (r + 1), (k + 1) :=
          Finset.prod_bij (fun i _ => r - i)
            (fun i hi => by rw [mem_range] at hi ⊢; omega)
            (fun i₁ hi₁ i₂ hi₂ h => by rw [mem_range] at hi₁ hi₂; omega)
            (fun k hk => ⟨r - k, by rw [mem_range] at hk ⊢; omega, by
              rw [mem_range] at hk; omega⟩)
            (fun i hi => by rw [mem_range] at hi; omega)
        rw [hbij, Finset.prod_range_add_one_eq_factorial]
      · have h2 : ∏ i ∈ Ico (r + 1) (d + 1), (if i ≤ r then r + 1 - i else i - r) =
            ∏ i ∈ Ico (r + 1) (d + 1), (i - r) :=
          prod_congr rfl fun i hi => by
            have hgt : ¬ i ≤ r := by rw [mem_Ico] at hi; omega
            simp only [hgt, ↓reduceIte]
        rw [h2]
        have hbij : ∏ i ∈ Ico (r + 1) (d + 1), (i - r) = ∏ k ∈ range (d - r), (k + 1) :=
          Finset.prod_bij (fun i _ => i - r - 1)
            (fun i hi => by rw [mem_Ico] at hi; rw [mem_range]; omega)
            (fun i₁ hi₁ i₂ hi₂ h => by rw [mem_Ico] at hi₁ hi₂; omega)
            (fun k hk => ⟨k + r + 1, by rw [mem_range] at hk; rw [mem_Ico]; omega, by omega⟩)
            (fun i hi => by rw [mem_Ico] at hi; omega)
        rw [hbij, Finset.prod_range_add_one_eq_factorial]
    refine hle_full.trans ?_
    rw [hsplit]
    exact_mod_cast (by
      have hfac := factorial_succ_mul_factorial_succ_le r (d - r - 1)
      rwa [show d - r - 1 + 1 = d - r by omega, show r + (d - r - 1) + 1 = d by omega] at hfac)

/-- The denominator `|∏_{i ∈ range (d + 1) \ {j}} (j - i)|` equals `j! * (d - j)!`. -/
private theorem abs_prod_sub_eq_factorial_mul {d j : ℕ} (hj : j ≤ d) :
    |∏ i ∈ (range (d + 1)).erase j, ((j : ℝ) - (i : ℝ))| =
      (j.factorial * (d - j).factorial : ℕ) := by
  rw [Finset.abs_prod]
  have hcast : ∀ i : ℕ, |(j : ℝ) - (i : ℝ)| = ((if i < j then j - i else i - j : ℕ) : ℝ) := by
    intro i
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.le)), Nat.cast_sub h.le]
    · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (not_lt.mp h))), neg_sub,
        Nat.cast_sub (not_lt.mp h)]
  simp_rw [hcast, ← Nat.cast_prod]
  congr 1
  have hunion : (range (d + 1)).erase j = range j ∪ Ico (j + 1) (d + 1) := by
    ext i; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range j) (Ico (j + 1) (d + 1)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2; rw [mem_range] at hi1; rw [mem_Ico] at hi2; omega
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  · have h1 : ∏ i ∈ range j, (if i < j then j - i else i - j) = ∏ i ∈ range j, (j - i) :=
      prod_congr rfl fun i hi => by
        have hlt : i < j := mem_range.mp hi
        simp only [hlt, ↓reduceIte]
    rw [h1]
    have hbij : ∏ i ∈ range j, (j - i) = ∏ k ∈ range j, (k + 1) :=
      Finset.prod_bij (fun i _ => j - 1 - i)
        (fun i hi => by rw [mem_range] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h => by rw [mem_range] at hi₁ hi₂; omega)
        (fun k hk => ⟨j - 1 - k, by rw [mem_range] at hk ⊢; omega, by rw [mem_range] at hk; omega⟩)
        (fun i hi => by rw [mem_range] at hi; omega)
    rw [hbij, Finset.prod_range_add_one_eq_factorial]
  · have h2 : ∏ i ∈ Ico (j + 1) (d + 1), (if i < j then j - i else i - j) =
        ∏ i ∈ Ico (j + 1) (d + 1), (i - j) :=
      prod_congr rfl fun i hi => by
        have hnot : ¬ i < j := by rw [mem_Ico] at hi; omega
        simp only [hnot, ↓reduceIte]
    rw [h2]
    have hbij : ∏ i ∈ Ico (j + 1) (d + 1), (i - j) = ∏ k ∈ range (d - j), (k + 1) :=
      Finset.prod_bij (fun i _ => i - j - 1)
        (fun i hi => by rw [mem_Ico] at hi; rw [mem_range]; omega)
        (fun i₁ hi₁ i₂ hi₂ h => by rw [mem_Ico] at hi₁ hi₂; omega)
        (fun k hk => ⟨k + j + 1, by rw [mem_range] at hk; rw [mem_Ico]; omega, by omega⟩)
        (fun i hi => by rw [mem_Ico] at hi; omega)
    rw [hbij, Finset.prod_range_add_one_eq_factorial]

/-- **Lagrange bound on `[0, d]`**: a real polynomial `q` of degree at most `d` with `|q(j)| ≤ B`
at `j = 0, …, d` satisfies `|q(y)| ≤ 2^d B` on `[0, d]`. -/
private theorem abs_eval_le_two_pow_mul_of_range {d : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ d)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ j : ℕ, j ≤ d → |q.eval (j : ℝ)| ≤ B) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) d) :
    |q.eval y| ≤ 2 ^ d * B := by
  classical
  set s := range (d + 1)
  have hinj : Set.InjOn (Nat.cast : ℕ → ℝ) s := fun _ _ _ _ h => Nat.cast_injective h
  have hdeg : q.degree < #s := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hq)
  have heval : q.eval y = ∑ j ∈ s, q.eval (j : ℝ) *
      ((∏ i ∈ s.erase j, (y - (i : ℝ))) / ∏ i ∈ s.erase j, ((j : ℝ) - (i : ℝ))) := by
    rw [Lagrange.eval_eq_sum_eval_basis_mul_eval hinj hdeg y]
    exact sum_congr rfl fun j _ => by rw [Lagrange.eval_basis, prod_div_distrib, mul_comm]
  calc
    |q.eval y| ≤ ∑ j ∈ s, |q.eval (j : ℝ) *
        ((∏ i ∈ s.erase j, (y - (i : ℝ))) / ∏ i ∈ s.erase j, ((j : ℝ) - (i : ℝ)))| := by
      rw [heval]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, B * (d.choose j : ℝ) := by
      refine sum_le_sum fun j hj => ?_
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [abs_mul, abs_div, Finset.abs_prod, abs_prod_sub_eq_factorial_mul hjd]
      have hnum := prod_abs_sub_le_factorial hjd hy
      have hden_pos : (0 : ℝ) < (j.factorial * (d - j).factorial : ℕ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (d - j)))
      have hchoose : (d.factorial : ℝ) / (j.factorial * (d - j).factorial : ℕ) =
          (d.choose j : ℝ) := by
        rw [div_eq_iff hden_pos.ne']
        exact_mod_cast (by
          rw [← mul_assoc]
          exact (Nat.choose_mul_factorial_mul_factorial hjd).symm)
      have hfrac : (∏ i ∈ s.erase j, |y - (i : ℝ)|) /
          (j.factorial * (d - j).factorial : ℕ) ≤ (d.choose j : ℝ) := by
        rw [← hchoose]
        exact div_le_div_of_nonneg_right hnum hden_pos.le
      exact mul_le_mul (hb j hjd) hfrac (by positivity) hB
    _ = 2 ^ d * B := by
      rw [← mul_sum, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

/-- **Global discrete-to-continuous bound**: a real polynomial `p` of degree at most `d` bounded by
`B` at the integers `0, …, L` (`d ≤ L`) satisfies `|p(x)| ≤ 2^d B` for all `x ∈ [0, L]`. -/
theorem abs_eval_le_two_pow_mul_of_forall_nat {d L : ℕ} (hdL : d ≤ L) {p : ℝ[X]}
    (hp : p.natDegree ≤ d) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ k : ℕ, k ≤ L → |p.eval (k : ℝ)| ≤ B) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) L) :
    |p.eval x| ≤ 2 ^ d * B := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hp0 : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)
    have h0 := hb 0 (Nat.zero_le L)
    rw [hp0, eval_C] at h0 ⊢
    simpa only [pow_zero, one_mul] using h0
  let a : ℕ := min ⌊x⌋₊ (L - d)
  have haL : a + d ≤ L := by omega
  have hax_lo : (a : ℝ) ≤ x :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hx.1)
  have hax_hi : x ≤ (a : ℝ) + d := by
    by_cases hmin : ⌊x⌋₊ ≤ L - d
    · have ha : a = ⌊x⌋₊ := min_eq_left hmin
      rw [ha]
      have h1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
      linarith [Nat.lt_floor_add_one x]
    · have ha : a = L - d := min_eq_right (by omega)
      rw [ha, Nat.cast_sub hdL]
      linarith [hx.2]
  set q : ℝ[X] := p.comp (X + C (a : ℝ))
  have hq_deg : q.natDegree ≤ d := by
    refine (natDegree_comp_le.trans ?_).trans (by omega : p.natDegree * 1 ≤ d)
    exact Nat.mul_le_mul_left _ (natDegree_add_le_of_degree_le natDegree_X_le
      ((natDegree_C _).le.trans zero_le_one))
  have hq_bound : ∀ j : ℕ, j ≤ d → |q.eval (j : ℝ)| ≤ B := fun j hj => by
    have hev : q.eval (j : ℝ) = p.eval ((j + a : ℕ) : ℝ) := by
      simp only [q, eval_comp, eval_add, eval_X, eval_C, Nat.cast_add]
    rw [hev]
    exact hb (j + a) (by omega)
  have hy_mem : x - (a : ℝ) ∈ Icc (0 : ℝ) d := ⟨by linarith, by linarith⟩
  have hres := abs_eval_le_two_pow_mul_of_range hq_deg hB hq_bound hy_mem
  have hqx : q.eval (x - (a : ℝ)) = p.eval x := by
    simp only [q, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]
  rwa [hqx] at hres

end GlobalDiscreteBound

/-! ### Interior discrete-to-continuous and step bounds -/

section InteriorDiscreteBound

/-- **Localized Bernstein bell polynomial**: `(1 - ((X - t) / W)²)^m`, which evaluates to `1` at
`x = t`, stays in `[0, 1]` on `[t - W, t + W]`, and exponentially damps values on the outer half
`|x - t| ≥ W / 2`. -/
noncomputable def localizedBell (t W : ℝ) (m : ℕ) : ℝ[X] :=
  (1 - (C (1 / W) * (X - C t)) ^ 2) ^ m

/-- Pointwise evaluation of `localizedBell`. -/
@[simp] theorem eval_localizedBell (t W : ℝ) (m : ℕ) (x : ℝ) :
    (localizedBell t W m).eval x = (1 - ((x - t) / W) ^ 2) ^ m := by
  simp only [localizedBell, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X, one_div,
    inv_mul_eq_div]

/-- `localizedBell t W m` evaluates to `1` at its center `t`. -/
@[simp] theorem eval_localizedBell_self (t W : ℝ) (m : ℕ) :
    (localizedBell t W m).eval t = 1 := by
  simp only [eval_localizedBell, sub_self, zero_div, zero_pow (by norm_num : 2 ≠ 0), sub_zero,
    one_pow]

/-- Degree bound for `localizedBell`: `natDegree (localizedBell t W m) ≤ 2 * m`. -/
theorem natDegree_localizedBell_le (t W : ℝ) (m : ℕ) :
    (localizedBell t W m).natDegree ≤ 2 * m := by
  have hlin : (C (1 / W) * (X - C t)).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_sub_le_of_le natDegree_X_le
      ((natDegree_C _).le.trans zero_le_one))
  have hsq : ((C (1 / W) * (X - C t)) ^ 2).natDegree ≤ 2 :=
    natDegree_pow_le.trans (by omega)
  have hbase : (1 - (C (1 / W) * (X - C t)) ^ 2).natDegree ≤ 2 :=
    natDegree_sub_le_of_le (natDegree_one.le.trans (Nat.zero_le 2)) hsq
  exact natDegree_pow_le.trans (by nlinarith)

/-- On `[t - W, t + W]` (`0 < W`), `localizedBell t W m` takes values in `[0, 1]`. -/
theorem eval_localizedBell_mem_Icc {t W : ℝ} (hW : 0 < W) (m : ℕ) {x : ℝ}
    (hx : x ∈ Icc (t - W) (t + W)) :
    (localizedBell t W m).eval x ∈ Icc (0 : ℝ) 1 := by
  rw [eval_localizedBell]
  have habs : |(x - t) / W| ≤ 1 := by
    rw [abs_div, abs_of_pos hW, div_le_one hW, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsq : ((x - t) / W) ^ 2 ≤ 1 := by nlinarith [abs_le.mp habs]
  have hnn : 0 ≤ 1 - ((x - t) / W) ^ 2 := by linarith
  exact ⟨pow_nonneg hnn m, pow_le_one₀ hnn (by nlinarith [sq_nonneg ((x - t) / W)])⟩

/-- Localized bump polynomial `p * localizedBell t W (3 * d)` stays bounded by `2 B` on
`[t - W, t + W]` when `1 ≤ d`, `14 d ≤ W`, and `|p| ≤ B` at the integers `0, …, L`. -/
private theorem bump_abs_le_two_mul {d L : ℕ} (hd : 1 ≤ d) {p : ℝ[X]} (hp : p.natDegree ≤ d)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ k : ℕ, k ≤ L → |p.eval (k : ℝ)| ≤ B)
    {t W : ℝ} (hW_pos : 0 < W) (hlo : 0 ≤ t - W) (hhi : t + W ≤ L) (hdW : 14 * (d : ℝ) ≤ W) :
    let h : ℝ[X] := p * localizedBell t W (3 * d)
    h.natDegree ≤ 7 * d ∧ ∀ x ∈ Icc (t - W) (t + W), |h.eval x| ≤ 2 * B := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hW14 : (14 : ℝ) ≤ W := by linarith
  have hdL : d ≤ L := by
    have hL : (d : ℝ) ≤ L := by linarith
    exact_mod_cast hL
  set m : ℕ := 3 * d
  set bump : ℝ[X] := localizedBell t W m
  set h : ℝ[X] := p * bump
  have hh_eval (x : ℝ) : h.eval x = p.eval x * (1 - ((x - t) / W) ^ 2) ^ m := by
    simp only [h, bump, eval_mul, eval_localizedBell]
  have hh_deg : h.natDegree ≤ 7 * d := by
    have hbump_deg : bump.natDegree ≤ 2 * m := natDegree_localizedBell_le t W m
    exact natDegree_mul_le.trans (by omega)
  refine ⟨hh_deg, ?_⟩
  have hbump_Icc {x : ℝ} (hx : x ∈ Icc (t - W) (t + W)) :
      0 ≤ (1 - ((x - t) / W) ^ 2) ^ m ∧ (1 - ((x - t) / W) ^ 2) ^ m ≤ 1 := by
    have hmem := eval_localizedBell_mem_Icc hW_pos m hx
    rw [eval_localizedBell] at hmem
    exact ⟨hmem.1, hmem.2⟩
  have hh_nat {k : ℕ} (hk : (k : ℝ) ∈ Icc (t - W) (t + W)) : |h.eval (k : ℝ)| ≤ B := by
    have hkL : k ≤ L := by exact_mod_cast (hk.2.trans hhi)
    rw [hh_eval, abs_mul, abs_of_nonneg (hbump_Icc hk).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hbump_Icc hk).2).trans (hb k hkL)
  have hh_edge {x : ℝ} (hx : x ∈ Icc (t - W) (t + W)) (hedge : W / 2 ≤ |x - t|) :
      |h.eval x| ≤ B := by
    have hxL : x ∈ Icc (0 : ℝ) L := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hp_glob : |p.eval x| ≤ 2 ^ d * B := abs_eval_le_two_pow_mul_of_forall_nat hdL hp hB hb hxL
    have hfrac : (1 / 2 : ℝ) ≤ |(x - t) / W| := by
      rw [abs_div, abs_of_pos hW_pos, le_div_iff₀ hW_pos]
      linarith
    have hsq_ge : (1 / 4 : ℝ) ≤ ((x - t) / W) ^ 2 := by
      have : ((x - t) / W) ^ 2 = |(x - t) / W| ^ 2 := (sq_abs _).symm
      nlinarith [abs_nonneg ((x - t) / W)]
    have habs : |(x - t) / W| ≤ 1 := by
      rw [abs_div, abs_of_pos hW_pos, div_le_one hW_pos, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hbase_nn : 0 ≤ 1 - ((x - t) / W) ^ 2 := by nlinarith [abs_le.mp habs]
    have hpow_le : (1 - ((x - t) / W) ^ 2) ^ m ≤ (27 / 64 : ℝ) ^ d := by
      calc
        (1 - ((x - t) / W) ^ 2) ^ m ≤ (3 / 4 : ℝ) ^ (3 * d) :=
          pow_le_pow_left₀ hbase_nn (by linarith) (3 * d)
        _ = ((3 / 4 : ℝ) ^ 3) ^ d := by rw [pow_mul]
        _ = (27 / 64 : ℝ) ^ d := by norm_num
    rw [hh_eval, abs_mul, abs_of_nonneg (hbump_Icc hx).1]
    calc
      |p.eval x| * (1 - ((x - t) / W) ^ 2) ^ m ≤ (2 ^ d * B) * (27 / 64 : ℝ) ^ d :=
        mul_le_mul hp_glob hpow_le (pow_nonneg hbase_nn m) (by positivity)
      _ = (27 / 32 : ℝ) ^ d * B := by
        rw [show (27 / 32 : ℝ) = 2 * (27 / 64) by norm_num, mul_pow]; ring
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by norm_num) (by norm_num)) hB
      _ = B := one_mul B
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : t - W ≤ t + W))
    (continuous_abs.comp h.continuous).continuousOn
  set M : ℝ := |h.eval x₀|
  have hM_le : M ≤ 2 * B := by
    by_cases hMB : M ≤ B
    · linarith
    push Not at hMB
    have hx₀_mid : |x₀ - t| < W / 2 := by
      by_contra hge
      push Not at hge
      exact hMB.not_ge (hh_edge hx₀ hge)
    set k₀ : ℕ := ⌊x₀ + 1 / 2⌋₊
    have hx₀_pos : 0 ≤ x₀ + 1 / 2 := by linarith [(abs_lt.mp hx₀_mid).1]
    have hk₀_le : (k₀ : ℝ) ≤ x₀ + 1 / 2 := Nat.floor_le hx₀_pos
    have hk₀_gt : x₀ + 1 / 2 < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one (x₀ + 1 / 2)
    have hx₀_k₀ : |x₀ - (k₀ : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hk₀_mem : (k₀ : ℝ) ∈ Icc (t - W) (t + W) := by
      have := abs_lt.mp hx₀_mid
      exact ⟨by linarith, by linarith⟩
    set Laff : ℝ[X] := C W * X + C t
    set q : ℝ[X] := h.comp Laff
    have hq_deg : q.natDegree ≤ 7 * d :=
      (natDegree_comp_le.trans (Nat.mul_le_mul_left _ natDegree_linear_le)).trans (by omega)
    have hq_bound : ∀ u ∈ Icc (-1 : ℝ) 1, |q.eval u| ≤ M := fun u hu => by
      have hev : q.eval u = h.eval (t + W * u) := by
        simp only [q, Laff, eval_comp, eval_add, eval_mul, eval_C, eval_X]; ring_nf
      rw [hev]
      exact hmax ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    have hderiv_bound : ∀ z ∈ Icc (t - 3 / 4 * W) (t + 3 / 4 * W),
        |(derivative h).eval z| ≤ 14 * (d : ℝ) / W * M := fun z hz => by
      set u : ℝ := (z - t) / W
      have hu_abs : |u| ≤ 3 / 4 := by
        rw [abs_div, abs_of_pos hW_pos, div_le_iff₀ hW_pos, abs_le]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hbern := Polynomial.sqrt_mul_abs_eval_derivative_le hq_deg hq_bound
        (abs_le.mp (hu_abs.trans (by norm_num)))
      have hLaff_u : Laff.eval u = z := by
        simp only [Laff, u, eval_add, eval_mul, eval_C, eval_X]
        field_simp [hW_pos.ne']
        ring
      have hq'_u : (derivative q).eval u = (derivative h).eval z * W := by
        simp only [q, derivative_comp, eval_mul, eval_comp, hLaff_u, Laff, derivative_add,
          derivative_C_mul, derivative_X, derivative_C, mul_one, add_zero, eval_C]
        ring
      rw [hq'_u, abs_mul, abs_of_pos hW_pos] at hbern
      have hsq_u : u ^ 2 ≤ 9 / 16 := by
        have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
        nlinarith [abs_nonneg u]
      have hsqrt_ge : (1 / 2 : ℝ) ≤ √(1 - u ^ 2) := by
        rw [show (1 / 2 : ℝ) = √(1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]]
        exact sqrt_le_sqrt (by linarith)
      have hmul : (1 / 2 : ℝ) * (|(derivative h).eval z| * W) ≤ (7 * d : ℕ) * M :=
        (mul_le_mul_of_nonneg_right hsqrt_ge (by positivity)).trans hbern
      rw [Nat.cast_mul, Nat.cast_ofNat] at hmul
      rw [div_mul_eq_mul_div, le_div_iff₀ hW_pos]
      linarith
    have hx₀_sub : x₀ ∈ Icc (t - 3 / 4 * W) (t + 3 / 4 * W) := by
      have := abs_lt.mp hx₀_mid; exact ⟨by linarith, by linarith⟩
    have hk₀_sub : (k₀ : ℝ) ∈ Icc (t - 3 / 4 * W) (t + 3 / 4 * W) := by
      have := abs_lt.mp hx₀_mid; exact ⟨by linarith, by linarith⟩
    have hmvt :=
      (convex_Icc (t - 3 / 4 * W) (t + 3 / 4 * W)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z => h.eval z) (fun z _ => (h.hasDerivAt z).hasDerivWithinAt)
        (fun z hz => by simpa only [Real.norm_eq_abs] using hderiv_bound z hz) hk₀_sub hx₀_sub
    simp only [Real.norm_eq_abs] at hmvt
    have hdiff : M - B ≤ |h.eval x₀ - h.eval (k₀ : ℝ)| := by
      linarith [abs_sub_abs_le_abs_sub (h.eval x₀) (h.eval (k₀ : ℝ)), hh_nat hk₀_mem]
    have hfrac : 14 * (d : ℝ) / W ≤ 1 := (div_le_one hW_pos).mpr hdW
    have hM_nn : 0 ≤ M := abs_nonneg _
    have hfac_nn : 0 ≤ 14 * (d : ℝ) / W * M := by positivity
    have h1 : 14 * (d : ℝ) / W * M ≤ M := by nlinarith
    have hslope : 14 * (d : ℝ) / W * M * |x₀ - (k₀ : ℝ)| ≤ 1 / 2 * M := by nlinarith [hx₀_k₀]
    linarith
  exact fun x hx => (hmax hx).trans hM_le

/-- **Localized Bernstein interior bound**: a real polynomial `p` of degree at most `d` bounded by
`B` at the integers `0, …, L` satisfies `|p(t)| ≤ 2 B` at every point `t` whose centered window
`[t - W, t + W]` lies inside `[0, L]` with `14 d ≤ W`. -/
theorem abs_eval_le_two_mul_of_forall_nat {d L : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ k : ℕ, k ≤ L → |p.eval (k : ℝ)| ≤ B)
    {t W : ℝ} (hW_pos : 0 < W) (hlo : 0 ≤ t - W) (hhi : t + W ≤ L) (hdW : 14 * (d : ℝ) ≤ W) :
    |p.eval t| ≤ 2 * B := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hp0 : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)
    have h0 := hb 0 (Nat.zero_le L)
    rw [hp0, eval_C] at h0 ⊢
    linarith
  have hbump := (bump_abs_le_two_mul hd hp hB hb hW_pos hlo hhi hdW).2 t
    ⟨by linarith, by linarith⟩
  simpa only [eval_mul, eval_localizedBell_self, mul_one] using hbump

/-- **Interior discrete derivative (step) bound**: a real polynomial `p` of degree at most `d`
bounded by `B` at the integers `0, …, L` satisfies `W |p(k₀ + 1) - p(k₀)| ≤ 56 B d` for any step
`[k₀, k₀ + 1]` whose midpoint `k₀ + 1/2` lies at distance `W ≥ 14 d` from the endpoints of
`[0, L]`. -/
theorem interior_step_bound_of_forall_nat {d L k₀ : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ k : ℕ, k ≤ L → |p.eval (k : ℝ)| ≤ B)
    {W : ℝ} (hW_pos : 0 < W) (hlo : 0 ≤ ((k₀ : ℝ) + 1 / 2) - W)
    (hhi : ((k₀ : ℝ) + 1 / 2) + W ≤ L) (hdW : 14 * (d : ℝ) ≤ W) :
    W * |p.eval ((k₀ + 1 : ℕ) : ℝ) - p.eval (k₀ : ℝ)| ≤ 56 * B * d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hp0 : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)
    rw [hp0, eval_C, eval_C, sub_self, abs_zero, mul_zero, Nat.cast_zero, mul_zero]
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hW14 : (14 : ℝ) ≤ W := by linarith
  set t : ℝ := (k₀ : ℝ) + 1 / 2
  set m : ℕ := 3 * d
  set h : ℝ[X] := p * localizedBell t W m
  have hh_eval (x : ℝ) : h.eval x = p.eval x * (1 - ((x - t) / W) ^ 2) ^ m := by
    simp only [h, eval_mul, eval_localizedBell]
  obtain ⟨hh_deg, hh_le_2B⟩ := bump_abs_le_two_mul hd hp hB hb hW_pos hlo hhi hdW
  have hh_deg' : h.natDegree ≤ 7 * d := hh_deg
  set Laff : ℝ[X] := C W * X + C t
  set q : ℝ[X] := h.comp Laff
  have hq_deg : q.natDegree ≤ 7 * d :=
    (natDegree_comp_le.trans (Nat.mul_le_mul_left _ natDegree_linear_le)).trans (by omega)
  have hq_bound : ∀ u ∈ Icc (-1 : ℝ) 1, |q.eval u| ≤ 2 * B := fun u hu => by
    have hev : q.eval u = h.eval (t + W * u) := by
      simp only [q, Laff, eval_comp, eval_add, eval_mul, eval_C, eval_X]; ring_nf
    rw [hev]
    exact hh_le_2B (t + W * u) ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hderiv : ∀ z ∈ Icc (k₀ : ℝ) ((k₀ + 1 : ℕ) : ℝ),
      |(derivative h).eval z| ≤ 28 * B * d / W := fun z hz => by
    set u : ℝ := (z - t) / W
    have hz_dist : |z - t| ≤ 1 / 2 := by
      rw [Nat.cast_add, Nat.cast_one] at hz
      dsimp only [t]
      exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hu_abs : |u| ≤ 3 / 4 := by
      rw [abs_div, abs_of_pos hW_pos, div_le_iff₀ hW_pos]
      linarith
    have hbern := Polynomial.sqrt_mul_abs_eval_derivative_le hq_deg hq_bound
      (abs_le.mp (hu_abs.trans (by norm_num)))
    have hLaff_u : Laff.eval u = z := by
      simp only [Laff, u, eval_add, eval_mul, eval_C, eval_X]; field_simp [hW_pos.ne']; ring
    have hq'_u : (derivative q).eval u = (derivative h).eval z * W := by
      simp only [q, derivative_comp, eval_mul, eval_comp, hLaff_u, Laff, derivative_add,
        derivative_C_mul, derivative_X, derivative_C, mul_one, add_zero, eval_C]
      ring
    rw [hq'_u, abs_mul, abs_of_pos hW_pos] at hbern
    have hsq_u : u ^ 2 ≤ 9 / 16 := by
      have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm; nlinarith [abs_nonneg u]
    have hsqrt_ge : (1 / 2 : ℝ) ≤ √(1 - u ^ 2) := by
      rw [show (1 / 2 : ℝ) = √(1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by linarith)
    have hmul : (1 / 2 : ℝ) * (|(derivative h).eval z| * W) ≤ (7 * d : ℕ) * (2 * B) :=
      (mul_le_mul_of_nonneg_right hsqrt_ge (by positivity)).trans hbern
    rw [Nat.cast_mul, Nat.cast_ofNat] at hmul
    rw [le_div_iff₀ hW_pos]
    linarith
  have hmvt :=
    (convex_Icc (k₀ : ℝ) ((k₀ + 1 : ℕ) : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => h.eval z) (fun z _ => (h.hasDerivAt z).hasDerivWithinAt)
      (fun z hz => by simpa only [Real.norm_eq_abs] using hderiv z hz)
      ⟨le_rfl, by push_cast; linarith⟩ ⟨by push_cast; linarith, le_rfl⟩
  simp only [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_one,
    mul_one] at hmvt
  have hfac_eq : h.eval ((k₀ + 1 : ℕ) : ℝ) - h.eval (k₀ : ℝ) =
      (1 - (1 / (2 * W)) ^ 2) ^ m * (p.eval ((k₀ + 1 : ℕ) : ℝ) - p.eval (k₀ : ℝ)) := by
    rw [hh_eval, hh_eval]
    have h1 : (((k₀ + 1 : ℕ) : ℝ) - t) / W = 1 / (2 * W) := by
      dsimp only [t]; push_cast; field_simp [hW_pos.ne']; ring
    have h2 : ((k₀ : ℝ) - t) / W = -(1 / (2 * W)) := by
      dsimp only [t]; field_simp [hW_pos.ne']; ring
    rw [h1, h2, neg_sq]
    ring
  have hfac_ge : (1 / 2 : ℝ) ≤ (1 - (1 / (2 * W)) ^ 2) ^ m := by
    have hbase : -2 ≤ -((1 / (2 * W)) ^ 2) := by
      have : (1 / (2 * W)) ^ 2 ≤ 1 := by
        rw [div_pow, one_pow, div_le_one (by positivity)]
        nlinarith
      linarith
    have hbern := one_add_mul_le_pow hbase m
    rw [← sub_eq_add_neg] at hbern
    have hsm : (m : ℝ) * (1 / (2 * W)) ^ 2 ≤ 1 / 2 := by
      rw [show (m : ℝ) = 3 * d from by simp [m], div_pow, one_pow, mul_one_div,
        div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [show ((k₀ : ℝ) + 1) = ((k₀ + 1 : ℕ) : ℝ) by push_cast; rfl, hfac_eq, abs_mul,
    abs_of_nonneg (by linarith)] at hmvt
  have hstep : (1 / 2 : ℝ) * |p.eval ((k₀ + 1 : ℕ) : ℝ) - p.eval (k₀ : ℝ)| ≤ 28 * B * d / W :=
    (mul_le_mul_of_nonneg_right hfac_ge (abs_nonneg _)).trans hmvt
  rw [le_div_iff₀ hW_pos] at hstep
  linarith

end InteriorDiscreteBound

/-! ### Trivariate divisibility-grid degree lower bound -/

section TrivariateGridBound

/-- Specialize a trivariate polynomial `Q` along three univariate polynomials `(L₀, L₁, L₂)`. -/
private noncomputable def evalLine3 (Q : MvPolynomial (Fin 3) ℝ) (L₀ L₁ L₂ : ℝ[X]) : ℝ[X] :=
  MvPolynomial.aeval ![L₀, L₁, L₂] Q

private theorem eval_evalLine3 (Q : MvPolynomial (Fin 3) ℝ) (L₀ L₁ L₂ : ℝ[X]) (t : ℝ) :
    (evalLine3 Q L₀ L₁ L₂).eval t = MvPolynomial.eval ![L₀.eval t, L₁.eval t, L₂.eval t] Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [evalLine3]
  | add p q ihp ihq =>
    rw [evalLine3, map_add, eval_add, ← evalLine3, ← evalLine3, ihp, ihq, map_add]
  | mul_X p i ih =>
    simp only [evalLine3, map_mul, MvPolynomial.aeval_X, eval_mul, MvPolynomial.eval_X]
    rw [← evalLine3, ih]
    fin_cases i <;> rfl

private theorem natDegree_finset_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, (f i).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact natDegree_mul_le.trans (Nat.add_le_add_left ih _)

private theorem natDegree_evalLine3_le (Q : MvPolynomial (Fin 3) ℝ) {L₀ L₁ L₂ : ℝ[X]}
    (h₀ : L₀.natDegree ≤ 1) (h₁ : L₁.natDegree ≤ 1) (h₂ : L₂.natDegree ≤ 1) :
    (evalLine3 Q L₀ L₁ L₂).natDegree ≤ Q.totalDegree := by
  conv_lhs => rw [evalLine3, Q.as_sum, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [MvPolynomial.aeval_monomial]
  have hdeg_L : ∀ i : Fin 3, (![L₀, L₁, L₂] i).natDegree ≤ 1 := fun i => by
    fin_cases i <;> assumption
  have hprod : (d.prod fun i e => (![L₀, L₁, L₂] i) ^ e).natDegree ≤
      d.sum fun _ e => e := by
    rw [Finsupp.prod, Finsupp.sum]
    refine (natDegree_finset_prod_le _ _).trans ?_
    refine sum_le_sum fun i _ => ?_
    exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d i) (hdeg_L i))
  exact (natDegree_C_mul_le _ _).trans (hprod.trans (MvPolynomial.le_totalDegree hd))

private theorem natDegree_linear_C_sub_C_mul_X (a b : ℝ) : (C a - C b * X).natDegree ≤ 1 :=
  natDegree_sub_le_of_le ((natDegree_C a).le.trans zero_le_one)
    ((natDegree_C_mul_le b X).trans natDegree_X_le)

/-- Case 1 of the trivariate grid bound: `|Q(m₀, 1, r₀) - Q(m₀, 1, 1)| ≥ δ / 2`. -/
private theorem trivariate_grid_case1 {N r₀ m₀ D : ℕ} (hr₀ : 2 ≤ r₀) (hm₀_le : m₀ ≤ N)
    (hD_pos : 1 ≤ D) (hm₀_lo : (N : ℝ) / 3 ≤ m₀) (hm₀_hi : (m₀ : ℝ) ≤ 2 * N / 3)
    {Q : MvPolynomial (Fin 3) ℝ} (hQ_deg : Q.totalDegree ≤ D)
    (hgrid : ∀ m a b : ℕ, m ≤ N → 0 < a → 0 < b → a ∣ m → b ∣ (N - m) →
      MvPolynomial.eval ![(m : ℝ), (a : ℝ), (b : ℝ)] Q ∈ Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hcase1 : δ / 2 ≤ |MvPolynomial.eval ![(m₀ : ℝ), 1, (r₀ : ℝ)] Q -
      MvPolynomial.eval ![(m₀ : ℝ), 1, 1] Q|) :
    δ * (N : ℝ) ≤ 1440 * (r₀ : ℝ) * (D : ℝ) ^ 3 := by
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD_pos
  have hr₀R : (2 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  set g : ℝ[X] := evalLine3 Q (C (m₀ : ℝ)) 1 X
  have hg_deg : g.natDegree ≤ D :=
    (natDegree_evalLine3_le Q ((natDegree_C _).le.trans zero_le_one)
      (natDegree_one.le.trans zero_le_one) natDegree_X_le).trans hQ_deg
  have hg_eval (x : ℝ) : g.eval x = MvPolynomial.eval ![(m₀ : ℝ), 1, x] Q := by
    simp only [g, eval_evalLine3, eval_C, eval_one, eval_X]
  set R : ℕ := N / (45 * D)
  have hg_bound : ∀ b : ℕ, 1 ≤ b → b ≤ R → g.eval (b : ℝ) ∈ Icc (-1 / 2 : ℝ) (3 / 2) := by
    intro b hb1 hbR
    have hb_pos : 0 < b := by omega
    have hbR_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
    have h45 : 45 * D * b ≤ N :=
      (Nat.mul_le_mul_left (45 * D) hbR).trans (Nat.mul_div_le N (45 * D))
    set L_b : ℕ := N / b
    have hLb_mul : b * L_b ≤ N := Nat.mul_div_le N b
    have hLb_gt : (N : ℝ) / b - 1 < L_b := by
      have hlt : N < b * (L_b + 1) := by
        have h := Nat.lt_div_mul_add hb_pos (a := N)
        dsimp only [L_b]; nlinarith
      have hltR : (N : ℝ) < b * (L_b + 1) := by exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hbR_pos]
      linarith
    set f_b : ℝ[X] := evalLine3 Q (C (N : ℝ) - C (b : ℝ) * X) 1 (C (b : ℝ)) - C (1 / 2 : ℝ)
    have hfb_deg : f_b.natDegree ≤ D :=
      natDegree_sub_C.le.trans ((natDegree_evalLine3_le Q (natDegree_linear_C_sub_C_mul_X _ _)
        (natDegree_one.le.trans zero_le_one) ((natDegree_C _).le.trans zero_le_one)).trans hQ_deg)
    have hfb_eval (t : ℝ) :
        f_b.eval t = MvPolynomial.eval ![(N : ℝ) - (b : ℝ) * t, 1, (b : ℝ)] Q - 1 / 2 := by
      simp only [f_b, eval_sub, eval_evalLine3, eval_C, eval_mul, eval_X, eval_one]
    have hfb_nat : ∀ j : ℕ, j ≤ L_b → |f_b.eval (j : ℝ)| ≤ 1 / 2 := fun j hj => by
      have hbj : b * j ≤ N := (Nat.mul_le_mul_left b hj).trans hLb_mul
      have hmem := hgrid (N - b * j) 1 b (Nat.sub_le N _) Nat.one_pos hb_pos (one_dvd _)
        (by rw [Nat.sub_sub_self hbj]; exact dvd_mul_right b j)
      rw [Nat.cast_sub hbj, Nat.cast_mul, Nat.cast_one] at hmem
      rw [hfb_eval]
      exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    set t₀ : ℝ := ((N - m₀ : ℕ) : ℝ) / b
    have ht₀_val : (N : ℝ) - (b : ℝ) * t₀ = (m₀ : ℝ) := by
      dsimp only [t₀]
      rw [Nat.cast_sub hm₀_le, mul_div_cancel₀ _ hbR_pos.ne']
      ring
    have hsub_lo : (N : ℝ) / 3 ≤ ((N - m₀ : ℕ) : ℝ) := by rw [Nat.cast_sub hm₀_le]; linarith
    have hsub_hi : ((N - m₀ : ℕ) : ℝ) ≤ 2 * (N : ℝ) / 3 := by rw [Nat.cast_sub hm₀_le]; linarith
    have hNb_ge : (45 : ℝ) * D ≤ (N : ℝ) / b := by
      rw [le_div_iff₀ hbR_pos]; exact_mod_cast h45
    have ht₀_lo : 0 ≤ t₀ - 14 * (D : ℝ) := by
      have : (15 : ℝ) * D ≤ t₀ := by
        calc (15 : ℝ) * D = (45 * D) / 3 := by ring
          _ ≤ ((N : ℝ) / b) / 3 := by linarith
          _ = ((N : ℝ) / 3) / b := by ring
          _ ≤ ((N - m₀ : ℕ) : ℝ) / b := div_le_div_of_nonneg_right hsub_lo hbR_pos.le
      linarith
    have ht₀_hi : t₀ + 14 * (D : ℝ) ≤ (L_b : ℝ) := by
      have h1 : t₀ ≤ 2 / 3 * ((N : ℝ) / b) := by
        calc t₀ = ((N - m₀ : ℕ) : ℝ) / b := rfl
          _ ≤ (2 * (N : ℝ) / 3) / b := div_le_div_of_nonneg_right hsub_hi hbR_pos.le
          _ = 2 / 3 * ((N : ℝ) / b) := by ring
      linarith
    have hint := abs_eval_le_two_mul_of_forall_nat hfb_deg (by norm_num) hfb_nat
      (W := 14 * (D : ℝ)) (by positivity) ht₀_lo ht₀_hi le_rfl
    rw [hfb_eval, ht₀_val, ← hg_eval (b : ℝ)] at hint
    have := abs_le.mp hint
    exact ⟨by linarith, by linarith⟩
  by_cases hRr₀ : R < r₀
  · have hN_lt : N < 45 * D * r₀ := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 45 * D)).mp hRr₀
      nlinarith
    have hN_le : (N : ℝ) ≤ 45 * D * r₀ := by exact_mod_cast hN_lt.le
    have hD3 : (D : ℝ) ≤ (D : ℝ) ^ 3 := by nlinarith [sq_nonneg ((D : ℝ) - 1)]
    nlinarith
  · push Not at hRr₀
    set h : ℝ[X] := g.comp (X + 1)
    have hh_deg : h.natDegree ≤ D :=
      (natDegree_comp_le.trans (Nat.mul_le_mul_left _ (natDegree_add_le_of_degree_le
        natDegree_X_le (natDegree_one.le.trans zero_le_one)))).trans (by omega)
    have hh_eval (x : ℝ) : h.eval x = g.eval (x + 1) := by
      simp only [h, eval_comp, eval_add, eval_X, eval_one]
    have hh_nat : ∀ k : ℕ, k ≤ R - 1 → h.eval (k : ℝ) ∈ Icc (-1 / 2 : ℝ) (3 / 2) := fun k hk => by
      rw [hh_eval, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl]
      exact hg_bound (k + 1) (by omega) (by omega)
    have hr₀1_pos : (0 : ℝ) < (r₀ - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨ξ, hξ, hξ'⟩ := exists_hasDerivAt_eq_slope (fun t => h.eval t)
      (fun t => (derivative h).eval t) hr₀1_pos h.continuous.continuousOn fun t _ => h.hasDerivAt t
    rw [sub_zero] at hξ'
    have hh_diff : δ / 2 ≤ |h.eval ((r₀ - 1 : ℕ) : ℝ) - h.eval 0| := by
      rw [hh_eval, hh_eval, zero_add, Nat.cast_sub (by omega : 1 ≤ r₀), Nat.cast_one,
        sub_add_cancel, hg_eval, hg_eval]
      exact hcase1
    have hξ_mem : ξ ∈ Icc (0 : ℝ) (R - 1 : ℕ) :=
      ⟨hξ.1.le, hξ.2.le.trans (Nat.cast_le.mpr (by omega))⟩
    have hderiv_ge : δ / (2 * ((r₀ - 1 : ℕ) : ℝ)) ≤ |(derivative h).eval ξ| := by
      rw [hξ', abs_div, abs_of_pos hr₀1_pos, div_le_div_iff₀ (by positivity) hr₀1_pos]
      nlinarith
    have hmarkov := Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative hh_deg (by omega : 0 < R - 1)
      hh_nat hξ_mem (by positivity) hderiv_ge
    have hr₀_sub : ((r₀ - 1 : ℕ) : ℝ) = (r₀ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r₀), Nat.cast_one]
    have hR_sub : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
    have hclear : δ * ((R : ℝ) - 1) ≤ (D : ℝ) ^ 2 * (δ + 4 * ((r₀ : ℝ) - 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hmarkov (show (0 : ℝ) ≤ 2 * ((r₀ - 1 : ℕ) : ℝ) by
        positivity)
      have hsimp1 : 2 * ((r₀ - 1 : ℕ) : ℝ) * (δ / (2 * ((r₀ - 1 : ℕ) : ℝ)) * ((R - 1 : ℕ) : ℝ)) =
          δ * ((R : ℝ) - 1) := by
        rw [hR_sub]; field_simp [hr₀1_pos.ne']
      have hsimp2 : 2 * ((r₀ - 1 : ℕ) : ℝ) * ((D : ℝ) ^ 2 * (δ / (2 * ((r₀ - 1 : ℕ) : ℝ)) +
          (3 / 2 - -1 / 2))) = (D : ℝ) ^ 2 * (δ + 4 * ((r₀ : ℝ) - 1)) := by
        rw [hr₀_sub]; field_simp [show (r₀ : ℝ) - 1 ≠ 0 by linarith]; ring
      linarith
    have hN_lt_R : (N : ℝ) ≤ 45 * D * ((R : ℝ) + 1) := by
      have : N < 45 * D * (R + 1) := by
        have h := Nat.lt_div_mul_add (by omega : 0 < 45 * D) (a := N)
        dsimp only [R]; nlinarith
      exact_mod_cast this.le
    have hD2 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    have hR1 : δ * ((R : ℝ) + 1) ≤ 7 * (r₀ : ℝ) * (D : ℝ) ^ 2 := by nlinarith
    have hfinal : δ * (N : ℝ) ≤ 45 * (D : ℝ) * (δ * ((R : ℝ) + 1)) := by
      have := mul_le_mul_of_nonneg_left hN_lt_R hδ_pos.le
      linarith
    nlinarith

/-- Extrapolating a polynomial bounded by `1` on `{0, …, L}` (`16 D² ≤ L`) onto `[-1, L]` gives
`|q(u)| ≤ 4`. -/
private theorem abs_eval_le_four_on_neg_one_Icc {D L : ℕ} (hD_pos : 1 ≤ D) (hL_ge : 16 * D ^ 2 ≤ L)
    {q : ℝ[X]} (hq_deg : q.natDegree ≤ D) (hq_nat : ∀ j : ℕ, j ≤ L → |q.eval (j : ℝ)| ≤ 1)
    {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) (L : ℝ)) : |q.eval u| ≤ 4 := by
  have hL_pos : 0 < L := by nlinarith
  have hLR_ge : 16 * (D : ℝ) ^ 2 ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have hLR_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hq_Icc : ∀ x ∈ Icc (0 : ℝ) (L : ℝ), |q.eval x| ≤ 16 / 15 := fun x hx => by
    have hez := Polynomial.sub_mul_abs_eval_le_of_forall_nat hq_deg hL_pos hq_nat hx
    nlinarith [abs_nonneg (q.eval x)]
  by_cases hu0 : 0 ≤ u
  · exact (hq_Icc u ⟨hu0, hu.2⟩).trans (by norm_num)
  · push Not at hu0
    set Laff : ℝ[X] := C ((L : ℝ) / 2) - C ((L : ℝ) / 2) * X
    set r : ℝ[X] := q.comp Laff
    have hr_deg : r.natDegree ≤ D :=
      (natDegree_comp_le.trans (Nat.mul_le_mul_left _
        (natDegree_linear_C_sub_C_mul_X _ _))).trans (by omega)
    have hr_bound : ∀ s ∈ Icc (-1 : ℝ) 1, |r.eval s| ≤ 16 / 15 := fun s hs => by
      have hev : r.eval s = q.eval ((L : ℝ) / 2 * (1 - s)) := by
        simp only [r, Laff, eval_comp, eval_sub, eval_C, eval_mul, eval_X]; ring_nf
      rw [hev]
      exact hq_Icc _ ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
    set μ : ℝ := 2 * (-u) / (L : ℝ)
    have hμ_nn : 0 ≤ μ := div_nonneg (by linarith) hLR_pos.le
    have hμ_le : 8 * (D : ℝ) ^ 2 * μ ≤ 1 := by
      have h1 : μ ≤ 2 / (L : ℝ) := div_le_div_of_nonneg_right (by linarith [hu.1]) hLR_pos.le
      have h2 : 8 * (D : ℝ) ^ 2 * (2 / (L : ℝ)) ≤ 1 := by
        rw [mul_div_assoc', div_le_one hLR_pos]; linarith
      nlinarith
    have hcheb := abs_eval_le_mul_eval_T_of_one_le hr_deg hr_bound (x := 1 + μ) (by linarith)
    have hT3 := eval_T_one_add_le_three hD_pos hμ_nn hμ_le
    have hr_u : r.eval (1 + μ) = q.eval u := by
      have harg : Laff.eval (1 + μ) = u := by
        simp only [Laff, eval_sub, eval_C, eval_mul, eval_X, μ]
        field_simp [hLR_pos.ne']
        ring
      rw [show r.eval (1 + μ) = q.eval (Laff.eval (1 + μ)) by simp only [r, eval_comp], harg]
    rw [hr_u] at hcheb
    nlinarith

/-- Case 2 of the trivariate grid bound: `|Q(m₀, r₀, r₀) - Q(m₀, 1, r₀)| ≥ δ / 2`. -/
private theorem trivariate_grid_case2 {N r₀ m₀ D : ℕ} (hr₀ : 2 ≤ r₀) (hdvd : r₀ ∣ N)
    (hD_pos : 1 ≤ D) (hm₀_lo : (N : ℝ) / 3 ≤ m₀) (hm₀_hi : (m₀ : ℝ) ≤ 2 * N / 3)
    {Q : MvPolynomial (Fin 3) ℝ} (hQ_deg : Q.totalDegree ≤ D)
    (hgrid : ∀ m a b : ℕ, m ≤ N → 0 < a → 0 < b → a ∣ m → b ∣ (N - m) →
      MvPolynomial.eval ![(m : ℝ), (a : ℝ), (b : ℝ)] Q ∈ Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hcase2 : δ / 2 ≤ |MvPolynomial.eval ![(m₀ : ℝ), (r₀ : ℝ), (r₀ : ℝ)] Q -
      MvPolynomial.eval ![(m₀ : ℝ), 1, (r₀ : ℝ)] Q|) :
    δ * (N : ℝ) ≤ 1440 * (r₀ : ℝ) * (D : ℝ) ^ 3 := by
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD_pos
  have hr₀_pos : 0 < r₀ := by omega
  have hr₀R : (2 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  set p : ℝ[X] := evalLine3 Q (C (m₀ : ℝ)) (C (r₀ : ℝ) * X) (C (r₀ : ℝ))
  have hp_deg : p.natDegree ≤ D :=
    (natDegree_evalLine3_le Q ((natDegree_C _).le.trans zero_le_one)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      ((natDegree_C _).le.trans zero_le_one)).trans hQ_deg
  have hp_eval (t : ℝ) : p.eval t = MvPolynomial.eval ![(m₀ : ℝ), (r₀ : ℝ) * t, (r₀ : ℝ)] Q := by
    simp only [p, eval_evalLine3, eval_C, eval_mul, eval_X]
  set K : ℕ := N / (45 * D * r₀)
  have hp_bound : ∀ k : ℕ, 1 ≤ k → k ≤ K → |p.eval (k : ℝ) - 1 / 2| ≤ 1 := by
    intro k hk1 hkK
    set a : ℕ := k * r₀
    have ha_pos : 0 < a := Nat.mul_pos (by omega) hr₀_pos
    have haR_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha_pos
    have h45 : 45 * D * a ≤ N := by
      calc 45 * D * a = 45 * D * r₀ * k := by dsimp only [a]; ring
        _ ≤ 45 * D * r₀ * K := Nat.mul_le_mul_left _ hkK
        _ ≤ N := Nat.mul_div_le N (45 * D * r₀)
    set L_a : ℕ := N / a
    have hLa_mul : a * L_a ≤ N := Nat.mul_div_le N a
    have hLa_gt : (N : ℝ) / a - 1 < L_a := by
      have hlt : N < a * (L_a + 1) := by
        have h := Nat.lt_div_mul_add ha_pos (a := N)
        dsimp only [L_a]; nlinarith
      have hltR : (N : ℝ) < a * (L_a + 1) := by exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ haR_pos]
      linarith
    set f_k : ℝ[X] := evalLine3 Q (C (a : ℝ) * X) (C (a : ℝ)) (C (r₀ : ℝ)) - C (1 / 2 : ℝ)
    have hfk_deg : f_k.natDegree ≤ D :=
      natDegree_sub_C.le.trans ((natDegree_evalLine3_le Q ((natDegree_C_mul_le _ _).trans
        natDegree_X_le) ((natDegree_C _).le.trans zero_le_one)
        ((natDegree_C _).le.trans zero_le_one)).trans hQ_deg)
    have hfk_eval (t : ℝ) :
        f_k.eval t = MvPolynomial.eval ![(a : ℝ) * t, (a : ℝ), (r₀ : ℝ)] Q - 1 / 2 := by
      simp only [f_k, eval_sub, eval_evalLine3, eval_C, eval_mul, eval_X]
    have hfk_nat : ∀ j : ℕ, j ≤ L_a → |f_k.eval (j : ℝ)| ≤ 1 / 2 := fun j hj => by
      have haj : a * j ≤ N := (Nat.mul_le_mul_left a hj).trans hLa_mul
      have hr₀_aj : r₀ ∣ a * j := ⟨k * j, by dsimp only [a]; ring⟩
      have hmem := hgrid (a * j) a r₀ haj ha_pos hr₀_pos (dvd_mul_right a j)
        (Nat.dvd_sub hdvd hr₀_aj)
      rw [Nat.cast_mul] at hmem
      rw [hfk_eval]
      exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    set t₀ : ℝ := (m₀ : ℝ) / a
    have ht₀_val : (a : ℝ) * t₀ = (m₀ : ℝ) := mul_div_cancel₀ _ haR_pos.ne'
    have hNa_ge : (45 : ℝ) * D ≤ (N : ℝ) / a := by
      rw [le_div_iff₀ haR_pos]; exact_mod_cast h45
    have ht₀_lo : 0 ≤ t₀ - 14 * (D : ℝ) := by
      have : (15 : ℝ) * D ≤ t₀ := by
        calc (15 : ℝ) * D = (45 * D) / 3 := by ring
          _ ≤ ((N : ℝ) / a) / 3 := by linarith
          _ = ((N : ℝ) / 3) / a := by ring
          _ ≤ (m₀ : ℝ) / a := div_le_div_of_nonneg_right hm₀_lo haR_pos.le
      linarith
    have ht₀_hi : t₀ + 14 * (D : ℝ) ≤ (L_a : ℝ) := by
      have h1 : t₀ ≤ 2 / 3 * ((N : ℝ) / a) := by
        calc t₀ = (m₀ : ℝ) / a := rfl
          _ ≤ (2 * (N : ℝ) / 3) / a := div_le_div_of_nonneg_right hm₀_hi haR_pos.le
          _ = 2 / 3 * ((N : ℝ) / a) := by ring
      linarith
    have hint := abs_eval_le_two_mul_of_forall_nat hfk_deg (by norm_num) hfk_nat
      (W := 14 * (D : ℝ)) (by positivity) ht₀_lo ht₀_hi le_rfl
    have hmatch : f_k.eval t₀ = p.eval (k : ℝ) - 1 / 2 := by
      rw [hfk_eval, ht₀_val, hp_eval]
      have ha_cast : (a : ℝ) = (r₀ : ℝ) * (k : ℝ) := by dsimp only [a]; push_cast; ring
      rw [ha_cast]
    rw [hmatch] at hint
    linarith
  by_cases hK : K ≤ 16 * D ^ 2
  · have hN_lt : N < 45 * D * r₀ * (K + 1) := by
      have hpos : 0 < 45 * D * r₀ := Nat.mul_pos (Nat.mul_pos (by omega) hD_pos) hr₀_pos
      have h := Nat.lt_div_mul_add hpos (a := N)
      dsimp only [K]; nlinarith
    have hN_le : N ≤ 45 * D * r₀ * (16 * D ^ 2 + 1) := by nlinarith
    have hNR : (N : ℝ) ≤ 45 * D * r₀ * (16 * D ^ 2 + 1) := by exact_mod_cast hN_le
    have hD2 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    have h17 : (N : ℝ) ≤ 765 * (r₀ : ℝ) * (D : ℝ) ^ 3 := by nlinarith
    have hδN : δ * (N : ℝ) ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hδ_le1 (Nat.cast_nonneg N)
    nlinarith
  · push Not at hK
    have hK_ge : 16 * D ^ 2 ≤ K - 1 := by omega
    have hK_pos : 0 < K - 1 := by nlinarith
    set q : ℝ[X] := p.comp (X + 1) - C (1 / 2 : ℝ)
    have hq_deg : q.natDegree ≤ D :=
      natDegree_sub_C.le.trans ((natDegree_comp_le.trans (Nat.mul_le_mul_left _
        (natDegree_add_le_of_degree_le natDegree_X_le
          (natDegree_one.le.trans zero_le_one)))).trans (by omega))
    have hq_eval (u : ℝ) : q.eval u = p.eval (u + 1) - 1 / 2 := by
      simp only [q, eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_C]
    have hq_nat : ∀ j : ℕ, j ≤ K - 1 → |q.eval (j : ℝ)| ≤ 1 := fun j hj => by
      rw [hq_eval, show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; rfl]
      exact hp_bound (j + 1) (by omega) (by omega)
    have hq_ext : ∀ u ∈ Icc (-1 : ℝ) (K - 1 : ℕ), |q.eval u| ≤ 4 := fun u hu =>
      abs_eval_le_four_on_neg_one_Icc hD_pos hK_ge hq_deg hq_nat hu
    set u₀ : ℝ := 1 / (r₀ : ℝ) - 1
    have hu₀_neg : u₀ < 0 := by
      have : 1 / (r₀ : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hu₀_gt : -1 < u₀ := by
      have : (0 : ℝ) < 1 / (r₀ : ℝ) := by positivity
      linarith
    obtain ⟨ξ, hξ, hξ'⟩ := exists_hasDerivAt_eq_slope (fun t => q.eval t)
      (fun t => (derivative q).eval t) hu₀_neg q.continuous.continuousOn fun t _ => q.hasDerivAt t
    have hq_diff : δ / 2 ≤ |q.eval 0 - q.eval u₀| := by
      rw [hq_eval, hq_eval, zero_add, hp_eval, hp_eval]
      have hu₀_mul : (r₀ : ℝ) * (u₀ + 1) = 1 := by
        dsimp only [u₀]; field_simp [show (r₀ : ℝ) ≠ 0 by linarith]; ring
      rw [mul_one, hu₀_mul]
      simpa only [sub_sub_sub_cancel_right] using hcase2
    have hdenom_pos : 0 < 0 - u₀ := by linarith
    have hdenom_le : 0 - u₀ ≤ 1 := by linarith
    have hderiv_ge : δ / 2 ≤ |(derivative q).eval ξ| := by
      rw [hξ', abs_div, abs_of_pos hdenom_pos, le_div_iff₀ hdenom_pos]
      nlinarith
    have hξ_mem : ξ ∈ Icc (-1 : ℝ) (K - 1 : ℕ) :=
      ⟨by linarith [hξ.1], by linarith [hξ.2, (Nat.cast_nonneg (K - 1) : (0 : ℝ) ≤ (K - 1 : ℕ))]⟩
    have hmarkov := Polynomial.sub_mul_abs_eval_derivative_le hq_deg
      (a := -1) (b := ((K - 1 : ℕ) : ℝ))
      (by linarith [Nat.cast_pos (α := ℝ).mpr hK_pos]) hq_ext hξ_mem
    have hlen : ((K - 1 : ℕ) : ℝ) - (-1) = (K : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; ring
    rw [hlen] at hmarkov
    have hK_bound : δ * (K : ℝ) ≤ 16 * (D : ℝ) ^ 2 := by
      have h1 : (K : ℝ) * (δ / 2) ≤ (K : ℝ) * |(derivative q).eval ξ| :=
        mul_le_mul_of_nonneg_left hderiv_ge (Nat.cast_nonneg K)
      linarith
    have hK1 : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
      linarith
    have hN_lt_K : (N : ℝ) ≤ 45 * D * r₀ * ((K : ℝ) + 1) := by
      have hpos : 0 < 45 * D * r₀ := Nat.mul_pos (Nat.mul_pos (by omega) hD_pos) hr₀_pos
      have : N < 45 * D * r₀ * (K + 1) := by
        have h := Nat.lt_div_mul_add hpos (a := N)
        dsimp only [K]; nlinarith
      exact_mod_cast this.le
    have hprod1 : δ * ((K : ℝ) + 1) ≤ 32 * (D : ℝ) ^ 2 := by nlinarith
    have hprod2 : δ * (N : ℝ) ≤ 45 * (D : ℝ) * (r₀ : ℝ) * (δ * ((K : ℝ) + 1)) := by
      have := mul_le_mul_of_nonneg_left hN_lt_K hδ_pos.le
      linarith
    nlinarith

/-- **Two-block divisibility grid predicate**: `(m, a, b)` is a valid parameter triple for total
domain size `N` when `m ≤ N`, `0 < a`, `0 < b`, `a ∣ m`, and `b ∣ (N - m)`. -/
@[expose] def IsDivisibilityGridPoint (N m a b : ℕ) : Prop :=
  m ≤ N ∧ 0 < a ∧ 0 < b ∧ a ∣ m ∧ b ∣ (N - m)

/-- **Trivariate divisibility-grid degree lower bound**: suppose `Q : MvPolynomial (Fin 3) ℝ` has
total degree at most `D`, takes values in `[0, 1]` at every integer triple `(m, a, b)` satisfying
`IsDivisibilityGridPoint N m a b`, and separates `(m₀, r₀, r₀)` from `(m₀, 1, 1)` by at least
`δ > 0` (where `2 ≤ r₀`, `r₀ ∣ N`, and `m₀ = (N / r₀ / 2) * r₀`).
Then `δ * N ≤ 1440 * r₀ * D³`. -/
theorem trivariate_grid_degree_lower_bound {N r₀ D : ℕ} (hr₀ : 2 ≤ r₀) (hdvd : r₀ ∣ N)
    {Q : MvPolynomial (Fin 3) ℝ} (hQ_deg : Q.totalDegree ≤ D)
    (hgrid : ∀ m a b : ℕ, IsDivisibilityGridPoint N m a b →
      MvPolynomial.eval ![(m : ℝ), (a : ℝ), (b : ℝ)] Q ∈ Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hsep : δ ≤ |MvPolynomial.eval ![(((N / r₀ / 2 * r₀ : ℕ) : ℝ)), (r₀ : ℝ), (r₀ : ℝ)] Q -
      MvPolynomial.eval ![(((N / r₀ / 2 * r₀ : ℕ) : ℝ)), 1, 1] Q|) :
    δ * (N : ℝ) ≤ 1440 * (r₀ : ℝ) * (D : ℝ) ^ 3 := by
  have hgrid' : ∀ m a b : ℕ, m ≤ N → 0 < a → 0 < b → a ∣ m → b ∣ (N - m) →
      MvPolynomial.eval ![(m : ℝ), (a : ℝ), (b : ℝ)] Q ∈ Icc (0 : ℝ) 1 :=
    fun m a b hm ha hb ham hbm => hgrid m a b ⟨hm, ha, hb, ham, hbm⟩
  set qN : ℕ := N / r₀
  set m₀ : ℕ := qN / 2 * r₀
  have hN_eq : qN * r₀ = N := Nat.div_mul_cancel hdvd
  have hm₀_le : m₀ ≤ N := by
    dsimp only [m₀]
    rw [← hN_eq]
    exact Nat.mul_le_mul_right r₀ (Nat.div_le_self qN 2)
  have hm₀_dvd : r₀ ∣ m₀ := ⟨qN / 2, by dsimp only [m₀]; ring⟩
  have hsub_dvd : r₀ ∣ (N - m₀) := by
    refine ⟨qN - qN / 2, ?_⟩
    rw [← hN_eq]
    dsimp only [m₀]
    rw [← Nat.sub_mul, mul_comm]
  have hD_pos : 1 ≤ D := by
    by_contra hD0
    have hD_eq : D = 0 := by omega
    have hQ0 : Q.totalDegree = 0 := Nat.le_zero.mp (hD_eq ▸ hQ_deg)
    have hQc : Q = MvPolynomial.C (Q.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQ0
    rw [hQc, MvPolynomial.eval_C, MvPolynomial.eval_C, sub_self, abs_zero] at hsep
    linarith
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD_pos
  have hr₀_pos : 0 < r₀ := by omega
  have hr₀R : (2 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  have hδ_le1 : δ ≤ 1 := by
    have h1 := hgrid' m₀ r₀ r₀ hm₀_le hr₀_pos hr₀_pos hm₀_dvd hsub_dvd
    have h2 := hgrid' m₀ 1 1 hm₀_le Nat.one_pos Nat.one_pos (one_dvd _) (one_dvd _)
    rw [Nat.cast_one] at h2
    have habs : |MvPolynomial.eval ![(m₀ : ℝ), (r₀ : ℝ), (r₀ : ℝ)] Q -
        MvPolynomial.eval ![(m₀ : ℝ), 1, 1] Q| ≤ 1 :=
      abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    linarith
  by_cases hqN : qN ≤ 2
  · have hN_le : (N : ℝ) ≤ 2 * r₀ := by
      have : N ≤ 2 * r₀ := by nlinarith
      exact_mod_cast this
    have hD3 : (1 : ℝ) ≤ (D : ℝ) ^ 3 := by nlinarith [sq_nonneg ((D : ℝ) - 1)]
    nlinarith
  have hqN3 : 3 ≤ qN := by omega
  have hm₀_lo : (N : ℝ) / 3 ≤ (m₀ : ℝ) := by
    have h1 : qN ≤ 3 * (qN / 2) := by omega
    have h2 : N ≤ 3 * m₀ := by
      calc N = qN * r₀ := hN_eq.symm
        _ ≤ 3 * (qN / 2) * r₀ := Nat.mul_le_mul_right r₀ h1
        _ = 3 * m₀ := by dsimp only [m₀]; ring
    have : (N : ℝ) ≤ 3 * m₀ := by exact_mod_cast h2
    linarith
  have hm₀_hi : (m₀ : ℝ) ≤ 2 * (N : ℝ) / 3 := by
    have h1 : 3 * (qN / 2) ≤ 2 * qN := by omega
    have h2 : 3 * m₀ ≤ 2 * N := by
      calc 3 * m₀ = 3 * (qN / 2) * r₀ := by dsimp only [m₀]; ring
        _ ≤ 2 * qN * r₀ := Nat.mul_le_mul_right r₀ h1
        _ = 2 * N := by rw [mul_assoc, hN_eq]
    have : 3 * (m₀ : ℝ) ≤ 2 * N := by exact_mod_cast h2
    linarith
  set v₁ := MvPolynomial.eval ![(m₀ : ℝ), 1, 1] Q
  set v_mid := MvPolynomial.eval ![(m₀ : ℝ), 1, (r₀ : ℝ)] Q
  set v₂ := MvPolynomial.eval ![(m₀ : ℝ), (r₀ : ℝ), (r₀ : ℝ)] Q
  have htri : δ / 2 ≤ |v_mid - v₁| ∨ δ / 2 ≤ |v₂ - v_mid| := by
    have h := abs_sub_le v₂ v_mid v₁
    rcases le_or_gt (δ / 2) |v_mid - v₁| with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  rcases htri with hcase1 | hcase2
  · exact trivariate_grid_case1 hr₀ hm₀_le hD_pos hm₀_lo hm₀_hi hQ_deg hgrid' hδ_pos hδ_le1 hcase1
  · exact trivariate_grid_case2 hr₀ hdvd hD_pos hm₀_lo hm₀_hi hQ_deg hgrid' hδ_pos hδ_le1 hcase2

end TrivariateGridBound

end Cslib.Quantum
