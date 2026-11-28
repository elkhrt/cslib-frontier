module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coppersmith–Rivlin Extrapolation Bound for Bounded Polynomials

Self-contained proof of the Coppersmith–Rivlin extrapolation inequality for univariate real
polynomials bounded on consecutive integer grid points `{0, …, M}`: if a polynomial `q ∈ ℝ[X]` of
degree at most `d ≥ 1` satisfies `|q(k)| ≤ B` for every `k ∈ {0, …, M}` with `M ≥ 2 * d`, then on
the interval `[M, M + 1]` it satisfies `|q(x)| ≤ Real.exp 25 * B * Real.exp (20 * d² / M)`.

## Main results

* `CslibFrontier.coppersmithRivlin_extrapolation`: explicit exponential extrapolation bound on
  `[M, M + 1]` for degree-`≤ d` polynomials bounded on `{0, …, M}`.
-/

public section

namespace CslibFrontier

open Finset Polynomial
open scoped BigOperators

/-! ### Part 1: Elementary summation and factorial bounds -/

section ElemBounds

/-- Sharp telescoping bound: for `1 ≤ a ≤ m`, `∑_{i = a + 1}^m 1 / i² ≤ 1 / a - 1 / m`. -/
private theorem sum_inv_sq_Ioc_le_sub {a m : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) :
    ∑ i ∈ Finset.Ioc a m, (1 : ℝ) / (i : ℝ) ^ 2 ≤ 1 / (a : ℝ) - 1 / (m : ℝ) := by
  induction m with
  | zero => omega
  | succ m ihm =>
    by_cases hma : a ≤ m
    · have hstep : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hstep, Finset.sum_insert (by simp)]
      have h1 := ihm hma
      have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hm1pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hterm : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hmpos.ne' hm1pos.ne',
          div_le_div_iff₀ (by positivity) (mul_pos hmpos hm1pos)]
        push_cast
        nlinarith
      linarith
    · have heq : m + 1 = a := by omega
      rw [heq]
      simp

/-- Telescoping bound on the tail of `∑ 1 / i²`: for `a ≥ 1`,
`∑_{i = a + 1}^b 1 / i² ≤ 1 / a`. -/
private theorem sum_inv_sq_Ioc_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ i ∈ Finset.Ioc a b, (1 : ℝ) / (i : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  by_cases hab : a ≤ b
  · have h := sum_inv_sq_Ioc_le_sub ha hab
    have hb : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- Harmonic sum bound: `∑_{k = 1}^m 1 / k ≤ 1 + log m` for `m ≥ 1`. -/
private theorem sum_inv_Icc_le_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · have hstep : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hstep, Finset.sum_insert (by simp)]
      have h1 := ih hmpos
      have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
      have hm1R : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hlog : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log m := by
        have hsub : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
            (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hmR hm1R)
        rw [Real.log_div hmR.ne' hm1R.ne'] at hsub
        have hfrac : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith

/-- For all `1 ≤ r ≤ j`, `(2 * r / j) * (1 + log j) ≤ 2 * r + 4`. -/
private theorem two_mul_div_mul_one_add_log_le {r j : ℕ} (hr : 1 ≤ r) (hrj : r ≤ j) :
    (2 * (r : ℝ) / (j : ℝ)) * (1 + Real.log (j : ℝ)) ≤ 2 * (r : ℝ) + 4 := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hrjR : (r : ℝ) ≤ j := by exact_mod_cast hrj
  have hlog : Real.log (j : ℝ) ≤ (r : ℝ) + (j : ℝ) / (r : ℝ) := by
    have h1 : Real.log (j : ℝ) = Real.log (r : ℝ) + Real.log ((j : ℝ) / (r : ℝ)) := by
      rw [Real.log_div hjpos.ne' hrpos.ne']; ring
    have h2 : Real.log (r : ℝ) ≤ (r : ℝ) :=
      (Real.log_le_sub_one_of_pos hrpos).trans (by linarith)
    have h3 : Real.log ((j : ℝ) / (r : ℝ)) ≤ (j : ℝ) / (r : ℝ) :=
      (Real.log_le_sub_one_of_pos (div_pos hjpos hrpos)).trans (by linarith)
    linarith
  have hdiv1 : (r : ℝ) / (j : ℝ) ≤ 1 := (div_le_one hjpos).mpr hrjR
  calc (2 * (r : ℝ) / (j : ℝ)) * (1 + Real.log (j : ℝ))
      ≤ (2 * (r : ℝ) / (j : ℝ)) * (1 + (r : ℝ) + (j : ℝ) / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * ((r : ℝ) / (j : ℝ)) * (1 + (r : ℝ)) + 2 := by
        field_simp
    _ ≤ 2 * 1 * (1 + (r : ℝ)) + 2 := by
        have : 0 ≤ (1 : ℝ) + r := by positivity
        nlinarith
    _ = 2 * (r : ℝ) + 4 := by ring

/-- `(d!)² ≤ (d - m)! * (d + m)!` for all `m ≤ d`. -/
private theorem sq_factorial_le_factorial_sub_mul_add {d m : ℕ} (hm : m ≤ d) :
    d.factorial ^ 2 ≤ (d - m).factorial * (d + m).factorial := by
  induction m with
  | zero => simp [sq]
  | succ m ih =>
    have h1 := ih (by omega)
    have hstep : (d - m) * (d - (m + 1)).factorial = (d - m).factorial := by
      have : d - m = (d - (m + 1)) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hfac : (d + (m + 1)).factorial = (d + m + 1) * (d + m).factorial := by
      rw [show d + (m + 1) = (d + m) + 1 by omega, Nat.factorial_succ]
    have hmul : (d - m).factorial * (d + m).factorial ≤
        (d - (m + 1)).factorial * (d + (m + 1)).factorial := by
      rw [← hstep, hfac]
      have hle : d - m ≤ d + m + 1 := by omega
      calc (d - m) * (d - (m + 1)).factorial * (d + m).factorial
          = (d - m) * ((d - (m + 1)).factorial * (d + m).factorial) := by ring
        _ ≤ (d + m + 1) * ((d - (m + 1)).factorial * (d + m).factorial) :=
            Nat.mul_le_mul_right _ hle
        _ = (d - (m + 1)).factorial * ((d + m + 1) * (d + m).factorial) := by ring
    exact h1.trans hmul

/-- `n ^ n / n! ≤ exp n` for every `n : ℕ`. -/
private theorem pow_self_div_factorial_le_exp (n : ℕ) :
    (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  exact (Finset.single_le_sum (fun k _ => by positivity) hmem).trans h

/-- Elementary inequality `1 / (1 - u) ≤ exp (2 * u)` for `0 ≤ u ≤ 1 / 2`. -/
private theorem inv_one_sub_le_exp_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (1 - u)⁻¹ ≤ Real.exp (2 * u) := by
  have hpos : 0 < 1 - u := by linarith
  have h1 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  exact h1.trans (by simpa only [add_comm] using Real.add_one_le_exp (2 * u))

private theorem prod_Ioc_zero_eq_factorial (k : ℕ) :
    ∏ i ∈ Finset.Ioc 0 k, (i : ℝ) = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Ioc 0 (k + 1) = insert (k + 1) (Finset.Ioc 0 k) by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul]

/-- Exact telescoping product for `i = m + 1, …, d`:
`∏_{i = m + 1}^d i² / (i² - m²) ≤ 4^m`. -/
private theorem prod_sq_div_sq_sub_le_four_pow {m d : ℕ} (hmd : m ≤ d) :
    ∏ i ∈ Finset.Ioc m d, ((i : ℝ) ^ 2 / ((i : ℝ) ^ 2 - (m : ℝ) ^ 2)) ≤ 4 ^ m := by
  have hnum : ∏ i ∈ Finset.Ioc m d, (i : ℝ) = (d.factorial : ℝ) / (m.factorial : ℝ) := by
    have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [eq_div_iff hmfac]
    have hsplit : Finset.Ioc 0 m ∪ Finset.Ioc m d = Finset.Ioc 0 d := by
      ext x; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Ioc 0 m) (Finset.Ioc m d) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [Finset.mem_Ioc] at h1 h2; omega
    rw [← prod_Ioc_zero_eq_factorial m, ← prod_Ioc_zero_eq_factorial d, ← hsplit,
      Finset.prod_union hdisj, mul_comm]
  have hsub : ∏ i ∈ Finset.Ioc m d, ((i : ℝ) - (m : ℝ)) = ((d - m).factorial : ℝ) := by
    clear hnum
    induction d with
    | zero =>
      have : m = 0 := by omega
      subst this; simp
    | succ d ih =>
      by_cases hmd' : m ≤ d
      · have hcast_sub : ((d - m : ℕ) : ℝ) = (d : ℝ) - (m : ℝ) := Nat.cast_sub hmd'
        rw [show Finset.Ioc m (d + 1) = insert (d + 1) (Finset.Ioc m d) by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp), ih hmd',
          show d + 1 - m = (d - m) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one, hcast_sub]
        ring
      · have : m = d + 1 := by omega
        subst this; simp
  have hadd : ∏ i ∈ Finset.Ioc m d, ((i : ℝ) + (m : ℝ)) =
      ((d + m).factorial : ℝ) / ((2 * m).factorial : ℝ) := by
    clear hnum hsub
    have h2m : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff h2m]
    induction d with
    | zero =>
      have : m = 0 := by omega
      subst this; simp
    | succ d ih =>
      by_cases hmd' : m ≤ d
      · rw [show Finset.Ioc m (d + 1) = insert (d + 1) (Finset.Ioc m d) by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp), mul_assoc, ih hmd',
          show d + 1 + m = (d + m) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      · have : m = d + 1 := by omega
        subst this
        simp [two_mul]
  have heq : ∏ i ∈ Finset.Ioc m d, ((i : ℝ) ^ 2 / ((i : ℝ) ^ 2 - (m : ℝ) ^ 2)) =
      (((2 * m).choose m : ℕ) : ℝ) *
        ((d.factorial : ℝ) ^ 2 / (((d - m).factorial : ℝ) * ((d + m).factorial : ℝ))) := by
    have hfac : ∀ i ∈ Finset.Ioc m d,
        ((i : ℝ) ^ 2 / ((i : ℝ) ^ 2 - (m : ℝ) ^ 2)) =
          ((i : ℝ) * (i : ℝ)) / (((i : ℝ) - (m : ℝ)) * ((i : ℝ) + (m : ℝ))) := fun i _ => by
      congr 1 <;> ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, hnum, hsub, hadd]
    have hch : (((2 * m).choose m : ℕ) : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) =
        ((2 * m).factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      rw [show 2 * m - m = m by omega] at hnat
      exact_mod_cast hnat
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdm0 : ((d - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdp0 : ((d + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2m0 : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    have hmul : (d.factorial : ℝ) ^ 2 * ((2 * m).factorial : ℝ) =
        (((2 * m).choose m : ℕ) : ℝ) * (m.factorial : ℝ) ^ 2 * (d.factorial : ℝ) ^ 2 := by
      linear_combination -(d.factorial : ℝ) ^ 2 * hch
    linarith
  rw [heq]
  have hrat : (d.factorial : ℝ) ^ 2 / (((d - m).factorial : ℝ) * ((d + m).factorial : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast sq_factorial_le_factorial_sub_mul_add hmd
  have hch4 : (((2 * m).choose m : ℕ) : ℝ) ≤ 4 ^ m := by
    have hnat : (2 * m).choose m ≤ 2 ^ (2 * m) := Nat.choose_le_two_pow (2 * m) m
    have h4 : (2 : ℕ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
    exact_mod_cast hnat.trans_eq h4
  calc (((2 * m).choose m : ℕ) : ℝ) *
        ((d.factorial : ℝ) ^ 2 / (((d - m).factorial : ℝ) * ((d + m).factorial : ℝ)))
      ≤ (((2 * m).choose m : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hrat (by positivity)
    _ ≤ 4 ^ m := by simpa using hch4

/-- Exact unshifted quadratic product for `1 ≤ j ≤ d`:
`∏_{i ∈ {1..d} \ {j}} i² / |j² - i²| ≤ 2`. -/
private theorem prod_sq_div_abs_sq_sub_le_two {j d : ℕ} (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    ∏ i ∈ (Finset.Icc 1 d).erase j, ((i : ℝ) ^ 2 / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2|) ≤ 2 := by
  have hsplit : (Finset.Icc 1 d).erase j = Finset.Ico 1 j ∪ Finset.Ioc j d := by
    ext x; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Ico 1 j) (Finset.Ioc j d) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hleft_abs : ∏ i ∈ Finset.Ico 1 j, ((i : ℝ) ^ 2 / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2|) =
      ((j - 1).factorial : ℝ) * (j.factorial : ℝ) / ((2 * j - 1).factorial : ℝ) := by
    have h1 : ∀ i ∈ Finset.Ico 1 j,
        (i : ℝ) ^ 2 / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| =
          ((i : ℝ) * (i : ℝ)) / (((j : ℝ) - (i : ℝ)) * ((j : ℝ) + (i : ℝ))) := fun i hi => by
      have hij : (i : ℝ) < j := by exact_mod_cast (Finset.mem_Ico.mp hi).2
      rw [abs_of_pos (by nlinarith)]; congr 1 <;> ring
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib]
    have hp1 : ∏ i ∈ Finset.Ico 1 j, (i : ℝ) = ((j - 1).factorial : ℝ) := by
      have : Finset.Ico 1 j = Finset.Ioc 0 (j - 1) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
      rw [this, prod_Ioc_zero_eq_factorial]
    have hp2 : ∏ i ∈ Finset.Ico 1 j, ((j : ℝ) - (i : ℝ)) = ((j - 1).factorial : ℝ) := by
      have hbij : ∏ i ∈ Finset.Ico 1 j, ((j : ℝ) - (i : ℝ)) =
          ∏ k ∈ Finset.Ico 1 j, (k : ℝ) := by
        refine Finset.prod_bij (fun i _ => j - i) (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ h => ?_)
          (fun k hk => ?_) (fun i hi => ?_)
        · simp only [Finset.mem_Ico] at hi ⊢; omega
        · simp only [Finset.mem_Ico] at hi₁ hi₂; omega
        · simp only [Finset.mem_Ico] at hk
          exact ⟨j - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · simp only [Finset.mem_Ico] at hi
          exact (Nat.cast_sub hi.2.le).symm
      rw [hbij, hp1]
    have hp3 : ∏ i ∈ Finset.Ico 1 j, ((j : ℝ) + (i : ℝ)) =
        ((2 * j - 1).factorial : ℝ) / (j.factorial : ℝ) := by
      have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [eq_div_iff hj0]
      have hbij : ∏ i ∈ Finset.Ico 1 j, ((j : ℝ) + (i : ℝ)) =
          ∏ k ∈ Finset.Ioc j (2 * j - 1), (k : ℝ) := by
        refine Finset.prod_bij (fun i _ => j + i) (fun i hi => ?_) (fun _ _ _ _ h => by omega)
          (fun k hk => ?_) (fun i _ => by push_cast; rfl)
        · simp only [Finset.mem_Ico, Finset.mem_Ioc] at hi ⊢; omega
        · simp only [Finset.mem_Ioc] at hk
          exact ⟨k - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [hbij]
      have hsplit' : Finset.Ioc 0 j ∪ Finset.Ioc j (2 * j - 1) = Finset.Ioc 0 (2 * j - 1) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj' : Disjoint (Finset.Ioc 0 j) (Finset.Ioc j (2 * j - 1)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          simp only [Finset.mem_Ioc] at h1 h2; omega
      rw [← prod_Ioc_zero_eq_factorial j, ← prod_Ioc_zero_eq_factorial (2 * j - 1), ← hsplit',
        Finset.prod_union hdisj', mul_comm]
    rw [hp1, hp2, hp3]
    have h0 : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1' : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2' : ((2 * j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  have hright_abs : ∏ i ∈ Finset.Ioc j d, ((i : ℝ) ^ 2 / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2|) =
      ((2 * j).factorial : ℝ) / ((j.factorial : ℝ) ^ 2) *
        ((d.factorial : ℝ) ^ 2 / (((d - j).factorial : ℝ) * ((d + j).factorial : ℝ))) := by
    have h1 : ∀ i ∈ Finset.Ioc j d,
        (i : ℝ) ^ 2 / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| =
          ((i : ℝ) * (i : ℝ)) / (((i : ℝ) - (j : ℝ)) * ((i : ℝ) + (j : ℝ))) := fun i hi => by
      have hji : (j : ℝ) < i := by exact_mod_cast (Finset.mem_Ioc.mp hi).1
      rw [abs_of_neg (by nlinarith)]; congr 1 <;> ring
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib]
    have hp1 : ∏ i ∈ Finset.Ioc j d, (i : ℝ) = (d.factorial : ℝ) / (j.factorial : ℝ) := by
      have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [eq_div_iff hj0]
      have hsplit' : Finset.Ioc 0 j ∪ Finset.Ioc j d = Finset.Ioc 0 d := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj' : Disjoint (Finset.Ioc 0 j) (Finset.Ioc j d) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          simp only [Finset.mem_Ioc] at h1 h2; omega
      rw [← prod_Ioc_zero_eq_factorial j, ← prod_Ioc_zero_eq_factorial d, ← hsplit',
        Finset.prod_union hdisj', mul_comm]
    have hp2 : ∏ i ∈ Finset.Ioc j d, ((i : ℝ) - (j : ℝ)) = ((d - j).factorial : ℝ) := by
      have hbij : ∏ i ∈ Finset.Ioc j d, ((i : ℝ) - (j : ℝ)) =
          ∏ k ∈ Finset.Ioc 0 (d - j), (k : ℝ) := by
        refine Finset.prod_bij (fun i _ => i - j) (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ h => ?_)
          (fun k hk => ?_) (fun i hi => ?_)
        · simp only [Finset.mem_Ioc] at hi ⊢; omega
        · simp only [Finset.mem_Ioc] at hi₁ hi₂; omega
        · simp only [Finset.mem_Ioc] at hk
          exact ⟨j + k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
        · simp only [Finset.mem_Ioc] at hi
          exact (Nat.cast_sub hi.1.le).symm
      rw [hbij, prod_Ioc_zero_eq_factorial]
    have hp3 : ∏ i ∈ Finset.Ioc j d, ((i : ℝ) + (j : ℝ)) =
        ((d + j).factorial : ℝ) / ((2 * j).factorial : ℝ) := by
      have h2j0 : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [eq_div_iff h2j0]
      have hbij : ∏ i ∈ Finset.Ioc j d, ((i : ℝ) + (j : ℝ)) =
          ∏ k ∈ Finset.Ioc (2 * j) (d + j), (k : ℝ) := by
        refine Finset.prod_bij (fun i _ => i + j) (fun i hi => ?_) (fun _ _ _ _ h => by omega)
          (fun k hk => ?_) (fun i _ => by push_cast; rfl)
        · simp only [Finset.mem_Ioc] at hi ⊢; omega
        · simp only [Finset.mem_Ioc] at hk
          exact ⟨k - j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [hbij]
      have hsplit' : Finset.Ioc 0 (2 * j) ∪ Finset.Ioc (2 * j) (d + j) = Finset.Ioc 0 (d + j) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj' : Disjoint (Finset.Ioc 0 (2 * j)) (Finset.Ioc (2 * j) (d + j)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          simp only [Finset.mem_Ioc] at h1 h2; omega
      rw [← prod_Ioc_zero_eq_factorial (2 * j), ← prod_Ioc_zero_eq_factorial (d + j), ← hsplit',
        Finset.prod_union hdisj', mul_comm]
    rw [hp1, hp2, hp3]
    have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2j0 : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdm0 : ((d - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdp0 : ((d + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  rw [hleft_abs, hright_abs]
  have h2j : ((2 * j).factorial : ℝ) = 2 * (j : ℝ) * ((2 * j - 1).factorial : ℝ) := by
    have : 2 * j = (2 * j - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.factorial_succ]
    push_cast
    rw [show ((2 * j - 1 : ℕ) : ℝ) + 1 = 2 * (j : ℝ) by exact_mod_cast this.symm]
  have hjf : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
    have : j = (j - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.factorial_succ]
    push_cast
    rw [show ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) by exact_mod_cast this.symm]
  have hsimp : ((j - 1).factorial : ℝ) * (j.factorial : ℝ) / ((2 * j - 1).factorial : ℝ) *
      (((2 * j).factorial : ℝ) / (j.factorial : ℝ) ^ 2) = 2 := by
    have h1' : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2' : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3' : ((2 * j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [h2j, hjf]
    field_simp
  rw [← mul_assoc, hsimp]
  have hrat : (d.factorial : ℝ) ^ 2 / (((d - j).factorial : ℝ) * ((d + j).factorial : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast sq_factorial_le_factorial_sub_mul_add hjd
  linarith

end ElemBounds

/-! ### Part 2: Coppersmith–Rivlin extrapolation bound -/

section CoppersmithRivlin

/-- Piecewise quadratic interpolation offsets `s_r(i) = i` for `i ≤ r`, `⌊i² / r⌋` for `i > r`. -/
private def quadOffset (r i : ℕ) : ℕ :=
  if i ≤ r then i else i ^ 2 / r

private theorem quadOffset_strictMono {r : ℕ} (hr : 1 ≤ r) : StrictMono (quadOffset r) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  unfold quadOffset
  by_cases h1 : i ≤ r
  · by_cases h2 : i + 1 ≤ r
    · simp only [h1, h2, ↓reduceIte]; omega
    · have hir : i = r := by omega
      subst i
      have hnot : ¬r + 1 ≤ r := by omega
      simp only [le_refl, hnot, ↓reduceIte]
      have hdiv : r + 2 ≤ (r + 1) ^ 2 / r := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        nlinarith
      omega
  · have h2 : ¬i + 1 ≤ r := by omega
    simp only [h1, h2, ↓reduceIte]
    have hstep : i ^ 2 / r + 2 ≤ (i + 1) ^ 2 / r := by
      have h1' : i ^ 2 / r * r ≤ i ^ 2 := Nat.div_mul_le_self (i ^ 2) r
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    omega

private theorem quadOffset_le_of_le {r d M : ℕ} (hr : 1 ≤ r)
    (h2d : 2 * d ≤ M) (hrm : 2 * d ^ 2 ≤ r * M) {i : ℕ} (hi : i ≤ d) :
    quadOffset r i ≤ M := by
  have hle : quadOffset r i ≤ quadOffset r d := (quadOffset_strictMono hr).monotone hi
  refine hle.trans ?_
  unfold quadOffset
  split_ifs with hdr
  · omega
  · have hdiv : d ^ 2 / r ≤ M / 2 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have hM2 : M ≤ 2 * (M / 2) + 1 := by omega
      have h2le : 2 * d ^ 2 ≤ 2 * (r * (M / 2)) + r := by
        have := Nat.mul_le_mul_left r hM2
        nlinarith
      omega
    omega

/-- Bound on `L 0` for `j = 0`. -/
private theorem lagrange_bound_zero {r d : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) :
    ∏ i ∈ Finset.Icc 1 d, ((1 + (quadOffset r i : ℝ)) / (quadOffset r i : ℝ)) ≤
      ((r : ℝ) + 1) * Real.exp 2 := by
  have hsplit : Finset.Icc 1 d = Finset.Icc 1 r ∪ Finset.Ioc r d := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Ioc r d) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hleft : ∏ i ∈ Finset.Icc 1 r, ((1 + (quadOffset r i : ℝ)) / (quadOffset r i : ℝ)) =
      (r : ℝ) + 1 := by
    have hcongr : ∏ i ∈ Finset.Icc 1 r, ((1 + (quadOffset r i : ℝ)) / (quadOffset r i : ℝ)) =
        ∏ i ∈ Finset.Icc 1 r, (((i + 1 : ℕ) : ℝ) / (i : ℝ)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hir : i ≤ r := (Finset.mem_Icc.mp hi).2
      simp [quadOffset, hir, add_comm]
    rw [hcongr]
    clear hcongr hsplit hdisj hrd
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr'
      · norm_num
      · rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp), ih hr']
        have hr0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
  have hright : ∏ i ∈ Finset.Ioc r d, ((1 + (quadOffset r i : ℝ)) / (quadOffset r i : ℝ)) ≤
      Real.exp 2 := by
    have hterm : ∀ i ∈ Finset.Ioc r d,
        (1 + (quadOffset r i : ℝ)) / (quadOffset r i : ℝ) ≤
          Real.exp (2 * (r : ℝ) / (i : ℝ) ^ 2) := fun i hi => by
      have hir : r < i := (Finset.mem_Ioc.mp hi).1
      have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have hipos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
      have hq : quadOffset r i = i ^ 2 / r := by simp [quadOffset, show ¬i ≤ r by omega]
      have hq_ge : (i : ℝ) ^ 2 / (2 * (r : ℝ)) ≤ (quadOffset r i : ℝ) := by
        rw [hq, div_le_iff₀ (by positivity)]
        have hnat : i ^ 2 ≤ 2 * (i ^ 2 / r) * r := by
          have hdiv := Nat.div_add_mod (i ^ 2) r
          have hmod : i ^ 2 % r < r := Nat.mod_lt _ (by omega)
          have hq1 : 1 ≤ i ^ 2 / r := by rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
          nlinarith
        exact_mod_cast hnat.trans_eq (by ring)
      have hq_pos : (0 : ℝ) < quadOffset r i := lt_of_lt_of_le (by positivity) hq_ge
      have h1 : (1 + (quadOffset r i : ℝ)) / (quadOffset r i : ℝ) =
          1 + 1 / (quadOffset r i : ℝ) := by field_simp; ring
      rw [h1]
      have h2 : 1 / (quadOffset r i : ℝ) ≤ 2 * (r : ℝ) / (i : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ hq_pos (by positivity)]
        have := (div_le_iff₀ (by positivity)).mp hq_ge
        linarith
      linarith [Real.add_one_le_exp (2 * (r : ℝ) / (i : ℝ) ^ 2)]
    have hprod_le : ∏ i ∈ Finset.Ioc r d, ((1 + (quadOffset r i : ℝ)) / (quadOffset r i : ℝ)) ≤
        ∏ i ∈ Finset.Ioc r d, Real.exp (2 * (r : ℝ) / (i : ℝ) ^ 2) := by
      gcongr with i hi
      exact hterm i hi
    refine hprod_le.trans ?_
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsum : ∑ i ∈ Finset.Ioc r d, 2 * (r : ℝ) / (i : ℝ) ^ 2 =
        2 * (r : ℝ) * ∑ i ∈ Finset.Ioc r d, (1 : ℝ) / (i : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    have hle := sum_inv_sq_Ioc_le (b := d) hr
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    calc 2 * (r : ℝ) * ∑ i ∈ Finset.Ioc r d, (1 : ℝ) / (i : ℝ) ^ 2
        ≤ 2 * (r : ℝ) * (1 / (r : ℝ)) := by gcongr
      _ = 2 := by field_simp
  rw [hleft]
  exact mul_le_mul_of_nonneg_left hright (by positivity)

/-- Bound on `L j` for `1 ≤ j ≤ r`. -/
private theorem lagrange_bound_small {r d j : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    ∏ i ∈ (Finset.range (d + 1)).erase j,
        ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|) ≤
      ((r.choose j : ℕ) : ℝ) * (((r : ℝ) + 1) * ((r : ℝ) + 2) * Real.exp 1 * 4 ^ (r + 1)) := by
  have hsplit : (Finset.range (d + 1)).erase j =
      (Finset.range (r + 1)).erase j ∪ Finset.Ioc r d := by
    ext x; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint ((Finset.range (r + 1)).erase j) (Finset.Ioc r d) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hqj : quadOffset r j = j := by simp [quadOffset, hjr]
  have hleft : ∏ i ∈ (Finset.range (r + 1)).erase j,
      ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|) ≤
      ((r.choose j : ℕ) : ℝ) * ((r : ℝ) + 1) := by
    have hcongr : ∀ i ∈ (Finset.range (r + 1)).erase j,
        (1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| =
          (((i + 1 : ℕ) : ℝ)) / |(j : ℝ) - (i : ℝ)| := fun i hi => by
      have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
      rw [hqj]
      simp [quadOffset, hir, add_comm]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_div_distrib]
    have hnum : ∏ i ∈ (Finset.range (r + 1)).erase j, ((i + 1 : ℕ) : ℝ) =
        ((r + 1).factorial : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      have hmem : j ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
      have hfull : ∏ i ∈ Finset.range (r + 1), ((i + 1 : ℕ) : ℝ) = ((r + 1).factorial : ℝ) := by
        clear hmem hcongr hsplit hdisj hqj hjr hj1 hrd hr
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.prod_range_succ, ih, Nat.factorial_succ (r + 1), Nat.cast_mul, mul_comm]
      rw [← Finset.mul_prod_erase (Finset.range (r + 1)) _ hmem] at hfull
      have hj10 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [eq_div_iff hj10, mul_comm, hfull]
    have hden : ∏ i ∈ (Finset.range (r + 1)).erase j, |(j : ℝ) - (i : ℝ)| =
        (j.factorial : ℝ) * ((r - j).factorial : ℝ) := by
      have hsp : (Finset.range (r + 1)).erase j = Finset.range j ∪ Finset.Ioc j r := by
        ext x; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
        omega
      have hdj : Disjoint (Finset.range j) (Finset.Ioc j r) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
      rw [hsp, Finset.prod_union hdj]
      have hl : ∏ i ∈ Finset.range j, |(j : ℝ) - (i : ℝ)| = (j.factorial : ℝ) := by
        have hbij : ∏ i ∈ Finset.range j, |(j : ℝ) - (i : ℝ)| =
            ∏ k ∈ Finset.Ioc 0 j, (k : ℝ) := by
          refine Finset.prod_bij (fun i _ => j - i) (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ h => ?_)
            (fun k hk => ?_) (fun i hi => ?_)
          · simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢; omega
          · simp only [Finset.mem_range] at hi₁ hi₂; omega
          · simp only [Finset.mem_Ioc] at hk
            exact ⟨j - k, Finset.mem_range.mpr (by omega), by omega⟩
          · simp only [Finset.mem_range] at hi
            have hij : (i : ℝ) < j := by exact_mod_cast hi
            rw [abs_of_pos (by linarith)]
            exact (Nat.cast_sub hi.le).symm
        rw [hbij, prod_Ioc_zero_eq_factorial]
      have hr' : ∏ i ∈ Finset.Ioc j r, |(j : ℝ) - (i : ℝ)| = ((r - j).factorial : ℝ) := by
        have hbij : ∏ i ∈ Finset.Ioc j r, |(j : ℝ) - (i : ℝ)| =
            ∏ k ∈ Finset.Ioc 0 (r - j), (k : ℝ) := by
          refine Finset.prod_bij (fun i _ => i - j) (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ h => ?_)
            (fun k hk => ?_) (fun i hi => ?_)
          · simp only [Finset.mem_Ioc] at hi ⊢; omega
          · simp only [Finset.mem_Ioc] at hi₁ hi₂; omega
          · simp only [Finset.mem_Ioc] at hk
            exact ⟨j + k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
          · simp only [Finset.mem_Ioc] at hi
            have hji : (j : ℝ) < i := by exact_mod_cast hi.1
            rw [abs_of_neg (by linarith), neg_sub]
            exact (Nat.cast_sub hi.1.le).symm
        rw [hbij, prod_Ioc_zero_eq_factorial]
      rw [hl, hr']
    rw [hnum, hden]
    have hch : ((r.choose j : ℕ) : ℝ) * (j.factorial : ℝ) * ((r - j).factorial : ℝ) =
        (r.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjr
    have hr1 : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hj1ge : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
    rw [hr1, div_div, div_le_iff₀ (by positivity)]
    have heq : ((r : ℝ) + 1) * (r.factorial : ℝ) =
        ((r.choose j : ℕ) : ℝ) * ((r : ℝ) + 1) *
          (1 * ((j.factorial : ℝ) * ((r - j).factorial : ℝ))) := by
      linear_combination ((r : ℝ) + 1) * hch.symm
    rw [heq]
    gcongr
  have hright : ∏ i ∈ Finset.Ioc r d,
      ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|) ≤
      ((r : ℝ) + 2) * Real.exp 1 * 4 ^ (r + 1) := by
    by_cases hd : d = r
    · subst d
      simp only [Finset.Ioc_eq_empty (lt_irrefl _), Finset.prod_empty]
      have h1 : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith
      have h2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have h3 : (1 : ℝ) ≤ 4 ^ (r + 1) := one_le_pow₀ (by norm_num)
      have h12 : (1 : ℝ) ≤ ((r : ℝ) + 2) * Real.exp 1 := by nlinarith
      nlinarith
    · have hrd1 : r + 1 ≤ d := by omega
      have hsp : Finset.Ioc r d = insert (r + 1) (Finset.Ioc (r + 1) d) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsp, Finset.prod_insert (by simp)]
      have hterm1 : (1 + (quadOffset r (r + 1) : ℝ)) /
          |(quadOffset r j : ℝ) - (quadOffset r (r + 1) : ℝ)| ≤ (r : ℝ) + 2 := by
        have hqr1 : quadOffset r (r + 1) = (r + 1) ^ 2 / r := by
          simp [quadOffset, show ¬r + 1 ≤ r by omega]
        have hlo : r + 2 ≤ quadOffset r (r + 1) := by
          rw [hqr1, Nat.le_div_iff_mul_le (by omega)]; nlinarith
        have hhi : quadOffset r (r + 1) ≤ r + 3 := by
          rw [hqr1]
          have : (r + 1) ^ 2 < (r + 4) * r := by nlinarith
          exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr this)
        have hlt_j : (j : ℝ) < (quadOffset r (r + 1) : ℝ) := by exact_mod_cast (by omega : j < _)
        rw [hqj, abs_of_neg (by linarith), neg_sub]
        have hden : (2 : ℝ) ≤ (quadOffset r (r + 1) : ℝ) - (j : ℝ) := by
          have h2le : 2 + j ≤ quadOffset r (r + 1) := by omega
          have h2R : (2 : ℝ) + (j : ℝ) ≤ (quadOffset r (r + 1) : ℝ) := by exact_mod_cast h2le
          linarith
        rw [div_le_iff₀ (by linarith)]
        have hhiR : (quadOffset r (r + 1) : ℝ) ≤ (r : ℝ) + 3 := by exact_mod_cast hhi
        nlinarith [show (1 : ℝ) ≤ r by exact_mod_cast hr]
      have hrest : ∏ i ∈ Finset.Ioc (r + 1) d,
          ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|) ≤
          Real.exp 1 * 4 ^ (r + 1) := by
        have hfactor : ∀ i ∈ Finset.Ioc (r + 1) d,
            (1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| ≤
              Real.exp ((r : ℝ) / (i : ℝ) ^ 2) *
                ((i : ℝ) ^ 2 / ((i : ℝ) ^ 2 - ((r + 1 : ℕ) : ℝ) ^ 2)) := fun i hi => by
          have hi2 : r + 1 < i := (Finset.mem_Ioc.mp hi).1
          have hqi : quadOffset r i = i ^ 2 / r := by simp [quadOffset, show ¬i ≤ r by omega]
          have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
          have hqi_le : (quadOffset r i : ℝ) ≤ (i : ℝ) ^ 2 / (r : ℝ) := by
            rw [hqi, le_div_iff₀ hrpos]
            exact_mod_cast Nat.div_mul_le_self (i ^ 2) r
          have hqi_gt : (i : ℝ) ^ 2 / (r : ℝ) - 1 < (quadOffset r i : ℝ) := by
            rw [hqi, sub_lt_iff_lt_add, div_lt_iff₀ hrpos]
            have hnat : i ^ 2 < (i ^ 2 / r + 1) * r := by
              have := Nat.div_add_mod (i ^ 2) r
              have := Nat.mod_lt (i ^ 2) (by omega : 0 < r)
              nlinarith
            exact_mod_cast hnat
          have hj_lt : (quadOffset r j : ℝ) < (quadOffset r i : ℝ) := by
            exact_mod_cast quadOffset_strictMono hr (by omega : j < i)
          rw [abs_of_neg (by linarith), neg_sub, hqj]
          have hden_ge : ((i : ℝ) ^ 2 - ((r + 1 : ℕ) : ℝ) ^ 2) / (r : ℝ) ≤
              (quadOffset r i : ℝ) - (j : ℝ) := by
            have hjR : (j : ℝ) ≤ r := by exact_mod_cast hjr
            rw [div_le_iff₀ hrpos]
            have hgt := sub_lt_iff_lt_add.mp hqi_gt
            have hmul : (i : ℝ) ^ 2 < ((quadOffset r i : ℝ) + 1) * (r : ℝ) :=
              (div_lt_iff₀ hrpos).mp hgt
            push_cast
            nlinarith
          have hden_pos : 0 < ((i : ℝ) ^ 2 - ((r + 1 : ℕ) : ℝ) ^ 2) / (r : ℝ) := by
            apply div_pos _ hrpos
            have : ((r + 1 : ℕ) : ℝ) < i := by exact_mod_cast hi2
            nlinarith
          have hnum_le : 1 + (quadOffset r i : ℝ) ≤
              ((i : ℝ) ^ 2 / (r : ℝ)) * Real.exp ((r : ℝ) / (i : ℝ) ^ 2) := by
            have h1 : 1 + (quadOffset r i : ℝ) ≤
                ((i : ℝ) ^ 2 / (r : ℝ)) * (1 + (r : ℝ) / (i : ℝ) ^ 2) := by
              have : ((i : ℝ) ^ 2 / (r : ℝ)) * (1 + (r : ℝ) / (i : ℝ) ^ 2) =
                  (i : ℝ) ^ 2 / (r : ℝ) + 1 := by
                have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
                field_simp
              linarith
            exact h1.trans (mul_le_mul_of_nonneg_left
              (by simpa only [add_comm] using Real.add_one_le_exp ((r : ℝ) / (i : ℝ) ^ 2))
              (by positivity))
          calc (1 + (quadOffset r i : ℝ)) / ((quadOffset r i : ℝ) - (j : ℝ))
              ≤ (((i : ℝ) ^ 2 / (r : ℝ)) * Real.exp ((r : ℝ) / (i : ℝ) ^ 2)) /
                  (((i : ℝ) ^ 2 - ((r + 1 : ℕ) : ℝ) ^ 2) / (r : ℝ)) :=
                div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
            _ = Real.exp ((r : ℝ) / (i : ℝ) ^ 2) *
                  ((i : ℝ) ^ 2 / ((i : ℝ) ^ 2 - ((r + 1 : ℕ) : ℝ) ^ 2)) := by
                field_simp
        have hprod_le : ∏ i ∈ Finset.Ioc (r + 1) d,
              ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|) ≤
            ∏ i ∈ Finset.Ioc (r + 1) d, (Real.exp ((r : ℝ) / (i : ℝ) ^ 2) *
              ((i : ℝ) ^ 2 / ((i : ℝ) ^ 2 - ((r + 1 : ℕ) : ℝ) ^ 2))) := by
          gcongr with i hi
          exact hfactor i hi
        refine hprod_le.trans ?_
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        have hexp : Real.exp (∑ i ∈ Finset.Ioc (r + 1) d, (r : ℝ) / (i : ℝ) ^ 2) ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          have hsum : ∑ i ∈ Finset.Ioc (r + 1) d, (r : ℝ) / (i : ℝ) ^ 2 =
              (r : ℝ) * ∑ i ∈ Finset.Ioc (r + 1) d, (1 : ℝ) / (i : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [hsum]
          have hle := sum_inv_sq_Ioc_le (a := r + 1) (b := d) (by omega)
          calc (r : ℝ) * ∑ i ∈ Finset.Ioc (r + 1) d, (1 : ℝ) / (i : ℝ) ^ 2
              ≤ (r : ℝ) * (1 / ((r + 1 : ℕ) : ℝ)) := by gcongr
            _ ≤ 1 := by
                rw [mul_one_div, div_le_one (by positivity)]
                push_cast; linarith
        refine mul_le_mul hexp (prod_sq_div_sq_sub_le_four_pow hrd1) ?_ (by positivity)
        refine Finset.prod_nonneg fun i hi => ?_
        have hir1 : ((r + 1 : ℕ) : ℝ) < i := by exact_mod_cast (Finset.mem_Ioc.mp hi).1
        exact div_nonneg (sq_nonneg _) (by nlinarith)
      calc (1 + (quadOffset r (r + 1) : ℝ)) /
              |(quadOffset r j : ℝ) - (quadOffset r (r + 1) : ℝ)| *
            ∏ i ∈ Finset.Ioc (r + 1) d,
              ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|)
          ≤ ((r : ℝ) + 2) * (Real.exp 1 * 4 ^ (r + 1)) :=
            mul_le_mul hterm1 hrest (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
        _ = ((r : ℝ) + 2) * Real.exp 1 * 4 ^ (r + 1) := by ring
  calc (∏ i ∈ (Finset.range (r + 1)).erase j,
          ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|)) *
        (∏ i ∈ Finset.Ioc r d,
          ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|))
      ≤ (((r.choose j : ℕ) : ℝ) * ((r : ℝ) + 1)) *
          (((r : ℝ) + 2) * Real.exp 1 * 4 ^ (r + 1)) :=
        mul_le_mul hleft hright (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    _ = ((r.choose j : ℕ) : ℝ) *
          (((r : ℝ) + 1) * ((r : ℝ) + 2) * Real.exp 1 * 4 ^ (r + 1)) := by ring

/-- Part A of `lagrange_bound_large`: ratio product over `1 ≤ i ≤ r`. -/
private theorem lagrange_bound_large_partA {r j : ℕ} (hr : 1 ≤ r) (hrj : r < j) :
    ∏ i ∈ Finset.Icc 1 r,
      ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| *
        (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2)) ≤
      ((r : ℝ) + 1) * (2 * Real.exp 1) ^ (2 * r) := by
  have hqj : quadOffset r j = j ^ 2 / r := by simp [quadOffset, show ¬j ≤ r by omega]
  have hrfac : ∏ i ∈ Finset.Icc 1 r, (i : ℝ) = (r.factorial : ℝ) := by
    have : Finset.Icc 1 r = Finset.Ioc 0 r := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [this, prod_Ioc_zero_eq_factorial]
  have hrfac1 : ∏ i ∈ Finset.Icc 1 r, (1 + (i : ℝ)) = ((r + 1).factorial : ℝ) := by
    have hbij : ∏ i ∈ Finset.Icc 1 r, (1 + (i : ℝ)) =
        ∏ k ∈ Finset.Ioc 1 (r + 1), (k : ℝ) := by
      refine Finset.prod_bij (fun i _ => i + 1) (fun i hi => ?_) (fun _ _ _ _ h => by omega)
        (fun k hk => ?_) (fun i _ => by push_cast; ring)
      · simp only [Finset.mem_Icc, Finset.mem_Ioc] at hi ⊢; omega
      · simp only [Finset.mem_Ioc] at hk
        exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    rw [hbij]
    have hsplit : Finset.Ioc 0 (r + 1) = insert 1 (Finset.Ioc 1 (r + 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hfull := prod_Ioc_zero_eq_factorial (r + 1)
    rw [hsplit, Finset.prod_insert (by simp), Nat.cast_one, one_mul] at hfull
    exact hfull
  by_cases h2r : 2 * r ≤ j
  · have hterm : ∀ i ∈ Finset.Icc 1 r,
        (1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| *
          (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2) ≤
        (1 + (i : ℝ)) * (2 * (r : ℝ)) / (i : ℝ) ^ 2 := fun i hi => by
      have hir : i ≤ r := (Finset.mem_Icc.mp hi).2
      have hqi : quadOffset r i = i := by simp [quadOffset, hir]
      have hij : (i : ℝ) < j := by exact_mod_cast (by omega : i < j)
      have hqj_gt : (quadOffset r i : ℝ) < (quadOffset r j : ℝ) := by
        exact_mod_cast quadOffset_strictMono hr (by omega : i < j)
      rw [abs_of_pos (by linarith), abs_of_pos (by nlinarith), hqi]
      have hden : (j : ℝ) ^ 2 / (2 * (r : ℝ)) ≤ (quadOffset r j : ℝ) - (i : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hnat : j ^ 2 ≤ 2 * (j ^ 2 / r - i) * r := by
          have hdiv := Nat.div_add_mod (j ^ 2) r
          have hmod := Nat.mod_lt (j ^ 2) (by omega : 0 < r)
          have hj2 : 2 * r * r + 2 * r ≤ j ^ 2 := by nlinarith
          have hi_le : i ≤ j ^ 2 / r := by
            rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
          have hsub : (j ^ 2 / r - i) * r = (j ^ 2 / r) * r - i * r := Nat.sub_mul _ _ _
          have hmul : (j ^ 2 / r) * r = r * (j ^ 2 / r) := mul_comm _ _
          have hle_mul : i * r ≤ (j ^ 2 / r) * r := Nat.mul_le_mul_right r hi_le
          have h2rr : 2 * r * r = 2 * (r * r) := by ring
          have h2 : j ^ 2 ≤ (j ^ 2 / r) * r + r := by linarith
          have h3 : i * r ≤ r * r := Nat.mul_le_mul_right r hir
          have h4 : 2 * (j ^ 2 / r - i) * r = 2 * ((j ^ 2 / r) * r - i * r) := by
            rw [mul_assoc, hsub]
          omega
        have hsub : ((j ^ 2 / r - i : ℕ) : ℝ) = (quadOffset r j : ℝ) - (i : ℝ) := by
          rw [hqj, Nat.cast_sub (by rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith)]
        rw [← hsub]
        exact_mod_cast hnat.trans_eq (by ring)
      have hfrac : ((j : ℝ) ^ 2 - (i : ℝ) ^ 2) / ((quadOffset r j : ℝ) - (i : ℝ)) ≤
          2 * (r : ℝ) := by
        rw [hqi] at hqj_gt
        rw [div_le_iff₀ (by linarith)]
        have := (div_le_iff₀ (by positivity)).mp hden
        nlinarith [sq_nonneg (i : ℝ)]
      calc (1 + (i : ℝ)) / ((quadOffset r j : ℝ) - (i : ℝ)) *
            (((j : ℝ) ^ 2 - (i : ℝ) ^ 2) / (i : ℝ) ^ 2)
          = ((1 + (i : ℝ)) / (i : ℝ) ^ 2) *
              (((j : ℝ) ^ 2 - (i : ℝ) ^ 2) / ((quadOffset r j : ℝ) - (i : ℝ))) := by ring
        _ ≤ ((1 + (i : ℝ)) / (i : ℝ) ^ 2) * (2 * (r : ℝ)) := by gcongr
        _ = (1 + (i : ℝ)) * (2 * (r : ℝ)) / (i : ℝ) ^ 2 := by ring
    have hprod_le : ∏ i ∈ Finset.Icc 1 r,
          ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| *
            (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2)) ≤
        ∏ i ∈ Finset.Icc 1 r, ((1 + (i : ℝ)) * (2 * (r : ℝ)) / (i : ℝ) ^ 2) := by
      gcongr with i hi
      exact hterm i hi
    refine hprod_le.trans ?_
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hrfac1, Finset.prod_const,
      Nat.card_Icc, show r + 1 - 1 = r by omega, Finset.prod_pow, hrfac]
    have hr1 : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hr1]
    have hrf0 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsimp : ((r : ℝ) + 1) * (r.factorial : ℝ) * (2 * (r : ℝ)) ^ r /
        (r.factorial : ℝ) ^ 2 =
        ((r : ℝ) + 1) * (2 ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ))) := by
      rw [mul_pow]; field_simp
    rw [hsimp]
    have hexp := pow_self_div_factorial_le_exp r
    have h2exp : 2 ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) ≤ (2 * Real.exp 1) ^ (2 * r) := by
      have h1 : 2 ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) ≤ (2 * Real.exp 1) ^ r := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_one]
        gcongr
      have hge : (1 : ℝ) ≤ 2 * Real.exp 1 := by
        have := Real.one_le_exp zero_le_one; linarith
      exact h1.trans (pow_le_pow_right₀ hge (by omega))
    gcongr
  · push Not at h2r
    have hprod1 : ∏ i ∈ Finset.Icc 1 r,
        ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|) ≤ 1 := by
      have hqj_ge : r + 2 ≤ quadOffset r j := by
        have h1 : r + 1 ≤ j := by omega
        have h2 : quadOffset r (r + 1) ≤ quadOffset r j :=
          (quadOffset_strictMono hr).monotone h1
        have h3 : r + 2 ≤ quadOffset r (r + 1) := by
          simp only [quadOffset, show ¬r + 1 ≤ r by omega, ↓reduceIte]
          rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
        omega
      have hle : ∀ i ∈ Finset.Icc 1 r,
          (1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| ≤
            (1 + (i : ℝ)) / ((r : ℝ) + 2 - (i : ℝ)) := fun i hi => by
        have hir : i ≤ r := (Finset.mem_Icc.mp hi).2
        have hirR : (i : ℝ) ≤ r := by exact_mod_cast hir
        have hqi : quadOffset r i = i := by simp [quadOffset, hir]
        have hqj_gt : (quadOffset r i : ℝ) < (quadOffset r j : ℝ) := by
          exact_mod_cast quadOffset_strictMono hr (by omega : i < j)
        rw [abs_of_pos (by linarith), hqi]
        have hqjR : (r : ℝ) + 2 ≤ (quadOffset r j : ℝ) := by exact_mod_cast hqj_ge
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      have hprod_le : ∏ i ∈ Finset.Icc 1 r,
            ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|) ≤
          ∏ i ∈ Finset.Icc 1 r, ((1 + (i : ℝ)) / ((r : ℝ) + 2 - (i : ℝ))) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i hi => hle i hi)
      refine hprod_le.trans ?_
      rw [Finset.prod_div_distrib, hrfac1]
      have hden : ∏ i ∈ Finset.Icc 1 r, ((r : ℝ) + 2 - (i : ℝ)) = ((r + 1).factorial : ℝ) := by
        have hbij : ∏ i ∈ Finset.Icc 1 r, ((r : ℝ) + 2 - (i : ℝ)) =
            ∏ k ∈ Finset.Ioc 1 (r + 1), (k : ℝ) := by
          refine Finset.prod_bij (fun i _ => r + 2 - i) (fun i hi => ?_)
            (fun i₁ hi₁ i₂ hi₂ h => ?_) (fun k hk => ?_) (fun i hi => ?_)
          · simp only [Finset.mem_Icc, Finset.mem_Ioc] at hi ⊢; omega
          · simp only [Finset.mem_Icc] at hi₁ hi₂; omega
          · simp only [Finset.mem_Ioc] at hk
            exact ⟨r + 2 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · simp only [Finset.mem_Icc] at hi
            have := Nat.cast_sub (R := ℝ) (show i ≤ r + 2 by omega)
            push_cast at this; linarith
        rw [hbij]
        have h1 : ∏ i ∈ Finset.Icc 1 r, (1 + (i : ℝ)) =
            ∏ k ∈ Finset.Ioc 1 (r + 1), (k : ℝ) := by
          refine Finset.prod_bij (fun i _ => i + 1) (fun i hi => ?_) (fun _ _ _ _ h => by omega)
            (fun k hk => ?_) (fun i _ => by push_cast; ring)
          · simp only [Finset.mem_Icc, Finset.mem_Ioc] at hi ⊢; omega
          · simp only [Finset.mem_Ioc] at hk
            exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        rw [← h1, hrfac1]
      rw [hden, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    have hprod2 : ∏ i ∈ Finset.Icc 1 r, (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2) ≤
        (2 * Real.exp 1) ^ (2 * r) := by
      have hle : ∀ i ∈ Finset.Icc 1 r,
          |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2 ≤ (2 * (r : ℝ)) ^ 2 / (i : ℝ) ^ 2 :=
        fun i hi => by
          have hir : i ≤ r := (Finset.mem_Icc.mp hi).2
          have hij : (i : ℝ) < j := by exact_mod_cast (by omega : i < j)
          have hj2r : (j : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast h2r.le
          rw [abs_of_pos (by nlinarith)]
          gcongr
          nlinarith
      have hprod_le : ∏ i ∈ Finset.Icc 1 r, (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2) ≤
          ∏ i ∈ Finset.Icc 1 r, ((2 * (r : ℝ)) ^ 2 / (i : ℝ) ^ 2) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i hi => hle i hi)
      refine hprod_le.trans ?_
      rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc,
        show r + 1 - 1 = r by omega, Finset.prod_pow, hrfac, ← pow_mul, mul_comm 2 r,
        show ((2 * (r : ℝ)) ^ (r * 2)) / (r.factorial : ℝ) ^ 2 =
          ((2 * (r : ℝ)) ^ r / (r.factorial : ℝ)) ^ 2 by rw [div_pow, ← pow_mul]]
      have h1 : (2 * (r : ℝ)) ^ r / (r.factorial : ℝ) ≤ (2 * Real.exp 1) ^ r := by
        rw [mul_pow, mul_pow, mul_div_assoc, ← Real.exp_nat_mul, mul_one]
        exact mul_le_mul_of_nonneg_left (pow_self_div_factorial_le_exp r) (by positivity)
      calc ((2 * (r : ℝ)) ^ r / (r.factorial : ℝ)) ^ 2
          ≤ ((2 * Real.exp 1) ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = (2 * Real.exp 1) ^ (r * 2) := by rw [← pow_mul]
    rw [Finset.prod_mul_distrib]
    have h1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
    calc (∏ i ∈ Finset.Icc 1 r,
            ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|)) *
          (∏ i ∈ Finset.Icc 1 r, (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2))
        ≤ 1 * (2 * Real.exp 1) ^ (2 * r) :=
          mul_le_mul hprod1 hprod2 (Finset.prod_nonneg fun _ _ => by positivity) zero_le_one
      _ ≤ ((r : ℝ) + 1) * (2 * Real.exp 1) ^ (2 * r) := by gcongr

/-- Single rounding-error factor bound for `r < i, r < j, i ≠ j`. -/
private theorem lagrange_bound_large_partB_factor {r i j : ℕ} (hr : 1 ≤ r) (hir : r < i)
    (hrj : r < j) (hij : i ≠ j) :
    (1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| *
      (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2) ≤
      Real.exp ((r : ℝ) / (i : ℝ) ^ 2) *
        Real.exp (2 * ((r : ℝ) / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2|)) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hqi : quadOffset r i = i ^ 2 / r := by simp [quadOffset, show ¬i ≤ r by omega]
  have hqj : quadOffset r j = j ^ 2 / r := by simp [quadOffset, show ¬j ≤ r by omega]
  have hqi_le : (quadOffset r i : ℝ) ≤ (i : ℝ) ^ 2 / (r : ℝ) := by
    rw [hqi, le_div_iff₀ hrpos]; exact_mod_cast Nat.div_mul_le_self (i ^ 2) r
  have hqi_gt : (i : ℝ) ^ 2 / (r : ℝ) - 1 < (quadOffset r i : ℝ) := by
    rw [hqi, sub_lt_iff_lt_add, div_lt_iff₀ hrpos]
    have : i ^ 2 < (i ^ 2 / r + 1) * r := by
      have := Nat.div_add_mod (i ^ 2) r
      have := Nat.mod_lt (i ^ 2) (by omega : 0 < r); nlinarith
    exact_mod_cast this
  have hqj_le : (quadOffset r j : ℝ) ≤ (j : ℝ) ^ 2 / (r : ℝ) := by
    rw [hqj, le_div_iff₀ hrpos]; exact_mod_cast Nat.div_mul_le_self (j ^ 2) r
  have hqj_gt : (j : ℝ) ^ 2 / (r : ℝ) - 1 < (quadOffset r j : ℝ) := by
    rw [hqj, sub_lt_iff_lt_add, div_lt_iff₀ hrpos]
    have : j ^ 2 < (j ^ 2 / r + 1) * r := by
      have := Nat.div_add_mod (j ^ 2) r
      have := Nat.mod_lt (j ^ 2) (by omega : 0 < r); nlinarith
    exact_mod_cast this
  have hnum : (1 + (quadOffset r i : ℝ)) / ((i : ℝ) ^ 2 / (r : ℝ)) ≤
      Real.exp ((r : ℝ) / (i : ℝ) ^ 2) := by
    have hipos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    have h1 : (1 + (quadOffset r i : ℝ)) / ((i : ℝ) ^ 2 / (r : ℝ)) ≤
        1 + (r : ℝ) / (i : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hi0 : (i : ℝ) ≠ 0 := hipos.ne'
      have : (1 + (r : ℝ) / (i : ℝ) ^ 2) * ((i : ℝ) ^ 2 / (r : ℝ)) =
          (i : ℝ) ^ 2 / (r : ℝ) + 1 := by field_simp
      linarith
    exact h1.trans (by simpa only [add_comm] using Real.add_one_le_exp ((r : ℝ) / (i : ℝ) ^ 2))
  set u := (r : ℝ) / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2|
  have habs_ge : (2 * (r : ℝ) + 2) ≤ |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| := by
    by_cases hlt : j < i
    · have hltR : (j : ℝ) < i := by exact_mod_cast hlt
      rw [abs_of_neg (by nlinarith), neg_sub]
      have h1 : (1 : ℝ) ≤ (i : ℝ) - (j : ℝ) := by
        have hnat : (1 : ℝ) ≤ ((i - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i - j)
        rwa [Nat.cast_sub hlt.le] at hnat
      have h2 : 2 * (r : ℝ) + 2 ≤ (i : ℝ) + (j : ℝ) := by
        exact_mod_cast (by omega : 2 * r + 2 ≤ i + j)
      nlinarith
    · have hgt : i < j := by omega
      have hgtR : (i : ℝ) < j := by exact_mod_cast hgt
      rw [abs_of_pos (by nlinarith)]
      have h1 : (1 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
        have hnat : (1 : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - i)
        rwa [Nat.cast_sub hgt.le] at hnat
      have h2 : 2 * (r : ℝ) + 2 ≤ (j : ℝ) + (i : ℝ) := by
        exact_mod_cast (by omega : 2 * r + 2 ≤ j + i)
      nlinarith
  have habs_pos : 0 < |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| := lt_of_lt_of_le (by positivity) habs_ge
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 2 := by rw [div_le_iff₀ habs_pos]; linarith
  have hgap : (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (r : ℝ)) * (1 - u) ≤
      |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| := by
    have hlhs : (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (r : ℝ)) * (1 - u) =
        |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (r : ℝ) - 1 := by
      simp only [u]; field_simp
    rw [hlhs]
    by_cases hlt : j < i
    · have hq_lt : (quadOffset r j : ℝ) < (quadOffset r i : ℝ) := by
        exact_mod_cast quadOffset_strictMono hr hlt
      have hltR : (j : ℝ) < i := by exact_mod_cast hlt
      rw [abs_of_neg (by nlinarith), abs_of_neg (by linarith)]
      have hdiv_sub : -((j : ℝ) ^ 2 - (i : ℝ) ^ 2) / (r : ℝ) =
          (i : ℝ) ^ 2 / (r : ℝ) - (j : ℝ) ^ 2 / (r : ℝ) := by ring
      linarith
    · have hgt : i < j := by omega
      have hq_gt : (quadOffset r i : ℝ) < (quadOffset r j : ℝ) := by
        exact_mod_cast quadOffset_strictMono hr hgt
      have hgtR : (i : ℝ) < j := by exact_mod_cast hgt
      rw [abs_of_pos (by nlinarith), abs_of_pos (by linarith)]
      have hdiv_sub : ((j : ℝ) ^ 2 - (i : ℝ) ^ 2) / (r : ℝ) =
          (j : ℝ) ^ 2 / (r : ℝ) - (i : ℝ) ^ 2 / (r : ℝ) := by ring
      linarith
  have hpos_lhs : 0 < (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (r : ℝ)) * (1 - u) :=
    mul_pos (div_pos habs_pos hrpos) (by linarith)
  have hden_ratio : (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (r : ℝ)) /
      |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| ≤ Real.exp (2 * u) := by
    calc (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (r : ℝ)) /
          |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|
        ≤ (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (r : ℝ)) /
            ((|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (r : ℝ)) * (1 - u)) :=
          div_le_div_of_nonneg_left (by positivity) hpos_lhs hgap
      _ = (1 - u)⁻¹ := by
          have hne : |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (r : ℝ) ≠ 0 := (div_pos habs_pos hrpos).ne'
          field_simp
      _ ≤ Real.exp (2 * u) := inv_one_sub_le_exp_two_mul hu0 hu1
  have heq : (1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| *
        (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2) =
      ((1 + (quadOffset r i : ℝ)) / ((i : ℝ) ^ 2 / (r : ℝ))) *
        ((|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (r : ℝ)) /
          |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|) := by
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [heq]
  exact mul_le_mul hnum hden_ratio (by positivity) (by positivity)

/-- Part B of `lagrange_bound_large`: rounding-error product over `r < i ≤ d, i ≠ j`. -/
private theorem lagrange_bound_large_partB {r d j : ℕ} (hr : 1 ≤ r) (hrj : r < j) :
    ∏ i ∈ (Finset.Ioc r d).erase j,
      ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| *
        (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2)) ≤
      Real.exp (4 * (r : ℝ) + 11) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hprod_le : ∏ i ∈ (Finset.Ioc r d).erase j,
        ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| *
          (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2)) ≤
      ∏ i ∈ (Finset.Ioc r d).erase j,
        (Real.exp ((r : ℝ) / (i : ℝ) ^ 2) *
          Real.exp (2 * ((r : ℝ) / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2|))) :=
    Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi =>
      lagrange_bound_large_partB_factor hr (Finset.mem_Ioc.mp (Finset.mem_erase.mp hi).2).1
        hrj (Finset.mem_erase.mp hi).1
  refine hprod_le.trans ?_
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsum1 : ∑ i ∈ (Finset.Ioc r d).erase j, (r : ℝ) / (i : ℝ) ^ 2 ≤ 1 := by
    calc ∑ i ∈ (Finset.Ioc r d).erase j, (r : ℝ) / (i : ℝ) ^ 2
        ≤ ∑ i ∈ Finset.Ioc r d, (r : ℝ) / (i : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
      _ = (r : ℝ) * ∑ i ∈ Finset.Ioc r d, (1 : ℝ) / (i : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (r : ℝ) * (1 / (r : ℝ)) := by gcongr; exact sum_inv_sq_Ioc_le hr
      _ = 1 := by field_simp
  have hsum2 : ∑ i ∈ (Finset.Ioc r d).erase j,
      (r : ℝ) / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| ≤ 2 * (r : ℝ) + 5 := by
    have hsub : (Finset.Ioc r d).erase j ⊆
        (Finset.Ico 1 j ∪ Finset.Ioc j (2 * j)) ∪ Finset.Ioc (2 * j) d := by
      intro i hi
      simp only [Finset.mem_erase, Finset.mem_Ioc, Finset.mem_union, Finset.mem_Ico] at hi ⊢
      omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    have hdisjA : Disjoint (Finset.Ico 1 j ∪ Finset.Ioc j (2 * j)) (Finset.Ioc (2 * j) d) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc] at h1 h2; omega
    have hdisjB : Disjoint (Finset.Ico 1 j) (Finset.Ioc j (2 * j)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [Finset.mem_Ico, Finset.mem_Ioc] at h1 h2; omega
    rw [Finset.sum_union hdisjA, Finset.sum_union hdisjB]
    have hnearL : ∑ i ∈ Finset.Ico 1 j, (r : ℝ) / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| ≤
        ((r : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Icc 1 j, (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]
      have hstep1 : ∑ i ∈ Finset.Ico 1 j, (r : ℝ) / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| ≤
          ∑ i ∈ Finset.Ico 1 j, ((r : ℝ) / (j : ℝ)) * ((1 : ℝ) / ((j - i : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : i < j := (Finset.mem_Ico.mp hi).2
        have hijR : (i : ℝ) < j := by exact_mod_cast hij
        rw [abs_of_pos (by nlinarith), Nat.cast_sub hij.le]
        have h1 : (j : ℝ) * ((j : ℝ) - (i : ℝ)) ≤ (j : ℝ) ^ 2 - (i : ℝ) ^ 2 := by
          have : (j : ℝ) ^ 2 - (i : ℝ) ^ 2 = ((j : ℝ) + (i : ℝ)) * ((j : ℝ) - (i : ℝ)) := by ring
          rw [this]; nlinarith
        calc (r : ℝ) / ((j : ℝ) ^ 2 - (i : ℝ) ^ 2)
            ≤ (r : ℝ) / ((j : ℝ) * ((j : ℝ) - (i : ℝ))) :=
              div_le_div_of_nonneg_left hrpos.le (mul_pos hjpos (by linarith)) h1
          _ = ((r : ℝ) / (j : ℝ)) * (1 / ((j : ℝ) - (i : ℝ))) := by field_simp
      refine hstep1.trans ?_
      have hbij : ∑ i ∈ Finset.Ico 1 j, ((r : ℝ) / (j : ℝ)) * ((1 : ℝ) / ((j - i : ℕ) : ℝ)) =
          ∑ k ∈ Finset.Ico 1 j, ((r : ℝ) / (j : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
        refine Finset.sum_bij (fun i _ => j - i) (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ h => ?_)
          (fun k hk => ?_) (fun _ _ => rfl)
        · simp only [Finset.mem_Ico] at hi ⊢; omega
        · simp only [Finset.mem_Ico] at hi₁ hi₂; omega
        · simp only [Finset.mem_Ico] at hk
          exact ⟨j - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => by simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢; omega)
        fun _ _ _ => by positivity
    have hnearR : ∑ i ∈ Finset.Ioc j (2 * j), (r : ℝ) / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| ≤
        ((r : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Icc 1 j, (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]
      have hstep1 : ∑ i ∈ Finset.Ioc j (2 * j), (r : ℝ) / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| ≤
          ∑ i ∈ Finset.Ioc j (2 * j), ((r : ℝ) / (j : ℝ)) * ((1 : ℝ) / ((i - j : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hji : j < i := (Finset.mem_Ioc.mp hi).1
        have hjiR : (j : ℝ) < i := by exact_mod_cast hji
        rw [abs_of_neg (by nlinarith), neg_sub, Nat.cast_sub hji.le]
        have h1 : (j : ℝ) * ((i : ℝ) - (j : ℝ)) ≤ (i : ℝ) ^ 2 - (j : ℝ) ^ 2 := by
          have : (i : ℝ) ^ 2 - (j : ℝ) ^ 2 = ((i : ℝ) + (j : ℝ)) * ((i : ℝ) - (j : ℝ)) := by ring
          rw [this]; nlinarith
        calc (r : ℝ) / ((i : ℝ) ^ 2 - (j : ℝ) ^ 2)
            ≤ (r : ℝ) / ((j : ℝ) * ((i : ℝ) - (j : ℝ))) :=
              div_le_div_of_nonneg_left hrpos.le (mul_pos hjpos (by linarith)) h1
          _ = ((r : ℝ) / (j : ℝ)) * (1 / ((i : ℝ) - (j : ℝ))) := by field_simp
      refine hstep1.trans_eq ?_
      refine Finset.sum_bij (fun i _ => i - j) (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ h => ?_)
        (fun k hk => ?_) (fun _ _ => rfl)
      · simp only [Finset.mem_Ioc, Finset.mem_Icc] at hi ⊢; omega
      · simp only [Finset.mem_Ioc] at hi₁ hi₂; omega
      · simp only [Finset.mem_Icc] at hk
        exact ⟨j + k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hfar : ∑ i ∈ Finset.Ioc (2 * j) d, (r : ℝ) / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| ≤ 1 := by
      have hstep : ∑ i ∈ Finset.Ioc (2 * j) d, (r : ℝ) / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| ≤
          (4 * (r : ℝ) / 3) * ∑ i ∈ Finset.Ioc (2 * j) d, (1 : ℝ) / (i : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have h2ji : 2 * j < i := (Finset.mem_Ioc.mp hi).1
        have h2jiR : 2 * (j : ℝ) < i := by exact_mod_cast h2ji
        have hipos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
        rw [abs_of_neg (by nlinarith), neg_sub]
        have h1 : (3 / 4 : ℝ) * (i : ℝ) ^ 2 ≤ (i : ℝ) ^ 2 - (j : ℝ) ^ 2 := by nlinarith
        calc (r : ℝ) / ((i : ℝ) ^ 2 - (j : ℝ) ^ 2)
            ≤ (r : ℝ) / ((3 / 4 : ℝ) * (i : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left hrpos.le (by positivity) h1
          _ = (4 * (r : ℝ) / 3) * (1 / (i : ℝ) ^ 2) := by ring
      refine hstep.trans ?_
      have htail := sum_inv_sq_Ioc_le (a := 2 * j) (b := d) (by omega)
      calc (4 * (r : ℝ) / 3) * ∑ i ∈ Finset.Ioc (2 * j) d, (1 : ℝ) / (i : ℝ) ^ 2
          ≤ (4 * (r : ℝ) / 3) * (1 / ((2 * j : ℕ) : ℝ)) := by gcongr
        _ ≤ 1 := by
            push_cast
            rw [mul_one_div, div_le_one (by positivity)]
            have : (r : ℝ) ≤ j := by exact_mod_cast hrj.le
            linarith
    have hlog := sum_inv_Icc_le_one_add_log (show 1 ≤ j by omega)
    have hcomb := two_mul_div_mul_one_add_log_le hr hrj.le
    have hnear_sum : ((r : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Icc 1 j, (1 : ℝ) / (k : ℝ) +
        ((r : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Icc 1 j, (1 : ℝ) / (k : ℝ) ≤ 2 * (r : ℝ) + 4 := by
      have h1 : ((r : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Icc 1 j, (1 : ℝ) / (k : ℝ) +
          ((r : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Icc 1 j, (1 : ℝ) / (k : ℝ) =
          (2 * (r : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Icc 1 j, (1 : ℝ) / (k : ℝ) := by ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans hcomb
    linarith
  have hsum2' : ∑ i ∈ (Finset.Ioc r d).erase j,
      2 * ((r : ℝ) / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2|) ≤ 4 * (r : ℝ) + 10 := by
    rw [← Finset.mul_sum]; linarith
  linarith

/-- Bound on `L j` for `r < j ≤ d`. -/
private theorem lagrange_bound_large {r d j : ℕ} (hr : 1 ≤ r) (hrj : r < j) (hjd : j ≤ d) :
    ∏ i ∈ (Finset.range (d + 1)).erase j,
        ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|) ≤
      (4 * (r : ℝ) / (j : ℝ) ^ 2) * ((r : ℝ) + 1) * (2 * Real.exp 1) ^ (2 * r) *
        Real.exp (4 * (r : ℝ) + 11) := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hsp0 : (Finset.range (d + 1)).erase j = insert 0 ((Finset.Icc 1 d).erase j) := by
    ext x; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsp0, Finset.prod_insert (by simp)]
  have h0 : (1 + (quadOffset r 0 : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r 0 : ℝ)| ≤
      2 * (r : ℝ) / (j : ℝ) ^ 2 := by
    have hq0 : quadOffset r 0 = 0 := by simp [quadOffset]
    have hqj : quadOffset r j = j ^ 2 / r := by simp [quadOffset, show ¬j ≤ r by omega]
    have hqj_ge : (j : ℝ) ^ 2 / (2 * (r : ℝ)) ≤ (quadOffset r j : ℝ) := by
      rw [hqj, div_le_iff₀ (by positivity)]
      have hnat : j ^ 2 ≤ 2 * (j ^ 2 / r) * r := by
        have := Nat.div_add_mod (j ^ 2) r
        have := Nat.mod_lt (j ^ 2) (by omega : 0 < r)
        have hq1 : 1 ≤ j ^ 2 / r := by rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
        nlinarith
      exact_mod_cast hnat.trans_eq (by ring)
    have hqj_pos : (0 : ℝ) < quadOffset r j := lt_of_lt_of_le (by positivity) hqj_ge
    rw [hq0, Nat.cast_zero, add_zero, sub_zero, abs_of_pos hqj_pos,
      div_le_div_iff₀ hqj_pos (by positivity)]
    have := (div_le_iff₀ (by positivity)).mp hqj_ge
    linarith
  have hsp1 : (Finset.Icc 1 d).erase j = Finset.Icc 1 r ∪ (Finset.Ioc r d).erase j := by
    ext x; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdj1 : Disjoint (Finset.Icc 1 r) ((Finset.Ioc r d).erase j) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_Ioc] at h1 h2; omega
  have hcomp :
      ∏ i ∈ (Finset.Icc 1 d).erase j,
          ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|) =
        (∏ i ∈ (Finset.Icc 1 d).erase j, ((i : ℝ) ^ 2 / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2|)) *
        (∏ i ∈ Finset.Icc 1 r,
          ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| *
            (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2))) *
        (∏ i ∈ (Finset.Ioc r d).erase j,
          ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| *
            (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2))) := by
    rw [mul_assoc, ← Finset.prod_union hdj1, ← hsp1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_erase.mp hi).2).1
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hi0 : (i : ℝ) ^ 2 ≠ 0 := by positivity
    have hji0 : |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| ≠ 0 := by
      rw [ne_eq, abs_eq_zero, sub_eq_zero]
      intro heq
      have : (j : ℝ) = i := by nlinarith [show (0 : ℝ) ≤ i by positivity, hjpos]
      exact hij (by exact_mod_cast this.symm)
    field_simp
  rw [hcomp]
  have hquad := prod_sq_div_abs_sq_sub_le_two (show 1 ≤ j by omega) hjd
  have hPartA := lagrange_bound_large_partA hr hrj
  have hPartB := lagrange_bound_large_partB (d := d) hr hrj
  have hprod_ge : 0 ≤ (∏ i ∈ (Finset.Icc 1 d).erase j,
      ((i : ℝ) ^ 2 / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2|)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hA_ge : 0 ≤ ∏ i ∈ Finset.Icc 1 r,
      ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| *
        (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hB_ge : 0 ≤ ∏ i ∈ (Finset.Ioc r d).erase j,
      ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| *
        (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hmid :
      (∏ i ∈ (Finset.Icc 1 d).erase j, ((i : ℝ) ^ 2 / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2|)) *
      (∏ i ∈ Finset.Icc 1 r,
        ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| *
          (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2))) *
      (∏ i ∈ (Finset.Ioc r d).erase j,
        ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| *
          (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2))) ≤
      2 * (((r : ℝ) + 1) * (2 * Real.exp 1) ^ (2 * r)) * Real.exp (4 * (r : ℝ) + 11) := by
    have h12 : (∏ i ∈ (Finset.Icc 1 d).erase j, ((i : ℝ) ^ 2 / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2|)) *
        (∏ i ∈ Finset.Icc 1 r,
          ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| *
            (|(j : ℝ) ^ 2 - (i : ℝ) ^ 2| / (i : ℝ) ^ 2))) ≤
        2 * (((r : ℝ) + 1) * (2 * Real.exp 1) ^ (2 * r)) :=
      mul_le_mul hquad hPartA hA_ge (by norm_num)
    exact mul_le_mul h12 hPartB hB_ge (by positivity)
  calc (1 + (quadOffset r 0 : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r 0 : ℝ)| * _
      ≤ (2 * (r : ℝ) / (j : ℝ) ^ 2) *
          (2 * (((r : ℝ) + 1) * (2 * Real.exp 1) ^ (2 * r)) * Real.exp (4 * (r : ℝ) + 11)) :=
        mul_le_mul h0 hmid (mul_nonneg (mul_nonneg hprod_ge hA_ge) hB_ge) (by positivity)
    _ = (4 * (r : ℝ) / (j : ℝ) ^ 2) * ((r : ℝ) + 1) * (2 * Real.exp 1) ^ (2 * r) *
          Real.exp (4 * (r : ℝ) + 11) := by ring

/-- **Coppersmith–Rivlin extrapolation bound** (elementary proof via quadratic-offset Lagrange
interpolation): if `q ∈ ℝ[X]` has degree at most `d ≥ 1` and satisfies `|q(k)| ≤ B` (`B ≥ 0`) for
all integers `k = 0, …, M` with `2d ≤ M`, then for all `x ∈ [M, M + 1]`,
`|q(x)| ≤ exp 25 * B * exp (20 * d² / M)`. -/
theorem coppersmithRivlin_extrapolation {d M : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ M)
    {q : ℝ[X]} (hq : q.natDegree ≤ d) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ k : ℕ, k ≤ M → |q.eval (k : ℝ)| ≤ B) {x : ℝ} (hx1 : (M : ℝ) ≤ x)
    (hx2 : x ≤ (M : ℝ) + 1) :
    |q.eval x| ≤ Real.exp 25 * B * Real.exp (20 * (d : ℝ) ^ 2 / (M : ℝ)) := by
  classical
  let r : ℕ := (2 * d ^ 2 + M - 1) / M
  have hr1 : 1 ≤ r := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : 2 ≤ 2 * d ^ 2 := by nlinarith
    omega
  have hrd : r ≤ d := by
    have h2d' : 2 * d ^ 2 ≤ d * M := by nlinarith
    have hlt : 2 * d ^ 2 + M - 1 < (d + 1) * M := by
      rw [add_mul, one_mul]
      omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr hlt)
  have hrm : 2 * d ^ 2 ≤ r * M := by
    have hdiv : M * r + (2 * d ^ 2 + M - 1) % M = 2 * d ^ 2 + M - 1 :=
      Nat.div_add_mod (2 * d ^ 2 + M - 1) M
    have hmod := Nat.mod_lt (2 * d ^ 2 + M - 1) (by omega : 0 < M)
    have hcomm : M * r = r * M := mul_comm M r
    omega
  have hrR : (r : ℝ) ≤ 2 * (d : ℝ) ^ 2 / (M : ℝ) + 1 := by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hnat : r * M ≤ 2 * d ^ 2 + M :=
      (Nat.div_mul_le_self (2 * d ^ 2 + M - 1) M).trans (Nat.sub_le _ _)
    have hR : (r : ℝ) * (M : ℝ) ≤ 2 * (d : ℝ) ^ 2 + (M : ℝ) := by exact_mod_cast hnat
    have hdiv : (r : ℝ) ≤ (2 * (d : ℝ) ^ 2 + (M : ℝ)) / (M : ℝ) := (le_div_iff₀ hMpos).mpr hR
    have : (2 * (d : ℝ) ^ 2 + (M : ℝ)) / (M : ℝ) = 2 * (d : ℝ) ^ 2 / (M : ℝ) + 1 := by field_simp
    linarith
  let s : Finset ℕ := Finset.range (d + 1)
  let v : ℕ → ℝ := fun i => (M : ℝ) - (quadOffset r i : ℝ)
  have hinj : Set.InjOn v s := fun i hi j hj hij => by
    have : (quadOffset r i : ℝ) = (quadOffset r j : ℝ) := by dsimp [v] at hij; linarith
    exact (quadOffset_strictMono hr1).injective (by exact_mod_cast this)
  have hdeg : q.degree < s.card := by
    rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hq)
  have heval : q.eval x = ∑ j ∈ s, q.eval (v j) * (Lagrange.basis s v j).eval x := by
    conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
    simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
  have hqv : ∀ j ∈ s, |q.eval (v j)| ≤ B := fun j hj => by
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hle : quadOffset r j ≤ M := quadOffset_le_of_le hr1 h2d hrm hjd
    have hv : v j = ((M - quadOffset r j : ℕ) : ℝ) := by
      dsimp [v]; rw [Nat.cast_sub hle]
    rw [hv]
    exact hb (M - quadOffset r j) (Nat.sub_le _ _)
  have hbasis : ∀ j ∈ s, |(Lagrange.basis s v j).eval x| ≤
      ∏ i ∈ s.erase j, ((1 + (quadOffset r i : ℝ)) /
        |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|) := fun j hj => by
    rw [Lagrange.basis, Polynomial.eval_prod, Finset.abs_prod]
    gcongr with i hi
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, inv_mul_eq_div, abs_div]
    have hnum : |x - v i| ≤ 1 + (quadOffset r i : ℝ) := by
      dsimp [v]
      rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (quadOffset r i)])]
      linarith
    have hden : |v j - v i| = |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)| := by
      dsimp [v]
      rw [show (M : ℝ) - (quadOffset r j : ℝ) - ((M : ℝ) - (quadOffset r i : ℝ)) =
        -((quadOffset r j : ℝ) - (quadOffset r i : ℝ)) by ring, abs_neg]
    rw [hden]
    exact div_le_div_of_nonneg_right hnum (abs_nonneg _)
  have htri : |q.eval x| ≤ B * ∑ j ∈ s, ∏ i ∈ s.erase j,
      ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|) := by
    rw [heval, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [abs_mul]
    exact mul_le_mul (hqv j hj) (hbasis j hj) (abs_nonneg _) hB
  have hsum_split : s = insert 0 (Finset.Icc 1 r ∪ Finset.Ioc r d) := by
    ext j; simp only [s, Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_Ioc]; omega
  have hdj_0 : (0 : ℕ) ∉ Finset.Icc 1 r ∪ Finset.Ioc r d := by
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdj_lr : Disjoint (Finset.Icc 1 r) (Finset.Ioc r d) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hLsum : ∑ j ∈ s, ∏ i ∈ s.erase j,
      ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|) ≤
      Real.exp (10 * (r : ℝ) + 15) := by
    have hsplit_sum : ∑ j ∈ s, ∏ i ∈ s.erase j,
          ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|) =
        (∏ i ∈ s.erase 0,
            ((1 + (quadOffset r i : ℝ)) / |(quadOffset r 0 : ℝ) - (quadOffset r i : ℝ)|)) +
        (∑ j ∈ Finset.Icc 1 r, ∏ i ∈ s.erase j,
            ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|)) +
        (∑ j ∈ Finset.Ioc r d, ∏ i ∈ s.erase j,
            ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|)) := by
      conv_lhs => arg 1; rw [hsum_split]
      rw [Finset.sum_insert hdj_0, Finset.sum_union hdj_lr, add_assoc]
    rw [hsplit_sum]
    have hP0 : ∏ i ∈ s.erase 0,
        ((1 + (quadOffset r i : ℝ)) / |(quadOffset r 0 : ℝ) - (quadOffset r i : ℝ)|) ≤
        ((r : ℝ) + 1) * Real.exp 2 := by
      have her0 : s.erase 0 = Finset.Icc 1 d := by
        ext x; simp only [s, Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
      rw [her0]
      refine (Finset.prod_congr rfl fun i hi => ?_).trans_le (lagrange_bound_zero hr1 hrd)
      have hq0 : quadOffset r 0 = 0 := by simp [quadOffset]
      have hqi_pos : (0 : ℝ) < quadOffset r i := by
        have := quadOffset_strictMono hr1 (show 0 < i by exact (Finset.mem_Icc.mp hi).1)
        rw [hq0] at this; exact_mod_cast this
      rw [hq0, Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hqi_pos]
    have hP1 : ∑ j ∈ Finset.Icc 1 r, ∏ i ∈ s.erase j,
        ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|) ≤
        2 ^ r * (((r : ℝ) + 1) * ((r : ℝ) + 2) * Real.exp 1 * 4 ^ (r + 1)) := by
      calc ∑ j ∈ Finset.Icc 1 r, _
          ≤ ∑ j ∈ Finset.Icc 1 r,
              ((r.choose j : ℕ) : ℝ) *
                (((r : ℝ) + 1) * ((r : ℝ) + 2) * Real.exp 1 * 4 ^ (r + 1)) :=
            Finset.sum_le_sum fun j hj =>
              lagrange_bound_small hr1 hrd (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
        _ = (∑ j ∈ Finset.Icc 1 r, ((r.choose j : ℕ) : ℝ)) *
              (((r : ℝ) + 1) * ((r : ℝ) + 2) * Real.exp 1 * 4 ^ (r + 1)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 2 ^ r * (((r : ℝ) + 1) * ((r : ℝ) + 2) * Real.exp 1 * 4 ^ (r + 1)) := by
            gcongr
            have hsub : Finset.Icc 1 r ⊆ Finset.range (r + 1) := by
              intro x hx; simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
            have hsum_bin : ∑ j ∈ Finset.range (r + 1), ((r.choose j : ℕ) : ℝ) = 2 ^ r := by
              exact_mod_cast Nat.sum_range_choose r
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans_eq
              hsum_bin
    have hP2 : ∑ j ∈ Finset.Ioc r d, ∏ i ∈ s.erase j,
        ((1 + (quadOffset r i : ℝ)) / |(quadOffset r j : ℝ) - (quadOffset r i : ℝ)|) ≤
        4 * ((r : ℝ) + 1) * (2 * Real.exp 1) ^ (2 * r) * Real.exp (4 * (r : ℝ) + 11) := by
      calc ∑ j ∈ Finset.Ioc r d, _
          ≤ ∑ j ∈ Finset.Ioc r d,
              (4 * (r : ℝ) / (j : ℝ) ^ 2) * ((r : ℝ) + 1) * (2 * Real.exp 1) ^ (2 * r) *
                Real.exp (4 * (r : ℝ) + 11) :=
            Finset.sum_le_sum fun j hj =>
              lagrange_bound_large hr1 (Finset.mem_Ioc.mp hj).1 (Finset.mem_Ioc.mp hj).2
        _ = (∑ j ∈ Finset.Ioc r d, (1 : ℝ) / (j : ℝ) ^ 2) *
              (4 * (r : ℝ) * ((r : ℝ) + 1) * (2 * Real.exp 1) ^ (2 * r) *
                Real.exp (4 * (r : ℝ) + 11)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (1 / (r : ℝ)) *
              (4 * (r : ℝ) * ((r : ℝ) + 1) * (2 * Real.exp 1) ^ (2 * r) *
                Real.exp (4 * (r : ℝ) + 11)) := by
            gcongr; exact sum_inv_sq_Ioc_le hr1
        _ = 4 * ((r : ℝ) + 1) * (2 * Real.exp 1) ^ (2 * r) * Real.exp (4 * (r : ℝ) + 11) := by
            have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp
    have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h4e : (4 : ℝ) ≤ Real.exp 2 := by
      conv_rhs => rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hr1_exp : (r : ℝ) + 1 ≤ Real.exp (r : ℝ) := by
      simpa [add_comm] using Real.add_one_le_exp (r : ℝ)
    have hr2_exp : (r : ℝ) + 2 ≤ Real.exp ((r : ℝ) + 1) := by
      have := Real.add_one_le_exp ((r : ℝ) + 1); linarith
    have hP0' : ((r : ℝ) + 1) * Real.exp 2 ≤ Real.exp (10 * (r : ℝ) + 13) := by
      calc ((r : ℝ) + 1) * Real.exp 2
          ≤ Real.exp (r : ℝ) * Real.exp 2 := by gcongr
        _ = Real.exp ((r : ℝ) + 2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (10 * (r : ℝ) + 13) := Real.exp_le_exp.mpr (by linarith)
    have hP1' : 2 ^ r * (((r : ℝ) + 1) * ((r : ℝ) + 2) * Real.exp 1 * 4 ^ (r + 1)) ≤
        Real.exp (10 * (r : ℝ) + 13) := by
      have h2pow : (2 : ℝ) ^ r ≤ Real.exp (r : ℝ) := by
        calc (2 : ℝ) ^ r ≤ (Real.exp 1) ^ r := pow_le_pow_left₀ zero_le_two h2e r
          _ = Real.exp (r : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      have h4pow : (4 : ℝ) ^ (r + 1) ≤ Real.exp (2 * ((r : ℝ) + 1)) := by
        calc (4 : ℝ) ^ (r + 1) ≤ (Real.exp 2) ^ (r + 1) := pow_le_pow_left₀ (by norm_num) h4e _
          _ = Real.exp (2 * ((r : ℝ) + 1)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      calc 2 ^ r * (((r : ℝ) + 1) * ((r : ℝ) + 2) * Real.exp 1 * 4 ^ (r + 1))
          ≤ Real.exp (r : ℝ) *
              (Real.exp (r : ℝ) * Real.exp ((r : ℝ) + 1) * Real.exp 1 *
                Real.exp (2 * ((r : ℝ) + 1))) := by gcongr
        _ = Real.exp (5 * (r : ℝ) + 4) := by
            simp only [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (10 * (r : ℝ) + 13) := Real.exp_le_exp.mpr (by linarith)
    have hP2' : 4 * ((r : ℝ) + 1) * (2 * Real.exp 1) ^ (2 * r) * Real.exp (4 * (r : ℝ) + 11) ≤
        Real.exp (10 * (r : ℝ) + 14) := by
      have h2epow : (2 * Real.exp 1) ^ (2 * r) ≤ Real.exp (4 * (r : ℝ)) := by
        have hbase : 2 * Real.exp 1 ≤ Real.exp 2 := by
          conv_rhs => rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          exact mul_le_mul_of_nonneg_right h2e (Real.exp_pos 1).le
        calc (2 * Real.exp 1) ^ (2 * r)
            ≤ (Real.exp 2) ^ (2 * r) := pow_le_pow_left₀ (by positivity) hbase _
          _ = Real.exp (4 * (r : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      calc 4 * ((r : ℝ) + 1) * (2 * Real.exp 1) ^ (2 * r) * Real.exp (4 * (r : ℝ) + 11)
          ≤ Real.exp 2 * Real.exp (r : ℝ) * Real.exp (4 * (r : ℝ)) *
              Real.exp (4 * (r : ℝ) + 11) := by gcongr
        _ = Real.exp (9 * (r : ℝ) + 13) := by
            simp only [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (10 * (r : ℝ) + 14) := Real.exp_le_exp.mpr (by linarith)
    have hsum_exp : Real.exp (10 * (r : ℝ) + 13) + Real.exp (10 * (r : ℝ) + 13) +
        Real.exp (10 * (r : ℝ) + 14) ≤ Real.exp (10 * (r : ℝ) + 15) := by
      have h13 : Real.exp (10 * (r : ℝ) + 13) + Real.exp (10 * (r : ℝ) + 13) ≤
          Real.exp (10 * (r : ℝ) + 14) := by
        conv_rhs => rw [show (10 * (r : ℝ) + 14 : ℝ) = (10 * (r : ℝ) + 13) + 1 by ring,
          Real.exp_add]
        nlinarith [Real.exp_pos (10 * (r : ℝ) + 13), h2e]
      conv_rhs => rw [show (10 * (r : ℝ) + 15 : ℝ) = (10 * (r : ℝ) + 14) + 1 by ring, Real.exp_add]
      nlinarith [Real.exp_pos (10 * (r : ℝ) + 14), h2e]
    linarith
  have hexp_r : Real.exp (10 * (r : ℝ) + 15) ≤
      Real.exp 25 * Real.exp (20 * (d : ℝ) ^ 2 / (M : ℝ)) := by
    rw [← Real.exp_add]
    have h10 : 10 * (2 * (d : ℝ) ^ 2 / (M : ℝ)) = 20 * (d : ℝ) ^ 2 / (M : ℝ) := by ring
    exact Real.exp_le_exp.mpr (by linarith)
  calc |q.eval x|
      ≤ B * Real.exp (10 * (r : ℝ) + 15) := htri.trans (mul_le_mul_of_nonneg_left hLsum hB)
    _ ≤ B * (Real.exp 25 * Real.exp (20 * (d : ℝ) ^ 2 / (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_r hB
    _ = Real.exp 25 * B * Real.exp (20 * (d : ℝ) ^ 2 / (M : ℝ)) := by ring

end CoppersmithRivlin

end CslibFrontier
