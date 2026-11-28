module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Univariate Polynomial Bounds for Approximate Degree

This module establishes the univariate Lagrange interpolation bound on integer grids and a linear
lower bound on the degree of bounded real polynomials exhibiting a constant gap between adjacent
central integer points `m` and `m + 1` in `{0, …, 2m + 1}`.

## Main results

* `CslibFrontier.Computability.QueryComplexity.linear_approxDegree_of_adjacent_weights`:
  if `q : ℝ[X]` has degree at most `d`, satisfies `|q(k)| ≤ 1` for every integer `k ≤ 2m + 1`,
  `q(m) ≤ -1 / 5`, and `1 / 5 ≤ q(m + 1)`, then `2 * m + 1 ≤ 280 * d`.
-/

public section

namespace CslibFrontier.Computability.QueryComplexity

open Finset Polynomial

/-- Helper: `n ≤ n.choose r` whenever `1 ≤ r < n`. -/
private theorem le_choose_of_pos_of_lt {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) :
    n ≤ n.choose r := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hr1 with rfl | hrgt
    · simp
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrn) with rfl | hrlt
      · rw [Nat.choose_succ_self_right]
      · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        rw [Nat.choose_succ_succ]
        have h1 : 1 ≤ n.choose r' := Nat.choose_pos (by omega)
        have h2 : n ≤ n.choose (r' + 1) := ih (by omega) hrlt
        change n + 1 ≤ n.choose r' + n.choose (r' + 1)
        omega

/-- Helper: `(k + 1)! * (d - k)! ≤ d!` for every `k < d`. -/
private theorem factorial_succ_mul_factorial_sub_le {d k : ℕ} (hk : k < d) :
    (k + 1).factorial * (d - k).factorial ≤ d.factorial := by
  have h1 : (d + 1).choose (k + 1) * ((k + 1).factorial * (d - k).factorial) =
      (d + 1) * d.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ d + 1 by omega)
    rw [show d + 1 - (k + 1) = d - k by omega, Nat.factorial_succ d] at h
    rw [← mul_assoc]
    exact h
  have hch : d + 1 ≤ (d + 1).choose (k + 1) := le_choose_of_pos_of_lt (by omega) (by omega)
  have hmul : (d + 1) * ((k + 1).factorial * (d - k).factorial) ≤ (d + 1) * d.factorial := by
    calc (d + 1) * ((k + 1).factorial * (d - k).factorial)
        ≤ (d + 1).choose (k + 1) * ((k + 1).factorial * (d - k).factorial) :=
          Nat.mul_le_mul_right _ hch
      _ = (d + 1) * d.factorial := h1
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos d)

/-- Helper: `∏ i ∈ range k, (k - i : ℕ) = k!`. -/
private theorem prod_range_sub_eq_factorial (k : ℕ) :
    ∏ i ∈ Finset.range k, (k - i : ℕ) = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm]
    congr 1
    rw [← ih]
    refine Finset.prod_congr rfl fun i _ => by omega

/-- Helper: `∏ i ∈ Ioc j d, (i - j : ℕ) = (d - j)!` for `j ≤ d`. -/
private theorem prod_Ioc_sub_eq_factorial {j d : ℕ} (hj : j ≤ d) :
    ∏ i ∈ Finset.Ioc j d, (i - j : ℕ) = (d - j).factorial := by
  have hbij : ∏ i ∈ Finset.Ioc j d, (i - j : ℕ) = ∏ t ∈ Finset.range (d - j), (t + 1) := by
    refine Finset.prod_bij (fun i _ => i - j - 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Ioc] at hi; rw [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ioc] at hi₁ hi₂; omega
    · intro t ht; rw [Finset.mem_range] at ht
      exact ⟨j + t + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; rw [Finset.mem_Ioc] at hi; omega
  rw [hbij]
  exact Finset.prod_range_add_one_eq_factorial (d - j)

/-- Helper (Lagrange interpolation bound on `[0, N]`): if `q : ℝ[X]` has degree `≤ d` (`1 ≤ d ≤ N`)
and `|q(k)| ≤ 1` for every integer `k ∈ {0, …, N}`, then `|q(y)| ≤ 2 ^ d` for all `y ∈ [0, N]`. -/
private theorem abs_eval_le_two_pow_of_forall_nat {d N : ℕ} {q : ℝ[X]}
    (hq : q.natDegree ≤ d) (hd : 1 ≤ d) (hdN : d ≤ N)
    (hb : ∀ k : ℕ, k ≤ N → |q.eval (k : ℝ)| ≤ 1)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) N) :
    |q.eval y| ≤ (2 : ℝ) ^ d := by
  let a : ℕ := min ⌊y⌋₊ (N - d)
  have ha_add : a + d ≤ N := by
    have : a ≤ N - d := min_le_right _ _
    omega
  have ha_le : (a : ℝ) ≤ y := by
    calc (a : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast (min_le_left ⌊y⌋₊ (N - d))
      _ ≤ y := Nat.floor_le hy.1
  have hy_le : y ≤ (a : ℝ) + d := by
    by_cases hfl : ⌊y⌋₊ ≤ N - d
    · have ha_eq : a = ⌊y⌋₊ := min_eq_left hfl
      rw [ha_eq]
      have hlt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    · have ha_eq : a = N - d := min_eq_right (by omega)
      rw [ha_eq]
      have hsum : ((N - d : ℕ) : ℝ) + d = N := by exact_mod_cast Nat.sub_add_cancel hdN
      linarith [hy.2]
  let u : ℝ := y - a
  have hu0 : 0 ≤ u := sub_nonneg.mpr ha_le
  have hud : u ≤ d := by linarith
  let s : Finset ℕ := Finset.range (d + 1)
  let v : ℕ → ℝ := fun j => ((a + j : ℕ) : ℝ)
  have hinj : Set.InjOn v (s : Set ℕ) := fun i _ j _ h => by
    have hnat : a + i = a + j := Nat.cast_injective h
    omega
  have hdeg : q.degree < #s := by
    rw [Finset.card_range]
    exact Polynomial.degree_le_natDegree.trans_lt
      (by exact_mod_cast (by omega : q.natDegree < d + 1))
  have heval : q.eval y = ∑ j ∈ s, q.eval (v j) *
      ((∏ i ∈ s.erase j, (u - i)) / ∏ i ∈ s.erase j, ((j : ℝ) - i)) := by
    have hqeq := congrArg (Polynomial.eval y) (Lagrange.eq_interpolate hinj hdeg)
    rw [hqeq, Lagrange.interpolate_apply, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod]
    have hprod_div : ∏ i ∈ s.erase j, (Lagrange.basisDivisor (v j) (v i)).eval y =
        (∏ i ∈ s.erase j, (u - i)) / ∏ i ∈ s.erase j, ((j : ℝ) - i) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, u, v, Nat.cast_add]
      ring
    rw [hprod_div]
  -- Choose `k < d` with `k ≤ u ≤ k + 1`
  let k : ℕ := min ⌊u⌋₊ (d - 1)
  have hk_lt : k < d := by have : k ≤ d - 1 := min_le_right _ _; omega
  have hk_le : (k : ℝ) ≤ u :=
    (show (k : ℝ) ≤ ⌊u⌋₊ from by exact_mod_cast (min_le_left ⌊u⌋₊ (d - 1))).trans (Nat.floor_le hu0)
  have hu_le : u ≤ (k : ℝ) + 1 := by
    by_cases hfl : ⌊u⌋₊ ≤ d - 1
    · rw [show k = ⌊u⌋₊ from min_eq_left hfl]
      exact (Nat.lt_floor_add_one u).le
    · rw [show k = d - 1 from min_eq_right (by omega)]
      have : ((d - 1 : ℕ) : ℝ) + 1 = d := by exact_mod_cast Nat.sub_add_cancel hd
      linarith
  let f : ℕ → ℝ := fun i => if i ≤ k then ((k + 1 - i : ℕ) : ℝ) else ((i - k : ℕ) : ℝ)
  have hf_ge_one : ∀ i, 1 ≤ f i := fun i => by
    dsimp only [f]
    split_ifs with hik
    · exact_mod_cast (by omega : 1 ≤ k + 1 - i)
    · exact_mod_cast (by omega : 1 ≤ i - k)
  have hprod_f : ∏ i ∈ s, f i = (((k + 1).factorial * (d - k).factorial : ℕ) : ℝ) := by
    have hsplit : s = Finset.range (k + 1) ∪ Finset.Ioc k d := by
      ext i; simp only [s, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ioc k d) := by
      rw [Finset.disjoint_left]
      intro i h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ioc] at h2; omega
    rw [hsplit, Finset.prod_union hdisj, Nat.cast_mul]
    congr 1
    · have h1 : ∏ i ∈ Finset.range (k + 1), f i =
          ∏ i ∈ Finset.range (k + 1), ((k + 1 - i : ℕ) : ℝ) :=
        Finset.prod_congr rfl fun i hi => by
          have : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          simp [f, this]
      rw [h1, ← Nat.cast_prod, prod_range_sub_eq_factorial]
    · have h2 : ∏ i ∈ Finset.Ioc k d, f i = ∏ i ∈ Finset.Ioc k d, ((i - k : ℕ) : ℝ) :=
        Finset.prod_congr rfl fun i hi => by
          have : ¬ i ≤ k := by have := (Finset.mem_Ioc.mp hi).1; omega
          simp [f, this]
      rw [h2, ← Nat.cast_prod, prod_Ioc_sub_eq_factorial hk_lt.le]
  have hnum_le (j : ℕ) (hj : j ∈ s) : |∏ i ∈ s.erase j, (u - i)| ≤ (d.factorial : ℝ) := by
    rw [Finset.abs_prod]
    calc ∏ i ∈ s.erase j, |u - i|
        ≤ ∏ i ∈ s.erase j, f i := by
          refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg (u - (i : ℝ))) fun i _ => ?_
          dsimp only [f]
          split_ifs with hik
          · have hiR : (i : ℝ) ≤ u := (by exact_mod_cast hik : (i : ℝ) ≤ k).trans hk_le
            rw [abs_of_nonneg (sub_nonneg.mpr hiR)]
            have hsub : ((k + 1 - i : ℕ) : ℝ) = (k : ℝ) + 1 - i := by
              rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
            linarith
          · have huR : u ≤ i := hu_le.trans (by exact_mod_cast (by omega : k + 1 ≤ i))
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huR)]
            have hsub : ((i - k : ℕ) : ℝ) = (i : ℝ) - k := Nat.cast_sub (by omega)
            linarith
      _ ≤ ∏ i ∈ s, f i := by
          rw [← Finset.mul_prod_erase s f hj]
          have hnn : 0 ≤ ∏ i ∈ s.erase j, f i :=
            Finset.prod_nonneg fun i _ => by linarith [hf_ge_one i]
          nlinarith [hf_ge_one j]
      _ = (((k + 1).factorial * (d - k).factorial : ℕ) : ℝ) := hprod_f
      _ ≤ (d.factorial : ℝ) := by exact_mod_cast factorial_succ_mul_factorial_sub_le hk_lt
  have hden_eq (j : ℕ) (hj : j ∈ s) :
      |∏ i ∈ s.erase j, ((j : ℝ) - i)| = ((j.factorial * (d - j).factorial : ℕ) : ℝ) := by
    have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hsplit : s.erase j = Finset.range j ∪ Finset.Ioc j d := by
      ext i
      simp only [s, Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.range j) (Finset.Ioc j d) := by
      rw [Finset.disjoint_left]
      intro i h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ioc] at h2; omega
    rw [hsplit, Finset.prod_union hdisj, abs_mul, Finset.abs_prod, Finset.abs_prod, Nat.cast_mul]
    congr 1
    · have h1 : ∏ i ∈ Finset.range j, |(j : ℝ) - i| =
          ∏ i ∈ Finset.range j, ((j - i : ℕ) : ℝ) :=
        Finset.prod_congr rfl fun i hi => by
          have hij : i ≤ j := (Finset.mem_range.mp hi).le
          rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hij)), Nat.cast_sub hij]
      rw [h1, ← Nat.cast_prod, prod_range_sub_eq_factorial]
    · have h2 : ∏ i ∈ Finset.Ioc j d, |(j : ℝ) - i| =
          ∏ i ∈ Finset.Ioc j d, ((i - j : ℕ) : ℝ) :=
        Finset.prod_congr rfl fun i hi => by
          have hji : j ≤ i := (Finset.mem_Ioc.mp hi).1.le
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hji)),
            Nat.cast_sub hji]
      rw [h2, ← Nat.cast_prod, prod_Ioc_sub_eq_factorial hjd]
  calc |q.eval y|
      ≤ ∑ j ∈ s, |q.eval (v j) *
          ((∏ i ∈ s.erase j, (u - i)) / ∏ i ∈ s.erase j, ((j : ℝ) - i))| := by
        rw [heval]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, (d.choose j : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [abs_mul, abs_div, hden_eq j hj]
        have hpos : (0 : ℝ) < ((j.factorial * (d - j).factorial : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (d - j))
        have hqj : |q.eval (v j)| ≤ 1 := hb (a + j) (by omega)
        have hch : (d.factorial : ℝ) / ((j.factorial * (d - j).factorial : ℕ) : ℝ) =
            (d.choose j : ℝ) := by
          rw [div_eq_iff hpos.ne']
          have h := Nat.choose_mul_factorial_mul_factorial hjd
          rw [mul_assoc] at h
          exact_mod_cast h.symm
        calc |q.eval (v j)| * (|∏ i ∈ s.erase j, (u - i)| /
                ((j.factorial * (d - j).factorial : ℕ) : ℝ))
            ≤ 1 * ((d.factorial : ℝ) / ((j.factorial * (d - j).factorial : ℕ) : ℝ)) := by
              refine mul_le_mul hqj (div_le_div_of_nonneg_right (hnum_le j hj) hpos.le)
                (by positivity) zero_le_one
          _ = (d.choose j : ℝ) := by rw [one_mul, hch]
    _ = (2 : ℝ) ^ d := by
        rw [← Nat.cast_sum]
        exact_mod_cast Nat.sum_range_choose d

/-- Helper (Bernoulli inequality): `1 - n * t ≤ (1 - t) ^ n` for `t ≤ 1`. -/
private theorem one_sub_mul_le_one_sub_pow {t : ℝ} (ht1 : t ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * t ≤ (1 - t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ 1 - t := by linarith
    have h2 : (1 - (n : ℝ) * t) * (1 - t) ≤ (1 - t) ^ n * (1 - t) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : (1 - (n : ℝ) * t) * (1 - t) = 1 - ((n : ℝ) + 1) * t + (n : ℝ) * t ^ 2 := by ring
    have h4 : (0 : ℝ) ≤ (n : ℝ) * t ^ 2 := by positivity
    linarith

/-- Linear lower bound on the degree of a univariate real polynomial bounded on integer grid
points with a constant jump between adjacent central integers:
if `q : ℝ[X]` has degree `≤ d`, `|q(k)| ≤ 1` for all integers `k ∈ {0, …, 2m + 1}` (`m ≥ 1`),
`q(m) ≤ -1 / 5`, and `1 / 5 ≤ q(m + 1)`, then `2 * m + 1 ≤ 280 * d`. -/
theorem linear_approxDegree_of_adjacent_weights {m d : ℕ} (hm : 1 ≤ m) {q : ℝ[X]}
    (hq : q.natDegree ≤ d) (hb : ∀ k : ℕ, k ≤ 2 * m + 1 → |q.eval (k : ℝ)| ≤ 1)
    (hm_neg : q.eval (m : ℝ) ≤ -1 / 5) (hm_pos : 1 / 5 ≤ q.eval ((m + 1 : ℕ) : ℝ)) :
    2 * m + 1 ≤ 280 * d := by
  -- First, `1 ≤ d` (otherwise `q` is constant)
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hq0 : q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, eval_C] at hm_neg hm_pos
    linarith
  -- If `m ≤ 8 * d`, the bound `2 * m + 1 ≤ 280 * d` is immediate
  by_cases hmd : m ≤ 8 * d
  · omega
  push Not at hmd
  have hm8 : 8 ≤ m := by omega
  set N : ℕ := 2 * m + 1 with hNdef
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN17 : (17 : ℝ) ≤ N := by exact_mod_cast (by omega : 17 ≤ N)
  -- Weight polynomial `w(x) = 4 * x * (N - x) / N²` and weighted polynomial
  -- `r(x) = q(x) * w(x)^(3d)`
  let w : ℝ[X] := C (4 / (N : ℝ) ^ 2) * (X * (C (N : ℝ) - X))
  have hw_eval (y : ℝ) : w.eval y = 4 * y * (N - y) / (N : ℝ) ^ 2 := by
    simp only [w, eval_mul, eval_C, eval_X, eval_sub]; ring
  have hw_deg : w.natDegree ≤ 2 := by
    have hNX : (C (N : ℝ) - X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    have hmul : (X * (C (N : ℝ) - X)).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (by
        have := Polynomial.natDegree_X_le (R := ℝ); omega)
    exact (Polynomial.natDegree_C_mul_le _ _).trans hmul
  have hw_bounds {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) N) : 0 ≤ w.eval y ∧ w.eval y ≤ 1 := by
    rw [hw_eval]
    refine ⟨div_nonneg (by nlinarith [hy.1, hy.2]) (by positivity), ?_⟩
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (2 * y - (N : ℝ))]
  let r : ℝ[X] := q * w ^ (3 * d)
  have hr_deg : r.natDegree ≤ 7 * d := by
    have h1 : (w ^ (3 * d)).natDegree ≤ 6 * d :=
      Polynomial.natDegree_pow_le.trans (by nlinarith)
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hr_eval (y : ℝ) : r.eval y = q.eval y * (w.eval y) ^ (3 * d) := by
    simp [r]
  -- Evaluate `w` at `m` and `m + 1`: `w(m) = w(m + 1) = 1 - 1 / N²`, so `w(m)^(3d) ≥ 1 / 2`
  have hwm : w.eval (m : ℝ) = 1 - 1 / (N : ℝ) ^ 2 := by
    rw [hw_eval, hNdef]
    have hNne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have hwm1 : w.eval ((m + 1 : ℕ) : ℝ) = 1 - 1 / (N : ℝ) ^ 2 := by
    rw [hw_eval, hNdef]
    have hNne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have hw_pow_ge : (1 / 2 : ℝ) ≤ (1 - 1 / (N : ℝ) ^ 2) ^ (3 * d) := by
    have hbern := one_sub_mul_le_one_sub_pow (t := 1 / (N : ℝ) ^ 2)
      (by rw [div_le_one (by positivity)]; nlinarith) (3 * d)
    have h3d : (3 * d : ℝ) / (N : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hdm : (8 * d : ℝ) < m := by exact_mod_cast hmd
      have hNm : (2 * m + 1 : ℝ) = N := by exact_mod_cast hNdef.symm
      nlinarith
    have heq : (↑(3 * d) : ℝ) * (1 / (N : ℝ) ^ 2) = (3 * d : ℝ) / (N : ℝ) ^ 2 := by
      push_cast; ring
    linarith
  have hrm_le : r.eval (m : ℝ) ≤ -1 / 10 := by
    rw [hr_eval, hwm]; nlinarith
  have hrm1_ge : 1 / 10 ≤ r.eval ((m + 1 : ℕ) : ℝ) := by
    rw [hr_eval, hwm1]; nlinarith
  -- Maximum `M = max_{y ∈ [0, N]} |r(y)| = |r(y*)| ≥ 1/10`
  obtain ⟨y_star, hy_star, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hNR.le)
    (continuous_abs.comp r.continuous).continuousOn
  set M := |r.eval y_star|
  have hM_bound : ∀ y ∈ Set.Icc (0 : ℝ) N, |r.eval y| ≤ M := fun y hy => hmax hy
  have hM_ge : (1 / 10 : ℝ) ≤ M := by
    have hm_mem : (m : ℝ) ∈ Set.Icc (0 : ℝ) N :=
      ⟨Nat.cast_nonneg m, by exact_mod_cast (by omega : m ≤ N)⟩
    have h1 := hM_bound (m : ℝ) hm_mem
    have h2 : (1 / 10 : ℝ) ≤ |r.eval (m : ℝ)| := by
      rw [abs_of_neg (by linarith)]; linarith
    linarith
  -- Since `|r(y)| ≤ 1/32` whenever `w(y) ≤ 1/4`, the maximizer satisfies `w(y*) > 1/4`
  have hw_ystar : (1 / 4 : ℝ) < w.eval y_star := by
    by_contra hle
    push Not at hle
    have hq_y : |q.eval y_star| ≤ (2 : ℝ) ^ d :=
      abs_eval_le_two_pow_of_forall_nat hq hd1 (by omega) hb hy_star
    have hr_y : |r.eval y_star| ≤ (1 / 32 : ℝ) := by
      rw [hr_eval, abs_mul, abs_pow, abs_of_nonneg (hw_bounds hy_star).1]
      have hpow : (w.eval y_star) ^ (3 * d) ≤ (1 / 4 : ℝ) ^ (3 * d) :=
        pow_le_pow_left₀ (hw_bounds hy_star).1 hle (3 * d)
      have hmul : |q.eval y_star| * (w.eval y_star) ^ (3 * d) ≤
          (2 : ℝ) ^ d * (1 / 4 : ℝ) ^ (3 * d) :=
        mul_le_mul hq_y hpow (pow_nonneg (hw_bounds hy_star).1 _) (by positivity)
      have h32 : (2 : ℝ) ^ d * (1 / 4 : ℝ) ^ (3 * d) = (1 / 32 : ℝ) ^ d := by
        rw [show (3 * d : ℕ) = 3 * d from rfl, pow_mul, ← mul_pow]
        congr 1; norm_num
      have hle1 : (1 / 32 : ℝ) ^ d ≤ (1 / 32 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hd1
      linarith
    linarith
  -- Bernstein's inequality rescaled to `[0, N]`: `√(w(y)) * N * |r'(y)| ≤ 14 * d * M`
  have hbern_all : ∀ y ∈ Set.Icc (0 : ℝ) N,
      Real.sqrt (w.eval y) * (N : ℝ) * |(derivative r).eval y| ≤ 14 * (d : ℝ) * M := by
    intro y hy
    let L : ℝ[X] := C ((N : ℝ) / 2) * X + C ((N : ℝ) / 2)
    have hL (t : ℝ) : L.eval t = (N : ℝ) / 2 * (t + 1) := by
      simp only [L, eval_add, eval_mul, eval_C, eval_X]; ring
    have hdeg_comp : (r.comp L).natDegree ≤ 7 * d :=
      (Polynomial.natDegree_comp_le.trans
        (Nat.mul_le_mul_left _ Polynomial.natDegree_linear_le)).trans (by omega)
    have hbound_comp : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(r.comp L).eval t| ≤ M := fun t ht => by
      rw [Polynomial.eval_comp, hL]
      exact hM_bound _ ⟨by nlinarith [ht.1, hNR], by nlinarith [ht.2, hNR]⟩
    let t : ℝ := 2 * y / (N : ℝ) - 1
    have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor
      · have : (0 : ℝ) ≤ 2 * y / N := by positivity [hy.1]
        linarith
      · have : 2 * y / (N : ℝ) ≤ 2 := by rw [div_le_iff₀ hNR]; linarith [hy.2]
        linarith
    have hLt : L.eval t = y := by rw [hL]; simp only [t]; field_simp; ring
    have h1mt : 1 - t ^ 2 = w.eval y := by rw [hw_eval]; simp only [t]; field_simp; ring
    have hL' : (derivative L).eval t = (N : ℝ) / 2 := by simp [L]
    have hB := Polynomial.sqrt_mul_abs_eval_derivative_le hdeg_comp hbound_comp ht_mem
    have hderiv_mul :
        (derivative L * (derivative r).comp L).eval t =
          (derivative L).eval t * (derivative r).eval (L.eval t) := by
      rw [Polynomial.eval_mul, Polynomial.eval_comp]
    rw [h1mt, Polynomial.derivative_comp, hderiv_mul, hLt, hL',
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < N / 2)] at hB
    have h7d : ((7 * d : ℕ) : ℝ) = 7 * (d : ℝ) := by push_cast; ring
    rw [h7d] at hB
    linarith
  -- Split into `M ≤ 2` vs `M > 2`; both yield `N ≤ 280 * d`
  by_cases hM2 : M ≤ 2
  · -- MVT on `[m, m + 1]`
    have hm_lt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z => r.eval z)
      (fun z => (derivative r).eval z) hm_lt r.continuous.continuousOn
      (fun z _ => r.hasDerivAt z)
    have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) N :=
      ⟨by linarith [hξ.1, Nat.cast_nonneg (α := ℝ) m],
       by have : ((m + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : m + 1 ≤ N)
          linarith [hξ.2]⟩
    have hderiv_ge : (1 / 5 : ℝ) ≤ |(derivative r).eval ξ| := by
      have hden : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      rw [hden, div_one] at hslope
      have : (1 / 5 : ℝ) ≤ (derivative r).eval ξ := by linarith
      exact this.trans (le_abs_self _)
    have hwξ : (1 / 4 : ℝ) ≤ w.eval ξ := by
      rw [hw_eval, le_div_iff₀ (by positivity)]
      have hNξ : (m : ℝ) ≤ N - ξ := by
        have h1 : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
        have h2 : (N : ℝ) = 2 * m + 1 := by exact_mod_cast hNdef
        linarith [hξ.2]
      have h4m : (N : ℝ) ^ 2 ≤ 16 * (m : ℝ) ^ 2 := by
        have h2 : (N : ℝ) = 2 * m + 1 := by exact_mod_cast hNdef
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
      nlinarith [hξ.1, Nat.cast_nonneg (α := ℝ) m]
    have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (w.eval ξ) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) from
        (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num) |>.symm]
      exact Real.sqrt_le_sqrt hwξ
    have hB := hbern_all ξ hξ_mem
    have hNR_bound : (N : ℝ) ≤ 280 * (d : ℝ) := by
      have h1 : (1 / 2 : ℝ) * (N : ℝ) * (1 / 5 : ℝ) ≤
          Real.sqrt (w.eval ξ) * (N : ℝ) * |(derivative r).eval ξ| := by
        have h1a : (1 / 2 : ℝ) * (N : ℝ) ≤ Real.sqrt (w.eval ξ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt_ge hNR.le
        exact mul_le_mul h1a hderiv_ge (by positivity) (by positivity)
      nlinarith
    exact_mod_cast hNR_bound
  · -- `M > 2`: apply MVT between `y_star` and nearest integer `k₀ = ⌊y_star + 1/2⌋₊`
    push Not at hM2
    let k₀ : ℕ := ⌊y_star + 1 / 2⌋₊
    have hk₀_le1 : (k₀ : ℝ) ≤ y_star + 1 / 2 := Nat.floor_le (by linarith [hy_star.1])
    have hk₀_lt2 : y_star + 1 / 2 < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk₀N : k₀ ≤ N :=
      Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith [hy_star.2] : (k₀ : ℝ) < N + 1))
    have hyk_abs : |y_star - (k₀ : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hrk : |r.eval (k₀ : ℝ)| ≤ 1 := by
      have hk₀_mem : (k₀ : ℝ) ∈ Set.Icc (0 : ℝ) N :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast hk₀N⟩
      rw [hr_eval, abs_mul, abs_pow, abs_of_nonneg (hw_bounds hk₀_mem).1]
      have hq_k := hb k₀ hk₀N
      have hw_k : (w.eval (k₀ : ℝ)) ^ (3 * d) ≤ 1 :=
        pow_le_one₀ (hw_bounds hk₀_mem).1 (hw_bounds hk₀_mem).2
      nlinarith [abs_nonneg (q.eval (k₀ : ℝ)), pow_nonneg (hw_bounds hk₀_mem).1 (3 * d)]
    have hy_ne_k : y_star ≠ (k₀ : ℝ) := fun heq => by
      have : M ≤ 1 := by simpa [M, heq] using hrk
      linarith
    -- Extract `η` between `y_star` and `k₀` with `|(derivative r).eval η| > M`
    have hη_ex :
        ∃ η ∈ Set.Icc (0 : ℝ) N, |η - y_star| ≤ 1 / 2 ∧ M ≤ |(derivative r).eval η| := by
      rcases lt_or_gt_of_ne hy_ne_k with hlt | hgt
      · obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (fun z => r.eval z)
          (fun z => (derivative r).eval z) hlt r.continuous.continuousOn
          (fun z _ => r.hasDerivAt z)
        have hk₀R : (k₀ : ℝ) ≤ N := by exact_mod_cast hk₀N
        refine ⟨η, ⟨by linarith only [hy_star.1, hη.1], by linarith only [hη.2, hk₀R]⟩,
          abs_le.mpr ⟨by linarith only [hη.1], by linarith only [hη.2, hk₀_le1]⟩, ?_⟩
        rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hlt)]
        rw [le_div_iff₀ (sub_pos.mpr hlt)]
        have hdiff_ge : M - 1 ≤ |r.eval (k₀ : ℝ) - r.eval y_star| := by
          have htri := abs_sub_abs_le_abs_sub (r.eval y_star) (r.eval (k₀ : ℝ))
          rw [abs_sub_comm] at htri
          change |r.eval y_star| - 1 ≤ _
          linarith only [htri, hrk]
        have hk_sub : (k₀ : ℝ) - y_star ≤ 1 / 2 := by linarith only [hk₀_le1]
        calc M * ((k₀ : ℝ) - y_star) ≤ M * (1 / 2) :=
              mul_le_mul_of_nonneg_left hk_sub (by linarith only [hM2])
          _ ≤ M - 1 := by linarith only [hM2]
          _ ≤ |r.eval (k₀ : ℝ) - r.eval y_star| := hdiff_ge
      · obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (fun z => r.eval z)
          (fun z => (derivative r).eval z) hgt r.continuous.continuousOn
          (fun z _ => r.hasDerivAt z)
        have hk₀_nn : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
        refine ⟨η, ⟨by linarith only [hη.1, hk₀_nn], by linarith only [hη.2, hy_star.2]⟩,
          abs_le.mpr ⟨by linarith only [hη.1, hk₀_lt2], by linarith only [hη.2]⟩, ?_⟩
        rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hgt)]
        rw [le_div_iff₀ (sub_pos.mpr hgt)]
        have hdiff_ge : M - 1 ≤ |r.eval y_star - r.eval (k₀ : ℝ)| := by
          have htri := abs_sub_abs_le_abs_sub (r.eval y_star) (r.eval (k₀ : ℝ))
          change |r.eval y_star| - 1 ≤ _
          linarith only [htri, hrk]
        have hy_sub : y_star - (k₀ : ℝ) ≤ 1 / 2 := by linarith only [hk₀_lt2]
        calc M * (y_star - (k₀ : ℝ)) ≤ M * (1 / 2) :=
              mul_le_mul_of_nonneg_left hy_sub (by linarith only [hM2])
          _ ≤ M - 1 := by linarith only [hM2]
          _ ≤ |r.eval y_star - r.eval (k₀ : ℝ)| := hdiff_ge
    obtain ⟨η, hη_mem, hη_dist, hη_deriv⟩ := hη_ex
    -- Show `w(η) ≥ 1/16`, so `√(w(η)) ≥ 1/4`
    have hw_diff : |w.eval η - w.eval y_star| ≤ 2 / (N : ℝ) := by
      have heq : w.eval η - w.eval y_star =
          (4 / (N : ℝ) ^ 2) * (η - y_star) * ((N : ℝ) - η - y_star) := by
        rw [hw_eval, hw_eval]; field_simp; ring
      rw [heq, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / (N : ℝ) ^ 2)]
      have hmid : |(N : ℝ) - η - y_star| ≤ N := abs_le.mpr ⟨by linarith only [hη_mem.2, hy_star.2],
        by linarith only [hη_mem.1, hy_star.1]⟩
      calc (4 / (N : ℝ) ^ 2) * |η - y_star| * |(N : ℝ) - η - y_star|
          ≤ (4 / (N : ℝ) ^ 2) * (1 / 2) * N := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hη_dist (by positivity)) hmid
              (abs_nonneg _) (by positivity)
        _ = 2 / (N : ℝ) := by field_simp; ring
    have hwη : (1 / 16 : ℝ) ≤ w.eval η := by
      have h2N : 2 / (N : ℝ) ≤ 2 / 17 := by
        rw [div_le_div_iff₀ hNR (by norm_num)]; linarith only [hN17]
      have h1 := (abs_le.mp hw_diff).1
      linarith only [hw_ystar, h2N, h1]
    have hsqrtη : (1 / 4 : ℝ) ≤ Real.sqrt (w.eval η) := by
      rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) from
        (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num) |>.symm]
      exact Real.sqrt_le_sqrt hwη
    have hB := hbern_all η hη_mem
    have hNR_bound : (N : ℝ) ≤ 56 * (d : ℝ) := by
      have hMpos : (0 : ℝ) < M := by linarith only [hM2]
      have h1 : (1 / 4 : ℝ) * (N : ℝ) * M ≤
          Real.sqrt (w.eval η) * (N : ℝ) * |(derivative r).eval η| := by
        have h1a : (1 / 4 : ℝ) * (N : ℝ) ≤ Real.sqrt (w.eval η) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrtη hNR.le
        exact mul_le_mul h1a hη_deriv hMpos.le (by positivity)
      have h2 : ((1 / 4 : ℝ) * (N : ℝ)) * M ≤ (14 * (d : ℝ)) * M := h1.trans hB
      have h3 : (1 / 4 : ℝ) * (N : ℝ) ≤ 14 * (d : ℝ) := le_of_mul_le_mul_right h2 hMpos
      linarith only [h3]
    have hNR_280 : (N : ℝ) ≤ 280 * (d : ℝ) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith only [hNR_bound, hd0]
    exact_mod_cast hNR_280

end CslibFrontier.Computability.QueryComplexity
