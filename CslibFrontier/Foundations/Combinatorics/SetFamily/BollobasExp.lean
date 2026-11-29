module

public import CslibFrontier.Foundations.Combinatorics.SetFamily.Bollobas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Binomial Bound and Logarithmic Bollobás Corollary

This module proves the elementary upper bound `((a + b).choose a : ℝ) ≤ exp (2 * √(a * b))`
for natural numbers `a, b` and derives a logarithmic bound `log n / 2 ≤ √(kx * ky)` for finite
cross-disjoint set-pair families `(A i, B i)` using `Finset.sum_inv_choose_le_one_of_disjoint`.
-/

public section

namespace CslibFrontier.Combinatorics

open Finset

private theorem exp_two_sqrt_sub_one_ge {t : ℝ} (ht : 1 ≤ t) :
    1 + t ≤ Real.exp (2 * Real.sqrt t - 1) := by
  have hy : 0 ≤ 2 * Real.sqrt t - 1 := by
    have hsq : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht
    linarith
  have hexp := Real.sum_le_exp_of_nonneg hy 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hexp
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (by linarith)
  have hpoly : 1 + t ≤ 1 + (2 * Real.sqrt t - 1) + (2 * Real.sqrt t - 1) ^ 2 / 2 := by
    have hcalc : 1 + (2 * Real.sqrt t - 1) + (2 * Real.sqrt t - 1) ^ 2 / 2 =
        2 * (Real.sqrt t) ^ 2 + 1 / 2 := by ring
    rw [hcalc, hsq]
    linarith
  exact hpoly.trans hexp

/-- For all natural numbers `a, b`, `((a + b).choose a : ℝ) ≤ Real.exp (2 * Real.sqrt (a * b))`. -/
theorem choose_add_le_exp_two_sqrt (a b : ℕ) :
    (((a + b).choose a : ℕ) : ℝ) ≤ Real.exp (2 * Real.sqrt ((a : ℝ) * b)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  wlog hab : a ≤ b generalizing a b
  · have hba : b ≤ a := le_of_not_ge hab
    have h := this b a hb ha hba
    rw [Nat.add_comm b a] at h
    have hch : (a + b).choose b = (a + b).choose a := by
      have hs := Nat.choose_symm (Nat.le_add_right a b)
      rw [Nat.add_sub_cancel_left] at hs
      exact hs
    rw [hch] at h
    simpa [mul_comm] using h
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have ht : (1 : ℝ) ≤ (b : ℝ) / a := (one_le_div haR).mpr (by exact_mod_cast hab)
  set u : ℝ := (a : ℝ) / b
  have hu : 0 < u := div_pos haR hbR
  have hbinom : (((a + b).choose a : ℕ) : ℝ) * u ^ a ≤ (1 + u) ^ (a + b) := by
    have hsum := add_pow u (1 : ℝ) (a + b)
    have hterm' := Finset.single_le_sum
      (s := Finset.range (a + b + 1))
      (f := fun m => u ^ m * (1 : ℝ) ^ (a + b - m) * (((a + b).choose m : ℕ) : ℝ))
      (fun m _ => by positivity) (Finset.mem_range.mpr (by omega)) (a := a)
    simp only [one_pow, mul_one] at hterm'
    calc (((a + b).choose a : ℕ) : ℝ) * u ^ a
        = u ^ a * (((a + b).choose a : ℕ) : ℝ) := mul_comm _ _
      _ ≤ ∑ m ∈ Finset.range (a + b + 1),
            u ^ m * (1 : ℝ) ^ (a + b - m) * (((a + b).choose m : ℕ) : ℝ) := by
          simpa [one_pow, mul_one] using hterm'
      _ = (u + 1) ^ (a + b) := hsum.symm
      _ = (1 + u) ^ (a + b) := by ring
  have h1 : (1 + u) ^ b ≤ Real.exp (a : ℝ) := by
    have hle : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    calc (1 + u) ^ b ≤ (Real.exp u) ^ b := pow_le_pow_left₀ (by positivity) hle b
      _ = Real.exp (b * u) := by rw [← Real.exp_nat_mul, mul_comm]
      _ = Real.exp (a : ℝ) := by congr 1; simp [u]; field_simp [hbR.ne']
  have h2 : Real.exp 1 * (1 + u⁻¹) ≤ Real.exp (2 * Real.sqrt ((b : ℝ) / a)) := by
    have hle := exp_two_sqrt_sub_one_ge ht
    have hinv : u⁻¹ = (b : ℝ) / a := by simp [u]
    rw [hinv]
    calc Real.exp 1 * (1 + (b : ℝ) / a)
        ≤ Real.exp 1 * Real.exp (2 * Real.sqrt ((b : ℝ) / a) - 1) := by gcongr
      _ = Real.exp (1 + (2 * Real.sqrt ((b : ℝ) / a) - 1)) := (Real.exp_add _ _).symm
      _ = Real.exp (2 * Real.sqrt ((b : ℝ) / a)) := by ring_nf
  have hpow : (Real.exp 1 * (1 + u⁻¹)) ^ a ≤ Real.exp (2 * Real.sqrt ((a : ℝ) * b)) := by
    calc (Real.exp 1 * (1 + u⁻¹)) ^ a
        ≤ (Real.exp (2 * Real.sqrt ((b : ℝ) / a))) ^ a :=
          pow_le_pow_left₀ (by positivity) h2 a
      _ = Real.exp ((a : ℝ) * (2 * Real.sqrt ((b : ℝ) / a))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (2 * Real.sqrt ((a : ℝ) * b)) := by
          congr 1
          have hsqrt : (a : ℝ) * Real.sqrt ((b : ℝ) / a) = Real.sqrt ((a : ℝ) * b) := by
            calc (a : ℝ) * Real.sqrt ((b : ℝ) / a)
                = Real.sqrt ((a : ℝ) ^ 2) * Real.sqrt ((b : ℝ) / a) := by
                  rw [Real.sqrt_sq haR.le]
              _ = Real.sqrt ((a : ℝ) ^ 2 * ((b : ℝ) / a)) :=
                  (Real.sqrt_mul (sq_nonneg _) _).symm
              _ = Real.sqrt ((a : ℝ) * b) := by
                  congr 1
                  field_simp [haR.ne']
          linarith
  have hsplit : (1 + u) ^ (a + b) / u ^ a = (1 + u) ^ b * (1 + u⁻¹) ^ a := by
    have hfac : (1 + u) / u = 1 + u⁻¹ := by
      rw [add_div, div_self hu.ne', one_div, add_comm]
    rw [pow_add, mul_comm ((1 + u) ^ a), mul_div_assoc, ← div_pow, hfac]
  calc (((a + b).choose a : ℕ) : ℝ)
      ≤ (1 + u) ^ (a + b) / u ^ a := (le_div_iff₀ (pow_pos hu a)).mpr hbinom
    _ = (1 + u) ^ b * (1 + u⁻¹) ^ a := hsplit
    _ ≤ Real.exp (a : ℝ) * (1 + u⁻¹) ^ a := by gcongr
    _ = (Real.exp 1 * (1 + u⁻¹)) ^ a := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_one]
    _ ≤ Real.exp (2 * Real.sqrt ((a : ℝ) * b)) := hpow

/-- Logarithmic corollary of Bollobás's two-families inequality: if `(A i, B i)` are `n`
cross-disjoint finite set pairs with `|A i| ≤ kx` and `|B i| ≤ ky`, then
`Real.log n / 2 ≤ Real.sqrt (kx * ky)`. -/
theorem half_log_le_sqrt_of_bollobas {U : Type*} {n : ℕ}
    (hn : 0 < n) (A B : Fin n → Finset U) (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcross : ∀ i j, i ≠ j → ¬Disjoint (A i) (B j))
    {kx ky : ℕ} (hkx : ∀ i, (A i).card ≤ kx) (hky : ∀ i, (B i).card ≤ ky) :
    Real.log n / 2 ≤ Real.sqrt ((kx : ℝ) * ky) := by
  have hbol : ∑ i : Fin n,
      ((((A i).card + (B i).card).choose (A i).card : ℝ))⁻¹ ≤ (1 : ℝ) :=
    Finset.sum_inv_choose_le_one_of_disjoint
      (s := (Finset.univ : Finset (Fin n))) (fun i _ => hdisj i)
      (fun i _ j _ hij => hcross i j hij)
  have hterm (i : Fin n) :
      Real.exp (-(2 * Real.sqrt ((kx : ℝ) * ky))) ≤
        (((A i).card + (B i).card).choose (A i).card : ℝ)⁻¹ := by
    have hcpos : (0 : ℝ) < (((A i).card + (B i).card).choose (A i).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))
    have hle : (((A i).card + (B i).card).choose (A i).card : ℝ) ≤
        Real.exp (2 * Real.sqrt ((kx : ℝ) * ky)) := by
      refine (choose_add_le_exp_two_sqrt (A i).card (B i).card).trans ?_
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two)
      gcongr
      · exact hkx i
      · exact hky i
    rw [Real.exp_neg]
    exact inv_anti₀ hcpos hle
  have hsum : (n : ℝ) * Real.exp (-(2 * Real.sqrt ((kx : ℝ) * ky))) ≤ 1 := by
    calc (n : ℝ) * Real.exp (-(2 * Real.sqrt ((kx : ℝ) * ky)))
        = ∑ _i : Fin n, Real.exp (-(2 * Real.sqrt ((kx : ℝ) * ky))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, (((A i).card + (B i).card).choose (A i).card : ℝ)⁻¹ :=
          Finset.sum_le_sum fun i _ => hterm i
      _ ≤ 1 := hbol
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_le : (n : ℝ) ≤ Real.exp (2 * Real.sqrt ((kx : ℝ) * ky)) := by
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hsum
  have hlog : Real.log n ≤ 2 * Real.sqrt ((kx : ℝ) * ky) := by
    simpa only [Real.log_exp] using Real.log_le_log hnR hn_le
  linarith

end CslibFrontier.Combinatorics

end
