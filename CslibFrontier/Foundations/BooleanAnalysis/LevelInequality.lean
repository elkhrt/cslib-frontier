module

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
import CslibFrontier.Foundations.Analysis.LpNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Level-`ℓ` Fourier weight inequalities on the Boolean cube

This module proves Fourier-analytic identities and hypercontractive level-`ℓ` bounds on the
Boolean cube `{0, 1}^n`:

* `l2_dist_unif_eq_sum_fourierCoeff_sq`: the squared `L²` distance of a unit-sum function from
  the uniform distribution equals the sum of squares of its non-empty Fourier coefficients.
* `levelWeight_bound_of_support`: for any `{-1, 0, 1}`-valued function `f` whose support `A`
  satisfies `|A| ≥ 2^(n - c)` (`c > 0`), and any `1 ≤ ℓ ≤ 4c`,
  `(2^(2n) / |A|²) * levelWeight ℓ f ≤ (4 √2 c / ℓ)^ℓ`.
-/

public section

namespace CslibFrontier.BooleanAnalysis

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-- The squared `L²` distance of a unit-sum function on the Boolean cube from the uniform
distribution equals the sum of squares of its non-empty Fourier coefficients. -/
theorem l2_dist_unif_eq_sum_fourierCoeff_sq {k : ℕ} (p : (Fin k → Bool) → ℝ)
    (hsum : ∑ a : Fin k → Bool, p a = 1) :
    𝔼 a : Fin k → Bool, (p a - (2 ^ k : ℝ)⁻¹) ^ 2 =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅, fourierCoeff p S ^ 2 := by
  have hU : ∀ S : Finset (Fin k),
      fourierCoeff (fun a => p a - (2 ^ k : ℝ)⁻¹) S =
        if S = ∅ then 0 else fourierCoeff p S := by
    intro S
    rw [fourierCoeff_sub, fourierCoeff_const]
    by_cases hS : S = ∅
    · subst hS
      simp only [ite_true, fourierCoeff_empty, Fintype.expect_eq_sum_div_card, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, hsum, one_div, sub_self]
    · simp [hS]
  rw [Cslib.BitString.expect_sq_eq_sum_fourierCoeff_sq]
  simp_rw [hU]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ ∅)]
  have hsplit : ∑ S : Finset (Fin k), (if S = ∅ then (0 : ℝ) else fourierCoeff p S) ^ 2 =
      ∑ S : Finset (Fin k), (if S = ∅ then (0 : ℝ) else fourierCoeff p S ^ 2) :=
    Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  rw [hsplit]
  have := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin k)))
    (fun S => if S = ∅ then (0 : ℝ) else fourierCoeff p S ^ 2) (Finset.mem_univ ∅)
  simp only [ite_true, zero_add] at this
  have hcongr : ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
      (if S = ∅ then (0 : ℝ) else fourierCoeff p S ^ 2) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅, fourierCoeff p S ^ 2 :=
    Finset.sum_congr rfl fun S hS => by simp [Finset.ne_of_mem_erase hS]
  rw [← this, hcongr, Finset.sum_erase_eq_sub (Finset.mem_univ ∅)]

/-- **Hypercontractive level-`ℓ` Fourier weight bound**:
for `f : (Fin n → Bool) → {-1, 0, 1}` with support `A = {a | f a ≠ 0}` satisfying
`|A| ≥ 2^(n - c)` for real `c > 0`, and any `1 ≤ ℓ ≤ 4 * c`,
`(2^(2n) / |A|²) * levelWeight ℓ f ≤ (4 * √2 * c / ℓ)^ℓ`. -/
theorem levelWeight_bound_of_support {n ℓ : ℕ} (f : (Fin n → Bool) → ℝ)
    (hf : ∀ a, f a = -1 ∨ f a = 0 ∨ f a = 1)
    {c : ℝ} (hc : 0 < c)
    (hA : (2 : ℝ) ^ ((n : ℝ) - c) ≤ ((Finset.univ.filter fun a => f a ≠ 0).card : ℝ))
    (hℓ1 : 1 ≤ ℓ) (hℓc : (ℓ : ℝ) ≤ 4 * c) :
    let A := Finset.univ.filter fun a => f a ≠ 0
    ((2 : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) * levelWeight ℓ f ≤
      (4 * Real.sqrt 2 * c / (ℓ : ℝ)) ^ ℓ := by
  classical
  intro A
  have hApos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hA
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  set q : ℝ := (ℓ : ℝ) / (4 * c)
  have hqpos : 0 < q := div_pos hℓpos (by positivity)
  have hqle1 : q ≤ 1 := (div_le_one (by positivity)).2 hℓc
  set p : ℝ := 1 + q
  have hp1 : 1 ≤ p := by linarith
  have hp2 : p ≤ 2 := by linarith
  have hppos : 0 < p := by linarith
  set ρ : ℝ := Real.sqrt q
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg q
  have hρsq : ρ ^ 2 = q := Real.sq_sqrt hqpos.le
  have hhyper : lpNorm 2 (noiseOp ρ f) ≤ lpNorm p f :=
    Cslib.BitString.lpNorm_two_noiseOp_le hp1 hp2 hρ0 (by simp [ρ, p]) f
  have hhyper_sq : lpNorm 2 (noiseOp ρ f) ^ 2 ≤ lpNorm p f ^ 2 :=
    pow_le_pow_left₀ (by unfold lpNorm; positivity) hhyper 2
  have hlhs_eq : lpNorm 2 (noiseOp ρ f) ^ 2 = noiseStability (ρ ^ 2) f := by
    have h2 : lpNorm 2 (noiseOp ρ f) ^ 2 = 𝔼 x, noiseOp ρ f x ^ 2 := by
      unfold lpNorm
      have hnn : 0 ≤ 𝔼 x, |noiseOp ρ f x| ^ (2 : ℝ) :=
        Finset.expect_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero,
        Real.rpow_one]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [h2]
    simp_rw [sq]
    rw [← Cslib.BitString.expect_mul_noiseOp_mul ρ ρ f f, ← sq]
    rfl
  have hlevel_le : q ^ ℓ * levelWeight ℓ f ≤ lpNorm 2 (noiseOp ρ f) ^ 2 := by
    rw [hlhs_eq, hρsq, Cslib.BitString.noiseStability_eq_sum_levelWeight]
    by_cases hℓn : ℓ ≤ n
    · have hmem : ℓ ∈ Finset.range (Fintype.card (Fin n) + 1) := by
        rw [Fintype.card_fin, Finset.mem_range]; omega
      exact Finset.single_le_sum (f := fun k => q ^ k * levelWeight k f)
        (fun k _ => mul_nonneg (pow_nonneg hqpos.le k) (levelWeight_nonneg k f)) hmem
    · push Not at hℓn
      rw [levelWeight_eq_zero_of_card_lt (by simpa using hℓn) f, mul_zero]
      exact Finset.sum_nonneg fun k _ =>
        mul_nonneg (pow_nonneg hqpos.le k) (levelWeight_nonneg k f)
  have habsf : ∀ a : Fin n → Bool, |f a| ^ p = if a ∈ A then 1 else 0 := by
    intro a
    rcases hf a with h | h | h
    · have ha : a ∈ A := by simp [A, h]
      simp [ha, h]
    · have ha : a ∉ A := by simp [A, h]
      simp [ha, h, Real.zero_rpow hppos.ne']
    · have ha : a ∈ A := by simp [A, h]
      simp [ha, h]
  have hμA : (𝔼 a : Fin n → Bool, |f a| ^ p) = (A.card : ℝ) / (2 : ℝ) ^ n := by
    simp_rw [habsf]
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
  have hlp_sq : lpNorm p f ^ 2 = ((A.card : ℝ) / (2 : ℝ) ^ n) ^ (2 / p) := by
    unfold lpNorm
    rw [hμA, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat, inv_mul_eq_div]
  have hbound1 : levelWeight ℓ f ≤ ((A.card : ℝ) / (2 : ℝ) ^ n) ^ (2 / p) / q ^ ℓ := by
    rw [le_div_iff₀ (pow_pos hqpos ℓ), mul_comm]
    exact hlevel_le.trans (hhyper_sq.trans_eq hlp_sq)
  have hratio : (2 : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2 =
      ((A.card : ℝ) / (2 : ℝ) ^ n) ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      div_pow, inv_div, ← pow_mul, mul_comm n 2]
  have hexp_mul :
      ((2 : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) * ((A.card : ℝ) / (2 : ℝ) ^ n) ^ (2 / p) =
      ((2 : ℝ) ^ n / (A.card : ℝ)) ^ (2 * (1 - 1 / p)) := by
    rw [hratio, ← Real.rpow_add (by positivity), show -(2 : ℝ) + 2 / p = -(2 * (1 - 1 / p)) by ring,
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  have h2n_div_A : (2 : ℝ) ^ n / (A.card : ℝ) ≤ (2 : ℝ) ^ c := by
    rw [div_le_iff₀ hApos]
    calc (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
      _ = (2 : ℝ) ^ c * (2 : ℝ) ^ ((n : ℝ) - c) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
      _ ≤ (2 : ℝ) ^ c * (A.card : ℝ) := by gcongr
  have hexp_nonneg : 0 ≤ 2 * (1 - 1 / p) := by
    have : 1 / p ≤ 1 := (div_le_one hppos).2 hp1
    linarith
  have hexp_le : 2 * c * (1 - 1 / p) ≤ (ℓ : ℝ) / 2 := by
    have h1 : 1 - 1 / p = q / (1 + q) := by dsimp only [p]; field_simp; ring
    have h2 : q / (1 + q) ≤ q := div_le_self hqpos.le (by linarith)
    have h3 : 2 * c * q = (ℓ : ℝ) / 2 := by dsimp only [q]; field_simp; ring
    nlinarith
  calc ((2 : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) * levelWeight ℓ f
      ≤ ((2 : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) *
          (((A.card : ℝ) / (2 : ℝ) ^ n) ^ (2 / p) / q ^ ℓ) := by
        gcongr
    _ = (((2 : ℝ) ^ (2 * n) / (A.card : ℝ) ^ 2) * ((A.card : ℝ) / (2 : ℝ) ^ n) ^ (2 / p)) /
          q ^ ℓ := by ring
    _ = ((2 : ℝ) ^ n / (A.card : ℝ)) ^ (2 * (1 - 1 / p)) / q ^ ℓ := by rw [hexp_mul]
    _ ≤ ((2 : ℝ) ^ c) ^ (2 * (1 - 1 / p)) / q ^ ℓ := by
        gcongr
    _ = (2 : ℝ) ^ (2 * c * (1 - 1 / p)) / q ^ ℓ := by
        rw [← Real.rpow_mul two_pos.le]; congr 2; ring
    _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2) / q ^ ℓ :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le) (by positivity)
    _ = (Real.sqrt 2) ^ ℓ / q ^ ℓ := by
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) ℓ,
          ← Real.rpow_mul two_pos.le]
        congr 1; ring
    _ = (Real.sqrt 2 / q) ^ ℓ := (div_pow (Real.sqrt 2) q ℓ).symm
    _ = (4 * Real.sqrt 2 * c / (ℓ : ℝ)) ^ ℓ := by
        congr 1
        dsimp only [q]
        field_simp [hℓpos.ne', hc.ne']

end CslibFrontier.BooleanAnalysis
