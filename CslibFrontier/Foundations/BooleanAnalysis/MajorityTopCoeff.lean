module

public import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Top-Degree Fourier Coefficient Bounds for Odd Majority

This module proves the exact closed form and sharp Wallis-product lower bounds for the top-degree
Fourier coefficient of the odd-length Boolean majority function `majority (2 * m + 1)`:

* Exact formula: `Maj_{2m+1}^(univ)^2 = 4 / 4^(2m+1) * C(2m, m)^2`.
* Sharp Wallis lower bound: `6 / (π * (3 * (2m + 1) - 1)) ≤ Maj_{2m+1}^(univ)^2`.
* Strict asymptotic lower bound: `2 / (π * (2m + 1)) < Maj_{2m+1}^(univ)^2`.

## Main results

* `CslibFrontier.BooleanAnalysis.fourierCoeff_signVal_majority_univ_sq`
* `CslibFrontier.BooleanAnalysis.six_div_pi_le_fourierCoeff_signVal_majority_univ_sq`
* `CslibFrontier.BooleanAnalysis.two_div_pi_lt_fourierCoeff_signVal_majority_univ_sq`
* `CslibFrontier.BooleanAnalysis.fourierCoefficients_odd_majority`
-/

public section

namespace CslibFrontier.BooleanAnalysis

open Cslib Cslib.BitString Filter Finset Real
open scoped BigOperators Nat Topology

/-- Exact square of the top-degree Fourier coefficient of odd majority. -/
theorem fourierCoeff_signVal_majority_univ_sq (m : ℕ) :
    fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) univ ^ 2 =
      4 / (4 : ℝ) ^ (2 * m + 1) * ((2 * m).choose m : ℝ) ^ 2 := by
  have hcard : #(univ : Finset (Fin (2 * m + 1))) = 2 * m + 1 := by simp
  rw [fourierCoeff_signVal_majority_of_card_eq m m hcard]
  simp only [Nat.choose_self, Nat.cast_one, mul_one, div_one]
  rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul, div_pow,
    pow_succ, ← pow_mul, mul_comm m 2, pow_mul]
  field_simp
  rw [pow_succ (4 : ℝ) (2 * m), pow_mul (4 : ℝ) 2 m]
  ring

private theorem choose_div_four_pow_sq_mul_wallis (m : ℕ) :
    (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 * ((2 * m + 1 : ℝ) * Real.Wallis.W m) = 1 := by
  rw [Real.Wallis.W_eq_factorial_ratio m]
  have hch_nat : (2 * m).choose m * m ! * m ! = (2 * m)! := by
    simpa [show 2 * m - m = m by omega] using
      Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
  have hch : ((2 * m).choose m : ℝ) * (m ! : ℝ) * (m ! : ℝ) = ((2 * m)! : ℝ) := by
    exact_mod_cast hch_nat
  have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
  have h4' : (2 : ℝ) ^ (4 * m) = ((2 : ℝ) ^ (2 * m)) ^ 2 := by
    rw [← pow_mul]; congr 1; ring
  rw [h4, h4']
  have hfac1 : ((m ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfac2 : (((2 * m)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
  have h2m : (2 : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  calc ((2 * m).choose m : ℝ) ^ 2 * ((m ! : ℝ) ^ 4)
      = (((2 * m).choose m : ℝ) * (m ! : ℝ) * (m ! : ℝ)) ^ 2 := by ring
    _ = ((2 * m)! : ℝ) ^ 2 := by rw [hch]

private theorem wallis_scaled_le_pi_div_two (m : ℕ) :
    ((6 * (m : ℝ) + 3) / (6 * (m : ℝ) + 2)) * Real.Wallis.W m ≤ Real.pi / 2 := by
  let b : ℕ → ℝ := fun k => ((6 * (k : ℝ) + 3) / (6 * (k : ℝ) + 2)) * Real.Wallis.W k
  have hmono : Monotone b := monotone_nat_of_le_succ fun k => by
    dsimp only [b]
    rw [Real.Wallis.W_succ k]
    have hW : 0 < Real.Wallis.W k := Real.Wallis.W_pos k
    have h1 : (0 : ℝ) < 6 * (k : ℝ) + 2 := by positivity
    have h2 : (0 : ℝ) < 6 * ((k + 1 : ℕ) : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have h4 : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
    suffices h : (6 * (k : ℝ) + 3) / (6 * (k : ℝ) + 2) ≤
        (6 * ((k + 1 : ℕ) : ℝ) + 3) / (6 * ((k + 1 : ℕ) : ℝ) + 2) *
          ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3))) by
      calc (6 * (k : ℝ) + 3) / (6 * (k : ℝ) + 2) * Real.Wallis.W k
          ≤ _ * Real.Wallis.W k := mul_le_mul_of_nonneg_right h hW.le
        _ = _ := by ring
    push_cast
    rw [← sub_nonneg]
    have hden : (0 : ℝ) < (6 * (k : ℝ) + 2) * (6 * ((k : ℝ) + 1) + 2) *
        (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) := by positivity
    have hnum : (6 * ((k : ℝ) + 1) + 3) / (6 * ((k : ℝ) + 1) + 2) *
        ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3))) -
        (6 * (k : ℝ) + 3) / (6 * (k : ℝ) + 2) =
        (6 * (k : ℝ) * (2 * (k : ℝ) + 3)) /
          ((6 * (k : ℝ) + 2) * (6 * ((k : ℝ) + 1) + 2) *
            (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) := by
      field_simp; ring
    rw [hnum]; positivity
  have hratio : Tendsto (fun k : ℕ => (6 * (k : ℝ) + 3) / (6 * (k : ℝ) + 2)) atTop (𝓝 1) := by
    have hrew : (fun k : ℕ => (6 * (k : ℝ) + 3) / (6 * (k : ℝ) + 2)) =
        fun k : ℕ => 1 + 1 / (6 * (k : ℝ) + 2) := by
      funext k
      have hpos : (6 * (k : ℝ) + 2) ≠ 0 := by positivity
      field_simp; ring
    rw [hrew]
    have hadd : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / (6 * (k : ℝ) + 2)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 6)).atTop_add
          tendsto_const_nhds))
    simpa only [add_zero] using hadd
  have htend : Tendsto b atTop (𝓝 (Real.pi / 2)) := by
    simpa only [one_mul] using hratio.mul Real.Wallis.tendsto_W_nhds_pi_div_two
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨m, fun k hk => hmono hk⟩)

/-- Sharp lower bound `6 / (π * (3 * (2 * m + 1) - 1)) ≤ Maj_{2m+1}^(univ)^2`. -/
theorem six_div_pi_le_fourierCoeff_signVal_majority_univ_sq (m : ℕ) :
    6 / (Real.pi * (3 * ((2 * m + 1 : ℕ) : ℝ) - 1)) ≤
      fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) univ ^ 2 := by
  have htop : fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) univ ^ 2 =
      (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 := by
    rw [fourierCoeff_signVal_majority_univ_sq, div_pow, pow_succ, ← pow_mul, mul_comm m 2, pow_mul]
    field_simp
  rw [htop]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hW : 0 < Real.Wallis.W m := Real.Wallis.W_pos m
  have hprod := choose_div_four_pow_sq_mul_wallis m
  have hwallis := wallis_scaled_le_pi_div_two m
  have hden1 : (0 : ℝ) < 6 * (m : ℝ) + 2 := by positivity
  have hden2 : (0 : ℝ) < (2 * (m : ℝ) + 1) * Real.Wallis.W m := by positivity
  have hstep : (2 * (m : ℝ) + 1) * Real.Wallis.W m ≤
      Real.pi * (3 * ((2 * m + 1 : ℕ) : ℝ) - 1) / 6 := by
    have hmul : (6 * (m : ℝ) + 3) * Real.Wallis.W m ≤ (Real.pi / 2) * (6 * (m : ℝ) + 2) := by
      have := mul_le_mul_of_nonneg_right hwallis hden1.le
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hden1.ne'] at this
    push_cast; linarith
  have hinv : 6 / (Real.pi * (3 * ((2 * m + 1 : ℕ) : ℝ) - 1)) ≤
      ((2 * (m : ℝ) + 1) * Real.Wallis.W m)⁻¹ := by
    rw [show 6 / (Real.pi * (3 * ((2 * m + 1 : ℕ) : ℝ) - 1)) =
        (Real.pi * (3 * ((2 * m + 1 : ℕ) : ℝ) - 1) / 6)⁻¹ by field_simp]
    exact inv_anti₀ hden2 hstep
  have hsq_eq : (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 =
      ((2 * (m : ℝ) + 1) * Real.Wallis.W m)⁻¹ :=
    eq_inv_of_mul_eq_one_left hprod
  rw [hsq_eq]
  exact hinv

/-- Strict lower bound `2 / (π * (2 * m + 1)) < Maj_{2m+1}^(univ)^2`. -/
theorem two_div_pi_lt_fourierCoeff_signVal_majority_univ_sq (m : ℕ) :
    2 / (Real.pi * ((2 * m + 1 : ℕ) : ℝ)) <
      fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) univ ^ 2 := by
  refine lt_of_lt_of_le ?_ (six_div_pi_le_fourierCoeff_signVal_majority_univ_sq m)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hN : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hden : (0 : ℝ) < Real.pi * (3 * ((2 * m + 1 : ℕ) : ℝ) - 1) := by
    have : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * m)
    nlinarith
  rw [div_lt_div_iff₀ (mul_pos hpi hN) hden]
  nlinarith

/-- Combined Fourier characterization of odd majority: vanishing of even-degree coefficients,
exact top-degree squared coefficient, and sharp Wallis lower bounds. -/
theorem fourierCoefficients_odd_majority (m : ℕ) :
    (∀ S : Finset (Fin (2 * m + 1)), Even #S →
      fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S = 0) ∧
    fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) univ ^ 2 =
      4 / (4 : ℝ) ^ (2 * m + 1) * ((2 * m).choose m : ℝ) ^ 2 ∧
    6 / (Real.pi * (3 * ((2 * m + 1 : ℕ) : ℝ) - 1)) ≤
      fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) univ ^ 2 ∧
    2 / (Real.pi * ((2 * m + 1 : ℕ) : ℝ)) <
      fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) univ ^ 2 :=
  ⟨fun _ hS => fourierCoeff_signVal_majority_of_even m hS,
    fourierCoeff_signVal_majority_univ_sq m,
    six_div_pi_le_fourierCoeff_signVal_majority_univ_sq m,
    two_div_pi_lt_fourierCoeff_signVal_majority_univ_sq m⟩

end CslibFrontier.BooleanAnalysis
