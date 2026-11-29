module

public import CslibFrontier.Foundations.BooleanAnalysis.AC0Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.BiasDistribution
public import CslibFrontier.Probability.Concentration
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Stopped-Walk Forrelation Block Distribution

Constructs an explicit finite-sample Forrelation block distribution `forrBlockDist` on
`Bool × (Fin m → Bool) → Bool` via a stopped `t = (2^m)^5`-step Walsh–Hadamard random walk and
proves unconditionally under standard Lean axioms:

1. **Level-2 Fourier fooling** (`abs_expect_forrBlockDist_sub_uniform_le`): every bounded function
   `f : (ForrCoord m → Bool) → [-1, 1]` whose restrictions have level-2 Fourier `L₁` norm at most
   `L₂` satisfies `|𝔼_{D_m}[f] - 𝔼_U[f]| ≤ 4 * ε² / √(2^m) * L₂ + 128 / 2^m`.
2. **Forrelation correlation lower bound** (`expect_forrBlockDist_forrPhi_sq_ge`):
   `𝔼_{D_m}[Φ²] ≥ ε⁴ / 4`, whereas under the uniform distribution `𝔼_U[Φ²] = 1 / 2^m`
   (`expect_uniform_forrPhi_sq`) and on the all-zero input `Φ(0)² = 1 / 2^m`.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.ForrCoord`: block coordinates `Bool × (Fin m → Bool)`.
* `CslibFrontier.Foundations.BooleanAnalysis.forrPhi`: normalized Walsh–Hadamard Forrelation
  statistic `Φ(x, y)`.
* `CslibFrontier.Foundations.BooleanAnalysis.forrBlockDist`: stopped-walk Forrelation block
  distribution.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.abs_expect_forrBlockDist_sub_uniform_le`: `AC⁰`
  fooling via `L_{1, 2}`.
* `CslibFrontier.Foundations.BooleanAnalysis.expect_forrBlockDist_forrPhi_sq_ge`:
  `𝔼_{D_m}[Φ²] ≥ ε⁴ / 4`.
* `CslibFrontier.Foundations.BooleanAnalysis.expect_uniform_forrPhi_sq`: `𝔼_U[Φ²] = 1 / 2^m`.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset Cslib Cslib.BitString Cslib.Probability
open scoped BigOperators

/-! ### Stopped-Walk Forrelation Block Distribution -/

/-- Coordinates of a single Forrelation block of half-size `2^m`: `false` indexes the `x` half and
`true` indexes the `y` half. -/
abbrev ForrCoord (m : ℕ) := Bool × (Fin m → Bool)

/-- Number of steps in the single-block Forrelation walk: `t(m) = (2^m)^5`. -/
@[expose] def forrWalkSteps (m : ℕ) : ℕ := (2 ^ m) ^ 5

/-- Target walk variance parameter `ε(m) = 1 / (16 m)`. -/
@[expose] noncomputable def forrEps (m : ℕ) : ℝ := 1 / (16 * (m : ℝ))

/-- Step scale `ε_step(m) = ε(m) / ((2^m)^2 * √(2^m))`, satisfying
`ε_step(m)^2 = ε(m)^2 / forrWalkSteps m` and `ε_step(m) * √(2^m) = ε(m) / (2^m)^2`. -/
@[expose] noncomputable def forrStepScale (m : ℕ) : ℝ :=
  forrEps m / (((2 : ℝ) ^ m) ^ 2 * Real.sqrt ((2 : ℝ) ^ m))

theorem forrEps_pos {m : ℕ} (hm : 4 ≤ m) : 0 < forrEps m := by
  unfold forrEps; positivity

theorem forrStepScale_pos {m : ℕ} (hm : 4 ≤ m) : 0 < forrStepScale m := by
  unfold forrStepScale
  exact div_pos (forrEps_pos hm) (by positivity)

theorem forrStepScale_sq (m : ℕ) :
    forrStepScale m ^ 2 = forrEps m ^ 2 / (forrWalkSteps m : ℝ) := by
  unfold forrStepScale forrWalkSteps
  have h2m : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  rw [div_pow, mul_pow, Real.sq_sqrt h2m]
  push_cast
  ring

theorem forrStepScale_mul_sqrt (m : ℕ) :
    forrStepScale m * Real.sqrt ((2 : ℝ) ^ m) = forrEps m / ((2 : ℝ) ^ m) ^ 2 := by
  unfold forrStepScale
  have hne : Real.sqrt ((2 : ℝ) ^ m) ≠ 0 := by positivity
  field_simp [hne]

/-- One Walsh–Hadamard walk increment `Δ(u) : ForrCoord m → ℝ` driven by `u`. -/
noncomputable def forrStep (m : ℕ) (u : (Fin m → Bool) → Bool) : ForrCoord m → ℝ
  | (false, v) => forrStepScale m * signVal (u v)
  | (true, w) =>
      (forrStepScale m / Real.sqrt ((2 : ℝ) ^ m)) *
        ∑ v : Fin m → Bool, signVal (w ⬝ᵥ v) * signVal (u v)

/-- Deterministic entrywise bound: `|forrStep m u a| ≤ 1 / (2^m)^2` for all `m ≥ 4`. -/
theorem abs_forrStep_le {m : ℕ} (hm : 4 ≤ m) (u : (Fin m → Bool) → Bool) (a : ForrCoord m) :
    |forrStep m u a| ≤ 1 / ((2 : ℝ) ^ m) ^ 2 := by
  have heps_le : forrEps m ≤ 1 := by
    unfold forrEps
    have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [div_le_one (by linarith)]; linarith
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ m) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith
  rcases a with ⟨_ | _, v⟩
  · simp only [forrStep, abs_mul, abs_signVal, mul_one, abs_of_pos (forrStepScale_pos hm)]
    calc forrStepScale m
        ≤ forrStepScale m * Real.sqrt ((2 : ℝ) ^ m) :=
          le_mul_of_one_le_right (forrStepScale_pos hm).le hsq_ge1
      _ = forrEps m / ((2 : ℝ) ^ m) ^ 2 := forrStepScale_mul_sqrt m
      _ ≤ 1 / ((2 : ℝ) ^ m) ^ 2 := div_le_div_of_nonneg_right heps_le (by positivity)
  · have hscale_pos : 0 < forrStepScale m / Real.sqrt ((2 : ℝ) ^ m) :=
      div_pos (forrStepScale_pos hm) (Real.sqrt_pos.mpr (by positivity))
    simp only [forrStep, abs_mul, abs_of_pos hscale_pos]
    have hsum_le : |∑ x : Fin m → Bool, signVal (v ⬝ᵥ x) * signVal (u x)| ≤ (2 : ℝ) ^ m := by
      calc |∑ x : Fin m → Bool, signVal (v ⬝ᵥ x) * signVal (u x)|
          ≤ ∑ x : Fin m → Bool, |signVal (v ⬝ᵥ x) * signVal (u x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _x : Fin m → Bool, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun x _ => by simp [abs_mul]
        _ = (2 : ℝ) ^ m := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have hsqrt_div : ((2 : ℝ) ^ m) / Real.sqrt ((2 : ℝ) ^ m) = Real.sqrt ((2 : ℝ) ^ m) := by
      have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ m) := by positivity
      rw [div_eq_iff hpos.ne', Real.mul_self_sqrt (by positivity)]
    calc (forrStepScale m / Real.sqrt ((2 : ℝ) ^ m)) *
          |∑ x : Fin m → Bool, signVal (v ⬝ᵥ x) * signVal (u x)|
        ≤ (forrStepScale m / Real.sqrt ((2 : ℝ) ^ m)) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hsum_le hscale_pos.le
      _ = forrStepScale m * ((2 : ℝ) ^ m / Real.sqrt ((2 : ℝ) ^ m)) := by ring
      _ = forrEps m / ((2 : ℝ) ^ m) ^ 2 := by rw [hsqrt_div, forrStepScale_mul_sqrt]
      _ ≤ 1 / ((2 : ℝ) ^ m) ^ 2 := div_le_div_of_nonneg_right heps_le (by positivity)

/-- Negating all bits of `u` negates `forrStep m u`. -/
theorem forrStep_not (m : ℕ) (u : (Fin m → Bool) → Bool) (a : ForrCoord m) :
    forrStep m (fun v => !u v) a = -forrStep m u a := by
  rcases a with ⟨_ | _, v⟩
  · simp [forrStep, signVal_not]
  · simp only [forrStep, signVal_not, mul_neg, Finset.sum_neg_distrib, mul_neg]

/-- Odd moments of `forrStep m u` vanish identically under uniform `u`. -/
theorem expect_prod_forrStep_of_odd (m : ℕ) {A : Finset (ForrCoord m)} (hodd : Odd A.card) :
    Finset.univ.expect (fun u : (Fin m → Bool) → Bool => ∏ a ∈ A, forrStep m u a) = 0 := by
  let flip : ((Fin m → Bool) → Bool) ≃ ((Fin m → Bool) → Bool) :=
    { toFun := fun u v => !u v
      invFun := fun u v => !u v
      left_inv := fun u => funext fun v => Bool.not_not _
      right_inv := fun u => funext fun v => Bool.not_not _ }
  have hneg :
      Finset.univ.expect (fun u : (Fin m → Bool) → Bool => ∏ a ∈ A, forrStep m u a) =
      -Finset.univ.expect (fun u : (Fin m → Bool) → Bool => ∏ a ∈ A, forrStep m u a) := by
    rw [Finset.expect_eq_sum_div_card, ← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    rw [← Equiv.sum_comp flip]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [flip, Equiv.coe_fn_mk]
    simp_rw [forrStep_not, Finset.prod_neg, hodd.neg_one_pow, neg_one_mul]
  linarith

/-- Pairwise orthogonality of uniform signs on `(Fin m → Bool) → Bool`. -/
private theorem expect_signVal_mul_signVal_coord {α : Type*} [Fintype α] [DecidableEq α]
    (v₁ v₂ : α) :
    Finset.univ.expect (fun u : α → Bool => signVal (u v₁) * signVal (u v₂)) =
      if v₁ = v₂ then 1 else 0 := by
  by_cases h : v₁ = v₂
  · subst h
    simp [signVal_mul_self]
  · simp only [h, ↓reduceIte]
    let flip : (α → Bool) ≃ (α → Bool) :=
      { toFun := fun u => Function.update u v₁ (!u v₁)
        invFun := fun u => Function.update u v₁ (!u v₁)
        left_inv := fun u => funext fun v => by by_cases hv : v = v₁ <;> simp [hv]
        right_inv := fun u => funext fun v => by by_cases hv : v = v₁ <;> simp [hv] }
    have hneg :
        Finset.univ.expect (fun u : α → Bool => signVal (u v₁) * signVal (u v₂)) =
        -Finset.univ.expect (fun u : α → Bool => signVal (u v₁) * signVal (u v₂)) := by
      rw [Finset.expect_eq_sum_div_card, ← neg_div, ← Finset.sum_neg_distrib]
      congr 1
      rw [← Equiv.sum_comp flip]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [flip, Equiv.coe_fn_mk]
      rw [Function.update_self, Function.update_of_ne (Ne.symm h), signVal_not, neg_mul]
    linarith

/-- Exact second moment of `forrStep m u` on distinct coordinates `a ≠ b`:
vanishes on same-half pairs and equals `(forrStepScale m)^2 / √(2^m) * (-1)^{v ⬝ w}` on cross pairs.
-/
theorem expect_forrStep_mul {m : ℕ} (a b : ForrCoord m) (hab : a ≠ b) :
    Finset.univ.expect (fun u : (Fin m → Bool) → Bool => forrStep m u a * forrStep m u b) =
      match a, b with
      | (false, v), (true, w) =>
          (forrStepScale m ^ 2 / Real.sqrt ((2 : ℝ) ^ m)) * signVal (w ⬝ᵥ v)
      | (true, w), (false, v) =>
          (forrStepScale m ^ 2 / Real.sqrt ((2 : ℝ) ^ m)) * signVal (w ⬝ᵥ v)
      | _, _ => 0 := by
  rcases a with ⟨_ | _, v⟩ <;> rcases b with ⟨_ | _, w⟩
  · have hne : v ≠ w := fun h => hab (by rw [h])
    simp only [forrStep]
    calc Finset.univ.expect (fun u : (Fin m → Bool) → Bool => forrStepScale m * signVal (u v) *
            (forrStepScale m * signVal (u w)))
        = (forrStepScale m * forrStepScale m) *
            Finset.univ.expect (fun u : (Fin m → Bool) → Bool =>
              signVal (u v) * signVal (u w)) := by
          rw [Finset.mul_expect]
          refine Finset.expect_congr rfl fun u _ => by ring
      _ = 0 := by rw [expect_signVal_mul_signVal_coord, ite_eq_right hne, mul_zero]
  · simp only [forrStep]
    have hre (u : (Fin m → Bool) → Bool) :
        forrStepScale m * signVal (u v) *
          (forrStepScale m / Real.sqrt ((2 : ℝ) ^ m) *
            ∑ x : Fin m → Bool, signVal (w ⬝ᵥ x) * signVal (u x)) =
        (forrStepScale m ^ 2 / Real.sqrt ((2 : ℝ) ^ m)) *
          ∑ x : Fin m → Bool, signVal (w ⬝ᵥ x) * (signVal (u v) * signVal (u x)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hre, ← Finset.mul_expect, Finset.expect_sum_comm, ← Finset.mul_expect,
      expect_signVal_mul_signVal_coord, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  · simp only [forrStep]
    have hre (u : (Fin m → Bool) → Bool) :
        forrStepScale m / Real.sqrt ((2 : ℝ) ^ m) *
          (∑ x : Fin m → Bool, signVal (v ⬝ᵥ x) * signVal (u x)) *
          (forrStepScale m * signVal (u w)) =
        (forrStepScale m ^ 2 / Real.sqrt ((2 : ℝ) ^ m)) *
          ∑ x : Fin m → Bool, signVal (v ⬝ᵥ x) * (signVal (u w) * signVal (u x)) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hre, ← Finset.mul_expect, Finset.expect_sum_comm, ← Finset.mul_expect,
      expect_signVal_mul_signVal_coord, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  · have hne : v ≠ w := fun h => hab (by rw [h])
    simp only [forrStep]
    have hre (u : (Fin m → Bool) → Bool) :
        forrStepScale m / Real.sqrt ((2 : ℝ) ^ m) *
          (∑ x : Fin m → Bool, signVal (v ⬝ᵥ x) * signVal (u x)) *
          (forrStepScale m / Real.sqrt ((2 : ℝ) ^ m) *
            ∑ y : Fin m → Bool, signVal (w ⬝ᵥ y) * signVal (u y)) =
        (forrStepScale m / Real.sqrt ((2 : ℝ) ^ m)) ^ 2 *
          ∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
            signVal (v ⬝ᵥ x) * signVal (w ⬝ᵥ y) * (signVal (u x) * signVal (u y)) := by
      rw [show forrStepScale m / Real.sqrt ((2 : ℝ) ^ m) *
            (∑ x : Fin m → Bool, signVal (v ⬝ᵥ x) * signVal (u x)) *
            (forrStepScale m / Real.sqrt ((2 : ℝ) ^ m) *
              ∑ y : Fin m → Bool, signVal (w ⬝ᵥ y) * signVal (u y)) =
          (forrStepScale m / Real.sqrt ((2 : ℝ) ^ m)) ^ 2 *
            ((∑ x : Fin m → Bool, signVal (v ⬝ᵥ x) * signVal (u x)) *
              (∑ y : Fin m → Bool, signVal (w ⬝ᵥ y) * signVal (u y))) by ring,
        Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hre, ← Finset.mul_expect, Finset.expect_sum_comm, ← Finset.mul_expect,
      expect_signVal_mul_signVal_coord, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [Cslib.BitString.sum_signVal_dotProduct_mul_signVal_dotProduct, ite_eq_right hne, mul_zero]

/-- Upper bound on the level-2 moment of `2 * forrStep m u`:
for any 2-element subset `A`, `|𝔼_u[∏_{a ∈ A} (2 * forrStep m u a)]| ≤ 4 * ε² / (t * √(2^m))`. -/
theorem abs_expect_prod_two_forrStep_card_two {m : ℕ} {A : Finset (ForrCoord m)} (hA : A.card = 2) :
    |Finset.univ.expect (fun u : (Fin m → Bool) → Bool => ∏ a ∈ A, (2 * forrStep m u a))| ≤
      4 * forrEps m ^ 2 / ((forrWalkSteps m : ℝ) * Real.sqrt ((2 : ℝ) ^ m)) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA
  simp only [Finset.prod_pair hab]
  have hmul : Finset.univ.expect (fun u : (Fin m → Bool) → Bool =>
        2 * forrStep m u a * (2 * forrStep m u b)) =
      4 * Finset.univ.expect (fun u : (Fin m → Bool) → Bool =>
        forrStep m u a * forrStep m u b) := by
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun u _ => by ring
  rw [hmul, expect_forrStep_mul a b hab, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hbound : 4 * (forrStepScale m ^ 2 / Real.sqrt ((2 : ℝ) ^ m)) =
      4 * forrEps m ^ 2 / ((forrWalkSteps m : ℝ) * Real.sqrt ((2 : ℝ) ^ m)) := by
    rw [forrStepScale_sq]; ring
  rcases a with ⟨_ | _, v⟩ <;> rcases b with ⟨_ | _, w⟩
  · simp only [abs_zero, mul_zero]; positivity
  · rw [abs_mul, abs_signVal, mul_one, abs_of_nonneg (by positivity), hbound]
  · rw [abs_mul, abs_signVal, mul_one, abs_of_nonneg (by positivity), hbound]
  · simp only [abs_zero, mul_zero]; positivity

/-- One-step `AC⁰` fooling bound: for any `f : (ForrCoord m → Bool) → [-1, 1]`,
`S ∈ [-1/2, 1/2]^{ForrCoord m}`, and `L₂` bounding `L_{1, 2}` of every restriction of `f`,
`|𝔼_u[f̃(S + Δ(u)) - f̃(S)]| ≤ 4 * ε² / (t * √(2^m)) * L₂ + 128 / (2^m)^6`. -/
theorem abs_expect_multilinearEval_step_le {m : ℕ} (hm : 4 ≤ m)
    (f : (ForrCoord m → Bool) → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (L₂ : ℝ) (hL₂ : ∀ ρ : PartialAssignment (ForrCoord m),
      fourierL1Level (fun x => f (ρ.fill x)) 2 ≤ L₂)
    (S : ForrCoord m → ℝ) (hS : ∀ a, |S a| ≤ 1 / 2) :
    |Finset.univ.expect (fun u : (Fin m → Bool) → Bool =>
        multilinearEval f (fun a => S a + forrStep m u a) - multilinearEval f S)| ≤
      4 * forrEps m ^ 2 / ((forrWalkSteps m : ℝ) * Real.sqrt ((2 : ℝ) ^ m)) * L₂ +
        128 / ((2 : ℝ) ^ m) ^ 6 := by
  have h2S : ∀ a, |(2 : ℝ) * S a| ≤ 1 := fun a => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hS a]
  -- Rewrite each `u`-term via `multilinearEval_add_sub`, then commute `𝔼_u` inside `(J, y, A)`.
  have heq :
      Finset.univ.expect (fun u : (Fin m → Bool) → Bool =>
        multilinearEval f (fun a => S a + forrStep m u a) - multilinearEval f S) =
      ((2 : ℝ) ^ Fintype.card (ForrCoord m))⁻¹ * ∑ J : Finset (ForrCoord m),
        ∑ y : ForrCoord m → Bool, (biasPMF (fun a => 2 * S a) h2S y).toReal *
          ∑ A ∈ Finset.univ.filter (· ≠ ∅),
            Cslib.BitString.fourierCoeff (fun w => f ((PartialAssignment.outside J y).fill w)) A *
              Finset.univ.expect (fun u => ∏ a ∈ A, (2 * forrStep m u a)) := by
    simp_rw [multilinearEval_add_sub f S _ hS]
    rw [← Finset.mul_expect, Finset.expect_sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_expect, Finset.expect_sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun A _ => (Finset.mul_expect ..).symm
  -- Bound the inner `A`-sum uniformly for every `(J, y)`.
  let B_step : ℝ :=
    4 * forrEps m ^ 2 / ((forrWalkSteps m : ℝ) * Real.sqrt ((2 : ℝ) ^ m)) * L₂ +
      128 / ((2 : ℝ) ^ m) ^ 6
  have hinner (J : Finset (ForrCoord m)) (y : ForrCoord m → Bool) :
      |∑ A ∈ Finset.univ.filter (· ≠ ∅),
        Cslib.BitString.fourierCoeff (fun w => f ((PartialAssignment.outside J y).fill w)) A *
          Finset.univ.expect (fun u => ∏ a ∈ A, (2 * forrStep m u a))| ≤ B_step := by
    let h : (ForrCoord m → Bool) → ℝ := fun w => f ((PartialAssignment.outside J y).fill w)
    have hh : ∀ w, |h w| ≤ 1 := fun w => hf _
    have hcard_coord : Fintype.card (ForrCoord m) = 2 * 2 ^ m := by
      simp [ForrCoord]
    -- Group non-empty sets `A` by cardinality `k ∈ {1, ..., 2 * 2^m}`.
    have hgroup :
        ∑ A ∈ Finset.univ.filter (· ≠ ∅),
          |Cslib.BitString.fourierCoeff h A| *
            |Finset.univ.expect (fun u => ∏ a ∈ A, (2 * forrStep m u a))| =
        ∑ k ∈ Finset.Icc 1 (Fintype.card (ForrCoord m)),
          ∑ A ∈ (Finset.univ : Finset (ForrCoord m)).powersetCard k,
            |Cslib.BitString.fourierCoeff h A| *
              |Finset.univ.expect (fun u => ∏ a ∈ A, (2 * forrStep m u a))| := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · intro hne
          exact ⟨A.card, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne),
            Finset.card_le_univ A⟩, rfl⟩
        · rintro ⟨k, ⟨hk1, _⟩, rfl⟩
          exact Finset.card_pos.mp (by omega) |>.ne_empty
      · intro k₁ _ k₂ _ hne
        exact Finset.disjoint_left.mpr fun A h1 h2 =>
          hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    -- Bound each level `k`.
    have hk_odd (k : ℕ) (hodd : Odd k) :
        ∑ A ∈ (Finset.univ : Finset (ForrCoord m)).powersetCard k,
          |Cslib.BitString.fourierCoeff h A| *
            |Finset.univ.expect (fun u => ∏ a ∈ A, (2 * forrStep m u a))| = 0 := by
      refine Finset.sum_eq_zero fun A hA => ?_
      have hAc : A.card = k := (Finset.mem_powersetCard.mp hA).2
      have hprod_eq : (fun u : (Fin m → Bool) → Bool => ∏ a ∈ A, (2 * forrStep m u a)) =
          fun u => (2 : ℝ) ^ k * ∏ a ∈ A, forrStep m u a := by
        funext u; rw [Finset.prod_mul_distrib, Finset.prod_const, hAc]
      rw [hprod_eq, ← Finset.mul_expect, expect_prod_forrStep_of_odd m (hAc ▸ hodd),
        mul_zero, abs_zero, mul_zero]
    have hk_two :
        ∑ A ∈ (Finset.univ : Finset (ForrCoord m)).powersetCard 2,
          |Cslib.BitString.fourierCoeff h A| *
            |Finset.univ.expect (fun u => ∏ a ∈ A, (2 * forrStep m u a))| ≤
        4 * forrEps m ^ 2 / ((forrWalkSteps m : ℝ) * Real.sqrt ((2 : ℝ) ^ m)) * L₂ := by
      calc _ ≤ ∑ A ∈ (Finset.univ : Finset (ForrCoord m)).powersetCard 2,
              |Cslib.BitString.fourierCoeff h A| *
                (4 * forrEps m ^ 2 / ((forrWalkSteps m : ℝ) * Real.sqrt ((2 : ℝ) ^ m))) :=
            Finset.sum_le_sum fun A hA =>
              mul_le_mul_of_nonneg_left
                (abs_expect_prod_two_forrStep_card_two (Finset.mem_powersetCard.mp hA).2)
                (abs_nonneg _)
        _ = 4 * forrEps m ^ 2 / ((forrWalkSteps m : ℝ) * Real.sqrt ((2 : ℝ) ^ m)) *
              fourierL1Level h 2 := by
            rw [← Finset.sum_mul, mul_comm]; rfl
        _ ≤ 4 * forrEps m ^ 2 / ((forrWalkSteps m : ℝ) * Real.sqrt ((2 : ℝ) ^ m)) * L₂ :=
            mul_le_mul_of_nonneg_left (hL₂ (PartialAssignment.outside J y)) (by positivity)
    have hk_ge4 (k : ℕ) (hk4 : 4 ≤ k) :
        ∑ A ∈ (Finset.univ : Finset (ForrCoord m)).powersetCard k,
          |Cslib.BitString.fourierCoeff h A| *
            |Finset.univ.expect (fun u => ∏ a ∈ A, (2 * forrStep m u a))| ≤
        (64 / ((2 : ℝ) ^ m) ^ 6) * ((1 / 2 : ℝ) ^ (k - 4)) := by
      have hterm_le (A : Finset (ForrCoord m)) (hA : A.card = k) :
          |Finset.univ.expect (fun u => ∏ a ∈ A, (2 * forrStep m u a))| ≤
            (2 / ((2 : ℝ) ^ m) ^ 2) ^ k := by
        rw [Finset.expect_eq_sum_div_card]
        have hcard_pos : (0 : ℝ) < ((Finset.univ : Finset ((Fin m → Bool) → Bool)).card : ℝ) :=
          Nat.cast_pos.mpr Finset.univ_nonempty.card_pos
        rw [abs_div, abs_of_pos hcard_pos, div_le_iff₀ hcard_pos]
        calc |∑ u : (Fin m → Bool) → Bool, ∏ a ∈ A, (2 * forrStep m u a)|
            ≤ ∑ u : (Fin m → Bool) → Bool, |∏ a ∈ A, (2 * forrStep m u a)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _u : (Fin m → Bool) → Bool, (2 / ((2 : ℝ) ^ m) ^ 2) ^ k := by
              refine Finset.sum_le_sum fun u _ => ?_
              rw [Finset.abs_prod]
              calc ∏ a ∈ A, |2 * forrStep m u a|
                  ≤ ∏ _a ∈ A, (2 / ((2 : ℝ) ^ m) ^ 2) := by
                    gcongr with a _
                    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                      show (2 : ℝ) / ((2 : ℝ) ^ m) ^ 2 = 2 * (1 / ((2 : ℝ) ^ m) ^ 2) by ring]
                    linarith [abs_forrStep_le hm u a]
                _ = (2 / ((2 : ℝ) ^ m) ^ 2) ^ k := by rw [Finset.prod_const, hA]
          _ = (2 / ((2 : ℝ) ^ m) ^ 2) ^ k * _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hchoose_le : ((Fintype.card (ForrCoord m)).choose k : ℝ) ≤
          (2 * (2 : ℝ) ^ m) ^ k := by
        rw [hcard_coord]
        have hnat : (2 * 2 ^ m).choose k ≤ (2 * 2 ^ m) ^ k :=
          calc (2 * 2 ^ m).choose k
              ≤ (2 * 2 ^ m).choose k * k.factorial :=
                Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
            _ = (2 * 2 ^ m).descFactorial k := by
                rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
            _ ≤ (2 * 2 ^ m) ^ k := Nat.descFactorial_le_pow _ _
        exact_mod_cast hnat
      have hl1 : fourierL1Level h k ≤ Real.sqrt ((2 * (2 : ℝ) ^ m) ^ k) :=
        (fourierL1Level_le_sqrt_choose h hh k).trans (Real.sqrt_le_sqrt hchoose_le)
      set r : ℝ := Real.sqrt (2 * (2 : ℝ) ^ m) * (2 / ((2 : ℝ) ^ m) ^ 2)
      have hr_pow : Real.sqrt ((2 * (2 : ℝ) ^ m) ^ k) * (2 / ((2 : ℝ) ^ m) ^ 2) ^ k = r ^ k := by
        have hsqp : ∀ j : ℕ, Real.sqrt ((2 * (2 : ℝ) ^ m) ^ j) =
            Real.sqrt (2 * (2 : ℝ) ^ m) ^ j := by
          intro j
          induction j with
          | zero => simp
          | succ j ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
        rw [hsqp k, ← mul_pow]
      have h2m_ge : (16 : ℝ) ≤ (2 : ℝ) ^ m := by
        have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
        exact_mod_cast this
      have hr_sq : r ^ 2 = 8 / ((2 : ℝ) ^ m) ^ 3 := by
        dsimp only [r]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hne]; ring
      have hr_le_half : r ≤ 1 / 2 := by
        have hr_nn : 0 ≤ r := by positivity
        have hsq : r ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          rw [hr_sq]
          have hcube : (16 : ℝ) ^ 3 ≤ ((2 : ℝ) ^ m) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) h2m_ge 3
          rw [div_le_iff₀ (by positivity)]
          linarith
        nlinarith
      have hr4 : r ^ 4 = 64 / ((2 : ℝ) ^ m) ^ 6 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hr_sq]; ring
      calc _ ≤ ∑ A ∈ (Finset.univ : Finset (ForrCoord m)).powersetCard k,
              |Cslib.BitString.fourierCoeff h A| * (2 / ((2 : ℝ) ^ m) ^ 2) ^ k :=
            Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_left
              (hterm_le A (Finset.mem_powersetCard.mp hA).2) (abs_nonneg _)
        _ = fourierL1Level h k * (2 / ((2 : ℝ) ^ m) ^ 2) ^ k := (Finset.sum_mul ..).symm
        _ ≤ Real.sqrt ((2 * (2 : ℝ) ^ m) ^ k) * (2 / ((2 : ℝ) ^ m) ^ 2) ^ k :=
            mul_le_mul_of_nonneg_right hl1 (by positivity)
        _ = r ^ k := hr_pow
        _ = r ^ 4 * r ^ (k - 4) := by rw [← pow_add, Nat.add_sub_cancel' hk4]
        _ ≤ (64 / ((2 : ℝ) ^ m) ^ 6) * (1 / 2 : ℝ) ^ (k - 4) := by
            rw [hr4]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hr_le_half _) (by positivity)
    -- Sum levels `k = 1, 2, 3, ≥ 4`.
    have hgeom (N : ℕ) : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
      have h := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) N
      rw [h]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
      have hrew : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
      linarith
    have hsum_all :
        ∑ k ∈ Finset.Icc 1 (Fintype.card (ForrCoord m)),
          ∑ A ∈ (Finset.univ : Finset (ForrCoord m)).powersetCard k,
            |Cslib.BitString.fourierCoeff h A| *
              |Finset.univ.expect (fun u => ∏ a ∈ A, (2 * forrStep m u a))| ≤ B_step := by
      have hge4_sum :
          ∑ k ∈ Finset.Icc 4 (Fintype.card (ForrCoord m)),
            ∑ A ∈ (Finset.univ : Finset (ForrCoord m)).powersetCard k,
              |Cslib.BitString.fourierCoeff h A| *
                |Finset.univ.expect (fun u => ∏ a ∈ A, (2 * forrStep m u a))| ≤
          128 / ((2 : ℝ) ^ m) ^ 6 := by
        calc _ ≤ ∑ k ∈ Finset.Icc 4 (Fintype.card (ForrCoord m)),
                (64 / ((2 : ℝ) ^ m) ^ 6) * (1 / 2 : ℝ) ^ (k - 4) :=
              Finset.sum_le_sum fun k hk => hk_ge4 k (Finset.mem_Icc.mp hk).1
          _ = (64 / ((2 : ℝ) ^ m) ^ 6) *
                ∑ k ∈ Finset.Icc 4 (Fintype.card (ForrCoord m)), (1 / 2 : ℝ) ^ (k - 4) :=
              (Finset.mul_sum ..).symm
          _ = (64 / ((2 : ℝ) ^ m) ^ 6) *
                ∑ j ∈ Finset.range (Fintype.card (ForrCoord m) + 1 - 4), (1 / 2 : ℝ) ^ j := by
              congr 1
              refine Finset.sum_bij (fun k _ => k - 4)
                (fun k hk => Finset.mem_range.mpr (by
                  have := Finset.mem_Icc.mp hk; omega))
                (fun k₁ h₁ k₂ h₂ heq => by
                  have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
                (fun j hj => ⟨j + 4, Finset.mem_Icc.mpr ⟨by omega, by
                  have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
                (fun _ _ => rfl)
          _ ≤ (64 / ((2 : ℝ) ^ m) ^ 6) * 2 :=
              mul_le_mul_of_nonneg_left (hgeom _) (by positivity)
          _ = 128 / ((2 : ℝ) ^ m) ^ 6 := by ring
      have hcard_ge4 : 4 ≤ Fintype.card (ForrCoord m) := by
        rw [hcard_coord]
        have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
        omega
      have hIcc_split : Finset.Icc 1 (Fintype.card (ForrCoord m)) =
          insert 1 (insert 2 (insert 3 (Finset.Icc 4 (Fintype.card (ForrCoord m))))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), hk_odd 1 ⟨0, rfl⟩, hk_odd 3 ⟨1, rfl⟩]
      linarith
    calc |∑ A ∈ Finset.univ.filter (· ≠ ∅),
          Cslib.BitString.fourierCoeff h A *
            Finset.univ.expect (fun u => ∏ a ∈ A, (2 * forrStep m u a))|
        ≤ ∑ A ∈ Finset.univ.filter (· ≠ ∅),
            |Cslib.BitString.fourierCoeff h A *
              Finset.univ.expect (fun u => ∏ a ∈ A, (2 * forrStep m u a))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ A ∈ Finset.univ.filter (· ≠ ∅),
            |Cslib.BitString.fourierCoeff h A| *
              |Finset.univ.expect (fun u => ∏ a ∈ A, (2 * forrStep m u a))| := by
          refine Finset.sum_congr rfl fun _ _ => abs_mul _ _
      _ ≤ B_step := hgroup ▸ hsum_all
  -- Average `hinner` over `J` and `y ~ biasPMF (2 • S)`.
  rw [heq, abs_mul, abs_of_pos (by positivity)]
  have hsum_bias : ∑ y : ForrCoord m → Bool, (biasPMF (fun a => 2 * S a) h2S y).toReal = 1 := by
    have h1 := (biasPMF (fun a => 2 * S a) h2S).tsum_coe
    rw [tsum_fintype] at h1
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at h2
  calc ((2 : ℝ) ^ Fintype.card (ForrCoord m))⁻¹ *
        |∑ J : Finset (ForrCoord m),
          ∑ y : ForrCoord m → Bool, (biasPMF (fun a => 2 * S a) h2S y).toReal *
            ∑ A ∈ Finset.univ.filter (· ≠ ∅),
              Cslib.BitString.fourierCoeff
                  (fun w => f ((PartialAssignment.outside J y).fill w)) A *
                Finset.univ.expect (fun u => ∏ a ∈ A, (2 * forrStep m u a))|
      ≤ ((2 : ℝ) ^ Fintype.card (ForrCoord m))⁻¹ *
          ∑ J : Finset (ForrCoord m),
            ∑ y : ForrCoord m → Bool, (biasPMF (fun a => 2 * S a) h2S y).toReal * B_step := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hinner J y) ENNReal.toReal_nonneg
    _ = B_step := by
        have hinner_sum : ∑ y : ForrCoord m → Bool,
            (biasPMF (fun a => 2 * S a) h2S y).toReal * B_step = B_step := by
          rw [← Finset.sum_mul, hsum_bias, one_mul]
        simp_rw [hinner_sum, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
          inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ Fintype.card (ForrCoord m) ≠ 0), one_mul]

/-- The stopped random walk trajectory driven by `ω`. -/
noncomputable def forrWalkState (m : ℕ)
    (ω : (Fin (forrWalkSteps m) × (Fin m → Bool)) → Bool) : ℕ → ForrCoord m → ℝ
  | 0 => 0
  | r + 1 =>
    if hr : r < forrWalkSteps m ∧ ∀ a, |forrWalkState m ω r a| ≤ 1 / 2 then
      fun a => forrWalkState m ω r a + forrStep m (fun v => ω (⟨r, hr.1⟩, v)) a
    else
      forrWalkState m ω r

/-- The stopped walk stays strictly inside `[-1, 1]^{ForrCoord m}` deterministically. -/
theorem abs_forrWalkState_le_one {m : ℕ} (hm : 4 ≤ m)
    (ω : (Fin (forrWalkSteps m) × (Fin m → Bool)) → Bool) (r : ℕ) (a : ForrCoord m) :
    |forrWalkState m ω r a| ≤ 1 := by
  induction r with
  | zero => simp [forrWalkState]
  | succ r ih =>
    unfold forrWalkState
    split_ifs with hr
    · have h1 := hr.2 a
      have h2 := abs_forrStep_le hm (fun v => ω (⟨r, hr.1⟩, v)) a
      have h2m : (16 : ℝ) ≤ (2 : ℝ) ^ m := by
        have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm; exact_mod_cast this
      have hstep : 1 / ((2 : ℝ) ^ m) ^ 2 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      exact (abs_add_le _ _).trans (by linarith)
    · exact ih

/-- `forrWalkState m ω r` depends only on coordinates `(q, v)` with `q.1 < r`. -/
theorem forrWalkState_congr_lt {m : ℕ}
    {ω₁ ω₂ : (Fin (forrWalkSteps m) × (Fin m → Bool)) → Bool} {r : ℕ}
    (h : ∀ q : Fin (forrWalkSteps m), q.1 < r → ∀ v, ω₁ (q, v) = ω₂ (q, v)) :
    forrWalkState m ω₁ r = forrWalkState m ω₂ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hpre : forrWalkState m ω₁ r = forrWalkState m ω₂ r :=
      ih fun q hq => h q (Nat.lt_succ_of_lt hq)
    have hiff : (r < forrWalkSteps m ∧ ∀ a, |forrWalkState m ω₁ r a| ≤ 1 / 2) ↔
        (r < forrWalkSteps m ∧ ∀ a, |forrWalkState m ω₂ r a| ≤ 1 / 2) := by rw [hpre]
    unfold forrWalkState
    by_cases h1 : r < forrWalkSteps m ∧ ∀ a, |forrWalkState m ω₁ r a| ≤ 1 / 2
    · rw [dite_eq_left h1, dite_eq_left (hiff.mp h1)]
      funext a
      have hu : (fun v => ω₁ (⟨r, h1.1⟩, v)) = fun v => ω₂ (⟨r, (hiff.mp h1).1⟩, v) :=
        funext fun v => h ⟨r, h1.1⟩ (Nat.lt_succ_self r) v
      exact congrArg₂ (· + ·) (congrFun hpre a) (congrFun (congrArg (forrStep m) hu) a)
    · rw [dite_eq_right h1, dite_eq_right (mt hiff.mpr h1), hpre]

/-- The explicit finite-sample Forrelation block distribution `forrBlockDist m` on
`ForrCoord m → Bool`. -/
noncomputable def forrBlockDist (m : ℕ) (hm : 4 ≤ m) : PMF (ForrCoord m → Bool) :=
  (PMF.uniformOfFintype ((Fin (forrWalkSteps m) × (Fin m → Bool)) → Bool)).bind fun ω =>
    biasPMF (forrWalkState m ω (forrWalkSteps m)) (abs_forrWalkState_le_one hm ω (forrWalkSteps m))

/-- Expectation of any `f` under `forrBlockDist m` equals the uniform expectation over walk paths
of `multilinearEval f (forrWalkState m ω t)`. -/
theorem sum_forrBlockDist_mul {m : ℕ} (hm : 4 ≤ m) (f : (ForrCoord m → Bool) → ℝ) :
    ∑ x : ForrCoord m → Bool, (forrBlockDist m hm x).toReal * f x =
      Finset.univ.expect fun ω : (Fin (forrWalkSteps m) × (Fin m → Bool)) → Bool =>
        multilinearEval f (forrWalkState m ω (forrWalkSteps m)) := by
  unfold forrBlockDist
  rw [PMF.sum_bind_mul]
  simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    sum_biasPMF_mul]
  rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum, Finset.card_univ]

/-- **Single-block `AC⁰` fooling theorem**: for any `f : (ForrCoord m → Bool) → [-1, 1]` whose
restrictions all satisfy `L_{1, 2}(f ∘ ρ.fill) ≤ L₂`,
`|𝔼_{forrBlockDist m}[f] - 𝔼_U[f]| ≤ 4 * ε² / √(2^m) * L₂ + 128 / 2^m`. -/
theorem abs_expect_forrBlockDist_sub_uniform_le {m : ℕ} (hm : 4 ≤ m)
    (f : (ForrCoord m → Bool) → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (L₂ : ℝ) (hL₂ : ∀ ρ : PartialAssignment (ForrCoord m),
      fourierL1Level (fun x => f (ρ.fill x)) 2 ≤ L₂) :
    |∑ x : ForrCoord m → Bool, (forrBlockDist m hm x).toReal * f x - Finset.univ.expect f| ≤
      4 * forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m) * L₂ + 128 / (2 : ℝ) ^ m := by
  rw [sum_forrBlockDist_mul]
  set t := forrWalkSteps m
  -- Telescope from `r = 0` to `r = t`.
  have htele :
      Finset.univ.expect (fun ω => multilinearEval f (forrWalkState m ω t)) -
        Finset.univ.expect f =
      ∑ r ∈ Finset.range t,
        Finset.univ.expect (fun ω =>
          multilinearEval f (forrWalkState m ω (r + 1)) -
            multilinearEval f (forrWalkState m ω r)) := by
    rw [← Finset.expect_sum_comm]
    have hpt (ω : (Fin t × (Fin m → Bool)) → Bool) :
        ∑ r ∈ Finset.range t,
          (multilinearEval f (forrWalkState m ω (r + 1)) -
            multilinearEval f (forrWalkState m ω r)) =
        multilinearEval f (forrWalkState m ω t) - Finset.univ.expect f := by
      rw [Finset.sum_range_sub (fun r => multilinearEval f (forrWalkState m ω r)),
        forrWalkState, multilinearEval_zero]
    simp_rw [hpt, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  -- Bound each step `r < t` by conditioning on all coordinates except slice `r`.
  have hstep (r : ℕ) (hr : r < t) :
      |Finset.univ.expect (fun ω : (Fin t × (Fin m → Bool)) → Bool =>
        multilinearEval f (forrWalkState m ω (r + 1)) -
          multilinearEval f (forrWalkState m ω r))| ≤
      4 * forrEps m ^ 2 / ((t : ℝ) * Real.sqrt ((2 : ℝ) ^ m)) * L₂ +
        128 / ((2 : ℝ) ^ m) ^ 6 := by
    let Rest := {p : Fin t × (Fin m → Bool) // p.1.1 ≠ r} → Bool
    let Slice := (Fin m → Bool) → Bool
    let split : ((Fin t × (Fin m → Bool)) → Bool) ≃ Rest × Slice :=
      { toFun := fun ω => (fun p => ω p.1, fun v => ω (⟨r, hr⟩, v))
        invFun := fun rs p =>
          if hp : p.1.1 = r then rs.2 p.2 else rs.1 ⟨p, hp⟩
        left_inv := fun ω => funext fun ⟨q, v⟩ => by
          by_cases hq : q.1 = r
          · simp only [hq, ↓reduceDIte]
            congr 1; exact Prod.ext (Fin.ext hq.symm) rfl
          · simp [hq]
        right_inv := fun ⟨rest, u⟩ => Prod.ext
          (funext fun ⟨⟨q, v⟩, hq⟩ => by simp [hq])
          (funext fun v => by simp) }
    have hsplit_expect :
        Finset.univ.expect (fun ω : (Fin t × (Fin m → Bool)) → Bool =>
          multilinearEval f (forrWalkState m ω (r + 1)) -
            multilinearEval f (forrWalkState m ω r)) =
        Finset.univ.expect fun rest : Rest =>
          Finset.univ.expect fun u : Slice =>
            multilinearEval f (forrWalkState m (split.symm (rest, u)) (r + 1)) -
              multilinearEval f (forrWalkState m (split.symm (rest, u)) r) := by
      simp only [Finset.expect_eq_sum_div_card]
      rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
      simp only [Finset.card_univ, ← Finset.sum_div, div_div, ← Nat.cast_mul,
        mul_comm (Fintype.card Slice), ← Fintype.card_prod, Fintype.card_congr split]
    have hcardR_pos : (0 : ℝ) < ((Finset.univ : Finset Rest).card : ℝ) :=
      Nat.cast_pos.mpr Finset.univ_nonempty.card_pos
    rw [hsplit_expect, Finset.expect_eq_sum_div_card, abs_div,
      abs_of_pos hcardR_pos, div_le_iff₀ hcardR_pos]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcardR : (Finset.univ : Finset Rest).card •
        (4 * forrEps m ^ 2 / ((t : ℝ) * Real.sqrt ((2 : ℝ) ^ m)) * L₂ +
          128 / ((2 : ℝ) ^ m) ^ 6) =
        (4 * forrEps m ^ 2 / ((t : ℝ) * Real.sqrt ((2 : ℝ) ^ m)) * L₂ +
          128 / ((2 : ℝ) ^ m) ^ 6) * ((Finset.univ : Finset Rest).card : ℝ) := by
      rw [nsmul_eq_mul, mul_comm]
    rw [← hcardR, ← Finset.sum_const]
    refine Finset.sum_le_sum fun rest _ => ?_
    -- `forrWalkState m (split.symm (rest, u)) r` does not depend on `u`!
    let S₀ : ForrCoord m → ℝ := forrWalkState m (split.symm (rest, fun _ => false)) r
    have hSr_indep (u : Slice) :
        forrWalkState m (split.symm (rest, u)) r = S₀ :=
      forrWalkState_congr_lt fun q hq v => by
        simp [split, Nat.ne_of_lt hq]
    have hstep_val (u : Slice) :
        multilinearEval f (forrWalkState m (split.symm (rest, u)) (r + 1)) -
          multilinearEval f (forrWalkState m (split.symm (rest, u)) r) =
        if ∀ a, |S₀ a| ≤ 1 / 2 then
          multilinearEval f (fun a => S₀ a + forrStep m u a) - multilinearEval f S₀
        else 0 := by
      have hcond : (r < forrWalkSteps m ∧
            ∀ a, |forrWalkState m (split.symm (rest, u)) r a| ≤ 1 / 2) ↔
          ∀ a, |S₀ a| ≤ 1 / 2 := by
        rw [hSr_indep u]
        exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩
      have hsucc : forrWalkState m (split.symm (rest, u)) (r + 1) =
          if hc : r < forrWalkSteps m ∧
              ∀ a, |forrWalkState m (split.symm (rest, u)) r a| ≤ 1 / 2 then
            fun a => forrWalkState m (split.symm (rest, u)) r a +
              forrStep m (fun v => split.symm (rest, u) (⟨r, hc.1⟩, v)) a
          else forrWalkState m (split.symm (rest, u)) r := rfl
      rw [hsucc]
      by_cases hS : ∀ a, |S₀ a| ≤ 1 / 2
      · rw [dite_eq_left (hcond.mpr hS), ite_eq_left hS]
        have hu : (fun v => split.symm (rest, u) (⟨r, (hcond.mpr hS).1⟩, v)) = u :=
          funext fun v => by simp [split]
        rw [hu, hSr_indep u]
      · rw [dite_eq_right (mt hcond.mp hS), ite_eq_right hS, sub_self]
    simp_rw [hstep_val]
    by_cases hS : ∀ a, |S₀ a| ≤ 1 / 2
    · simp_rw [ite_eq_left hS]
      exact abs_expect_multilinearEval_step_le hm f hf L₂ hL₂ S₀ hS
    · simp_rw [ite_eq_right hS]
      rw [Finset.expect_const Finset.univ_nonempty, abs_zero]
      have hL₂_nn : 0 ≤ L₂ := (fourierL1Level_nonneg _ 2).trans (hL₂ PartialAssignment.empty)
      positivity
  rw [htele]
  calc |∑ r ∈ Finset.range t,
        Finset.univ.expect (fun ω =>
          multilinearEval f (forrWalkState m ω (r + 1)) -
            multilinearEval f (forrWalkState m ω r))|
      ≤ ∑ r ∈ Finset.range t,
          |Finset.univ.expect (fun ω =>
            multilinearEval f (forrWalkState m ω (r + 1)) -
              multilinearEval f (forrWalkState m ω r))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range t,
          (4 * forrEps m ^ 2 / ((t : ℝ) * Real.sqrt ((2 : ℝ) ^ m)) * L₂ +
            128 / ((2 : ℝ) ^ m) ^ 6) :=
        Finset.sum_le_sum fun r hr => hstep r (Finset.mem_range.mp hr)
    _ = 4 * forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m) * L₂ + 128 / (2 : ℝ) ^ m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have ht_pos : (0 : ℝ) < (t : ℝ) := by dsimp only [t, forrWalkSteps]; positivity
        have ht_val : (t : ℝ) = ((2 : ℝ) ^ m) ^ 5 := by
          dsimp only [t, forrWalkSteps]; push_cast; rfl
        have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
        rw [mul_add]
        congr 1
        · field_simp [ht_pos.ne']
        · rw [ht_val]; field_simp [h2m_ne]

/-! ### Stopping-Time Concentration and Forrelation Correlation Lower Bound -/

/-- The normalized Walsh–Hadamard Forrelation statistic
`Φ(w) = (1 / 2^m) ∑_{v, u} (1 / √(2^m)) (-1)^{u ⬝ v} (-1)^{x_v} (-1)^{y_u}`. -/
@[expose] noncomputable def forrPhi (m : ℕ) (w : ForrCoord m → Bool) : ℝ :=
  ((2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m))⁻¹ *
    ∑ v : Fin m → Bool, ∑ u : Fin m → Bool,
      signVal (u ⬝ᵥ v) * signVal (w (false, v)) * signVal (w (true, u))

theorem abs_forrPhi_le_one (m : ℕ) (w : ForrCoord m → Bool) : |forrPhi m w| ≤ 1 := by
  have hsq : forrPhi m w ^ 2 ≤ 1 := by
    unfold forrPhi
    rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hlindsey := Cslib.BitString.sq_sum_mul_signVal_dotProduct_le
      (fun u : Fin m → Bool => signVal (w (true, u)))
      (fun v : Fin m → Bool => signVal (w (false, v)))
    have hsum_eq :
        ∑ v : Fin m → Bool, ∑ u : Fin m → Bool,
          signVal (u ⬝ᵥ v) * signVal (w (false, v)) * signVal (w (true, u)) =
        ∑ u : Fin m → Bool, ∑ v : Fin m → Bool,
          signVal (w (true, u)) * signVal (w (false, v)) * signVal (u ⬝ᵥ v) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hsum_eq]
    have hones : (∑ u : Fin m → Bool, signVal (w (true, u)) ^ 2) = (2 : ℝ) ^ m ∧
        (∑ v : Fin m → Bool, signVal (w (false, v)) ^ 2) = (2 : ℝ) ^ m := by
      constructor <;> simp [sq, signVal_mul_self, Finset.sum_const, Fintype.card_bool]
    rw [hones.1, hones.2, Fintype.card_fin] at hlindsey
    have hden : (0 : ℝ) < ((2 : ℝ) ^ m) ^ 2 * (2 : ℝ) ^ m := by positivity
    rw [inv_mul_le_iff₀ hden, mul_one]
    linarith
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (forrPhi m w)]

/-- On the all-zero block `0`, `Φ(0)^2 = 1 / 2^m`. -/
theorem forrPhi_zero_sq (m : ℕ) : forrPhi m (fun _ => false) ^ 2 = 1 / (2 : ℝ) ^ m := by
  unfold forrPhi
  have hinner (v : Fin m → Bool) :
      ∑ u : Fin m → Bool, signVal (u ⬝ᵥ v) * signVal false * signVal false =
        if v = 0 then (2 : ℝ) ^ m else 0 := by
    have h1 : (∑ u : Fin m → Bool, signVal (u ⬝ᵥ v) * signVal false * signVal false) =
        ∑ u : Fin m → Bool, signVal (v ⬝ᵥ u) * signVal ((0 : Fin m → Bool) ⬝ᵥ u) := by
      refine Finset.sum_congr rfl fun u _ => by
        rw [dotProduct_comm, zero_dotProduct, Bool.zero_eq_false, signVal_false, mul_one, mul_one]
    rw [h1, Cslib.BitString.sum_signVal_dotProduct_mul_signVal_dotProduct, Fintype.card_fin]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hne]

/-- Under the uniform distribution on `ForrCoord m → Bool`, `𝔼_U[Φ^2] = 1 / 2^m`. -/
theorem expect_uniform_forrPhi_sq (m : ℕ) :
    Finset.univ.expect (fun w : ForrCoord m → Bool => forrPhi m w ^ 2) = 1 / (2 : ℝ) ^ m := by
  have hexp (w : ForrCoord m → Bool) :
      forrPhi m w ^ 2 =
        (((2 : ℝ) ^ m) ^ 3)⁻¹ *
          ∑ v₁ : Fin m → Bool, ∑ u₁ : Fin m → Bool,
            ∑ v₂ : Fin m → Bool, ∑ u₂ : Fin m → Bool,
              signVal (u₁ ⬝ᵥ v₁) * signVal (u₂ ⬝ᵥ v₂) *
                (signVal (w (false, v₁)) * signVal (w (false, v₂)) *
                  signVal (w (true, u₁)) * signVal (w (true, u₂))) := by
    unfold forrPhi
    rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt (by positivity),
      show ((2 : ℝ) ^ m) ^ 2 * (2 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 3 by ring]
    congr 1
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    refine Finset.sum_congr rfl fun v₂ _ => ?_
    refine Finset.sum_congr rfl fun u₂ _ => by ring
  have hquad (v₁ v₂ u₁ u₂ : Fin m → Bool) :
      Finset.univ.expect (fun w : ForrCoord m → Bool =>
        signVal (w (false, v₁)) * signVal (w (false, v₂)) *
          signVal (w (true, u₁)) * signVal (w (true, u₂))) =
        if v₁ = v₂ ∧ u₁ = u₂ then 1 else 0 := by
    by_cases hv : v₁ = v₂
    · subst hv
      simp only [signVal_mul_self, one_mul, true_and]
      have h1 := expect_signVal_mul_signVal_coord (α := ForrCoord m) (true, u₁) (true, u₂)
      simpa using h1
    · rw [ite_eq_right (fun h => hv h.1)]
      let flip : (ForrCoord m → Bool) ≃ (ForrCoord m → Bool) :=
        { toFun := fun w => Function.update w (false, v₁) (!w (false, v₁))
          invFun := fun w => Function.update w (false, v₁) (!w (false, v₁))
          left_inv := fun w => funext fun a => by by_cases ha : a = (false, v₁) <;> simp [ha]
          right_inv := fun w => funext fun a => by by_cases ha : a = (false, v₁) <;> simp [ha] }
      have hneg :
          Finset.univ.expect (fun w : ForrCoord m → Bool =>
            signVal (w (false, v₁)) * signVal (w (false, v₂)) *
              signVal (w (true, u₁)) * signVal (w (true, u₂))) =
          -Finset.univ.expect (fun w : ForrCoord m → Bool =>
            signVal (w (false, v₁)) * signVal (w (false, v₂)) *
              signVal (w (true, u₁)) * signVal (w (true, u₂))) := by
        rw [Finset.expect_eq_sum_div_card, ← neg_div, ← Finset.sum_neg_distrib]
        congr 1
        rw [← Equiv.sum_comp flip]
        refine Finset.sum_congr rfl fun w _ => ?_
        dsimp only [flip, Equiv.coe_fn_mk]
        have hne1 : ((false, v₂) : ForrCoord m) ≠ (false, v₁) := fun h => hv (by cases h; rfl)
        have hne2 : ((true, u₁) : ForrCoord m) ≠ (false, v₁) := by simp
        have hne3 : ((true, u₂) : ForrCoord m) ≠ (false, v₁) := by simp
        rw [Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2,
          Function.update_of_ne hne3, signVal_not]
        ring
      linarith
  simp_rw [hexp, ← Finset.mul_expect, Finset.expect_sum_comm, ← Finset.mul_expect, hquad]
  have hsum :
      ∑ v₁ : Fin m → Bool, ∑ u₁ : Fin m → Bool,
        ∑ v₂ : Fin m → Bool, ∑ u₂ : Fin m → Bool,
          signVal (u₁ ⬝ᵥ v₁) * signVal (u₂ ⬝ᵥ v₂) * (if v₁ = v₂ ∧ u₁ = u₂ then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ m) ^ 2 := by
    have h1 (v₁ u₁ : Fin m → Bool) :
        ∑ v₂ : Fin m → Bool, ∑ u₂ : Fin m → Bool,
          signVal (u₁ ⬝ᵥ v₁) * signVal (u₂ ⬝ᵥ v₂) * (if v₁ = v₂ ∧ u₁ = u₂ then (1 : ℝ) else 0) =
        1 := by
      rw [Finset.sum_eq_single v₁]
      · rw [Finset.sum_eq_single u₁]
        · simp [signVal_mul_self]
        · intro u₂ _ hu; simp [Ne.symm hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro v₂ _ hv
        exact Finset.sum_eq_zero fun u₂ _ => by simp [Ne.symm hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, sq]
  rw [hsum]
  have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hne]

/-- Expectation of `forrPhi` under `biasPMF z`. -/
theorem sum_biasPMF_mul_forrPhi {m : ℕ} (z : ForrCoord m → ℝ) (hz : ∀ a, |z a| ≤ 1) :
    ∑ w : ForrCoord m → Bool, (biasPMF z hz w).toReal * forrPhi m w =
      ((2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m))⁻¹ *
        ∑ v : Fin m → Bool, ∑ u : Fin m → Bool,
          signVal (u ⬝ᵥ v) * z (false, v) * z (true, u) := by
  unfold forrPhi
  have hre (w : ForrCoord m → Bool) :
      (biasPMF z hz w).toReal *
        (((2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m))⁻¹ *
          ∑ v : Fin m → Bool, ∑ u : Fin m → Bool,
            signVal (u ⬝ᵥ v) * signVal (w (false, v)) * signVal (w (true, u))) =
      ((2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m))⁻¹ *
        ∑ v : Fin m → Bool, ∑ u : Fin m → Bool,
          signVal (u ⬝ᵥ v) * ((biasPMF z hz w).toReal * chi ℝ {(false, v), (true, u)} w) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hne : ((false, v) : ForrCoord m) ≠ (true, u) := by simp
    have hchi : chi ℝ {(false, v), (true, u)} w =
        signVal (w (false, v)) * signVal (w (true, u)) := by
      rw [chi, Finset.prod_pair hne]
      cases w (false, v) <;> cases w (true, u) <;> simp
    rw [hchi]; ring
  simp_rw [hre, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum, sum_biasPMF_mul_chi]
  have hne : ((false, v) : ForrCoord m) ≠ (true, u) := by simp
  rw [Finset.prod_pair hne]; ring

/-- Exponential tail inequality: `2 ^ k ≤ Real.exp k` for all `k : ℕ`. -/
private theorem two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h1 k
    _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

/-- Unstopped partial sum of the first `r` walk steps. -/
private noncomputable def unstoppedSum (m : ℕ)
    (ω : (Fin (forrWalkSteps m) × (Fin m → Bool)) → Bool) (r : ℕ) (a : ForrCoord m) : ℝ :=
  ∑ q : Fin (forrWalkSteps m), if q.1 < r then forrStep m (fun v => ω (q, v)) a else 0

/-- If every prefix `r' < r` stays inside `[-1/2, 1/2]`, the stopped walk equals `unstoppedSum`. -/
private theorem forrWalkState_eq_unstoppedSum {m : ℕ}
    (ω : (Fin (forrWalkSteps m) × (Fin m → Bool)) → Bool) {r : ℕ} (hr : r ≤ forrWalkSteps m)
    (hgood : ∀ r' < r, ∀ a, |unstoppedSum m ω r' a| ≤ 1 / 2) :
    forrWalkState m ω r = unstoppedSum m ω r := by
  induction r with
  | zero =>
    funext a; simp [forrWalkState, unstoppedSum]
  | succ r ih =>
    have hprev := ih (Nat.le_of_succ_le hr) fun r' hr' => hgood r' (Nat.lt_succ_of_lt hr')
    unfold forrWalkState
    have hcond : r < forrWalkSteps m ∧ ∀ a, |forrWalkState m ω r a| ≤ 1 / 2 :=
      ⟨Nat.lt_of_succ_le hr, fun a => hprev ▸ hgood r (Nat.lt_succ_self r) a⟩
    rw [dite_eq_left hcond, hprev]
    funext a
    simp only [unstoppedSum]
    have hsingle : forrStep m (fun v => ω (⟨r, hcond.1⟩, v)) a =
        ∑ q : Fin (forrWalkSteps m),
          if q.1 = r then forrStep m (fun v => ω (q, v)) a else 0 := by
      rw [Finset.sum_eq_single ⟨r, hcond.1⟩]
      · simp
      · intro q _ hq; rw [ite_eq_right (fun h => hq (Fin.ext h))]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : q.1 < r
    · have h2 : q.1 < r + 1 := Nat.lt_succ_of_lt h1
      have h3 : q.1 ≠ r := Nat.ne_of_lt h1
      simp [h1, h2, h3]
    · by_cases h2 : q.1 = r
      · simp [h2]
      · have h3 : ¬ q.1 < r + 1 := by omega
        simp [h1, h2, h3]

/-- Uniform distribution on `ι → Bool` coincides with `PMF.pi` of uniform `Bool`s. -/
private theorem uniformOfFintype_fun_eq_pi (ι : Type*) [Fintype ι] [DecidableEq ι] :
    PMF.uniformOfFintype (ι → Bool) = PMF.pi (fun _ : ι => PMF.uniformOfFintype Bool) := by
  ext ω
  simp [PMF.uniformOfFintype_apply, PMF.pi_apply, Fintype.card_bool,
    Finset.prod_const, ENNReal.inv_pow]

/-- Hoeffding tail bound on a single `(r, a)` stopping event:
`Pr_ω[|unstoppedSum m ω r a| ≥ 1/2] ≤ 2 * exp(-32 * m^2)`. -/
private theorem prob_abs_unstoppedSum_ge_half {m : ℕ} (hm : 4 ≤ m)
    (r : ℕ) (a : ForrCoord m) :
    ((PMF.uniformOfFintype ((Fin (forrWalkSteps m) × (Fin m → Bool)) → Bool)).toOuterMeasure
      {ω | (1 / 2 : ℝ) ≤ |unstoppedSum m ω r a|}).toReal ≤
        2 * Real.exp (-32 * (m : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hden_eq : -2 * (1 / 2 : ℝ) ^ 2 / (4 * forrEps m ^ 2) = -32 * (m : ℝ) ^ 2 := by
    unfold forrEps; field_simp [hm_pos.ne']; ring
  rcases a with ⟨_ | _, v⟩
  · -- Coordinate `(false, v)`: project onto the `t` independent coins `(q, v)`.
    let P_all := PMF.uniformOfFintype ((Fin (forrWalkSteps m) × (Fin m → Bool)) → Bool)
    let P_sl := PMF.pi (fun _ : Fin (forrWalkSteps m) => PMF.uniformOfFintype Bool)
    let proj : ((Fin (forrWalkSteps m) × (Fin m → Bool)) → Bool) →
        (Fin (forrWalkSteps m) → Bool) := fun ω q => ω (q, v)
    have hmap_eq : P_all.map proj = P_sl := by
      rw [show P_all = PMF.pi (fun _ : Fin (forrWalkSteps m) × (Fin m → Bool) =>
            PMF.uniformOfFintype Bool) from
          uniformOfFintype_fun_eq_pi (Fin (forrWalkSteps m) × (Fin m → Bool))]
      ext z
      rw [PMF.map_apply, tsum_fintype]
      have hcard_fib :
          (Finset.univ.filter fun ω : (Fin (forrWalkSteps m) × (Fin m → Bool)) → Bool =>
            z = proj ω).card = 2 ^ (forrWalkSteps m * (2 ^ m - 1)) := by
        let Rest := {p : Fin (forrWalkSteps m) × (Fin m → Bool) // p.2 ≠ v} → Bool
        have hbij : (Finset.univ.filter fun ω => z = proj ω).card =
            (Finset.univ : Finset Rest).card := by
          refine Finset.card_bij (fun ω _ p => ω p.1) (fun _ _ => Finset.mem_univ _)
            (fun ω₁ h₁ ω₂ h₂ heq => funext fun ⟨q, u⟩ => by
              by_cases hu : u = v
              · subst hu
                have e1 := congrFun (Finset.mem_filter.mp h₁).2 q
                have e2 := congrFun (Finset.mem_filter.mp h₂).2 q
                exact e1.symm.trans e2
              · exact congrFun heq ⟨(q, u), hu⟩)
            (fun rest _ => ⟨fun p => if hp : p.2 = v then z p.1 else rest ⟨p, hp⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun q => by simp [proj]⟩,
              funext fun ⟨p, hp⟩ => by simp [hp]⟩)
        rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
        congr 1
        have hsub : Fintype.card {p : Fin (forrWalkSteps m) × (Fin m → Bool) // p.2 ≠ v} =
            forrWalkSteps m * (2 ^ m - 1) := by
          rw [Fintype.card_subtype]
          have hflt : (Finset.univ.filter fun p : Fin (forrWalkSteps m) × (Fin m → Bool) =>
              p.2 ≠ v) = (Finset.univ : Finset (Fin (forrWalkSteps m))) ×ˢ
                ((Finset.univ : Finset (Fin m → Bool)).erase v) := by
            ext ⟨q, u⟩; simp
          rw [hflt, Finset.card_product, Finset.card_univ, Fintype.card_fin,
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        exact hsub
      trans (∑ ω : (Fin (forrWalkSteps m) × (Fin m → Bool)) → Bool,
          if z = proj ω then ((2 : ENNReal) ^ (forrWalkSteps m * 2 ^ m))⁻¹ else 0)
      · refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : z = proj ω
        · simp [h, PMF.pi_apply, PMF.uniformOfFintype_apply, Finset.prod_const,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ENNReal.inv_pow]
        · simp [h]
      rw [← Finset.sum_filter, Finset.sum_const, hcard_fib, nsmul_eq_mul]
      simp only [P_sl, PMF.pi_apply, PMF.uniformOfFintype_apply, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Fintype.card_bool, ENNReal.inv_pow]
      have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hsplit : forrWalkSteps m * 2 ^ m =
          forrWalkSteps m * (2 ^ m - 1) + forrWalkSteps m := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel h2m_pos]
      rw [hsplit, pow_add, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
        ENNReal.mul_inv_cancel (by norm_num) (by simp), one_pow, one_mul]
    let score : Fin (forrWalkSteps m) → Bool → ℝ := fun q b =>
      if q.1 < r then forrStepScale m * (1 + signVal b) else 0
    have hscore : ∀ q b, b ∈ (PMF.uniformOfFintype Bool).support →
        score q b ∈ Set.Icc 0 (2 * forrStepScale m) := fun q b _ => by
      dsimp only [score]; have hs := (forrStepScale_pos hm).le
      split_ifs
      · cases b <;>
          simp only [signVal_false, signVal_true, Set.mem_Icc] <;> constructor <;> linarith
      · exact ⟨le_rfl, by linarith⟩
    have hhoeff := PMF.pi_sum_abs_sub_mean_ge
      (fun _ : Fin (forrWalkSteps m) => PMF.uniformOfFintype Bool) score
      (bound := 2 * forrStepScale m) (ε := 1 / 2)
      (by linarith [forrStepScale_pos hm]) hscore (by norm_num)
    have hmean (q : Fin (forrWalkSteps m)) :
        ∑ b : Bool, (PMF.uniformOfFintype Bool b).toReal * score q b =
          if q.1 < r then forrStepScale m else 0 := by
      rw [Fintype.sum_bool]
      dsimp only [score]
      split_ifs <;> simp [PMF.uniformOfFintype_apply]
      ring
    have hevent_eq : ∀ ω,
        ((1 / 2 : ℝ) ≤ |unstoppedSum m ω r (false, v)|) ↔
          ((1 / 2 : ℝ) ≤ |(∑ q, score q (proj ω q)) -
            ∑ q, ∑ b, (PMF.uniformOfFintype Bool b).toReal * score q b|) := fun ω => by
      simp_rw [hmean]
      have hdiff : (∑ q : Fin (forrWalkSteps m), score q (proj ω q)) -
            (∑ q : Fin (forrWalkSteps m), if q.1 < r then forrStepScale m else 0) =
          unstoppedSum m ω r (false, v) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        dsimp only [score, proj, forrStep]
        split_ifs <;> ring
      rw [hdiff]
    have hmeas : P_all.toOuterMeasure {ω | (1 / 2 : ℝ) ≤ |unstoppedSum m ω r (false, v)|} =
        P_sl.toOuterMeasure {z | (1 / 2 : ℝ) ≤ |(∑ q, score q (z q)) -
          ∑ q, ∑ b, (PMF.uniformOfFintype Bool b).toReal * score q b|} := by
      rw [← hmap_eq, PMF.toOuterMeasure_map_apply]
      congr 1; ext ω; exact hevent_eq ω
    rw [hmeas]
    refine hhoeff.trans (le_of_eq ?_)
    congr 1
    rw [Fintype.card_fin, mul_pow, forrStepScale_sq]
    have ht_ne : (forrWalkSteps m : ℝ) ≠ 0 := by unfold forrWalkSteps; positivity
    have heq2 : (forrWalkSteps m : ℝ) * (2 ^ 2 * (forrEps m ^ 2 / (forrWalkSteps m : ℝ))) =
        4 * forrEps m ^ 2 := by field_simp [ht_ne]; ring
    rw [heq2, hden_eq]
  · -- Coordinate `(true, v)`: sum of `t * 2^m` independent bounded coins directly on `P_all`!
    let P_all := PMF.pi (fun _ : Fin (forrWalkSteps m) × (Fin m → Bool) =>
      PMF.uniformOfFintype Bool)
    rw [uniformOfFintype_fun_eq_pi]
    let c : ℝ := forrStepScale m / Real.sqrt ((2 : ℝ) ^ m)
    have hc_pos : 0 < c := div_pos (forrStepScale_pos hm) (by positivity)
    let score : (Fin (forrWalkSteps m) × (Fin m → Bool)) → Bool → ℝ := fun p b =>
      if p.1.1 < r then c * (1 + signVal (v ⬝ᵥ p.2) * signVal b) else 0
    have hscore : ∀ p b, b ∈ (PMF.uniformOfFintype Bool).support →
        score p b ∈ Set.Icc 0 (2 * c) := fun p b _ => by
      dsimp only [score]
      split_ifs
      · cases v ⬝ᵥ p.2 <;> cases b <;> simp only [signVal_false, signVal_true, Set.mem_Icc] <;>
          constructor <;> linarith
      · exact ⟨le_rfl, by linarith⟩
    have hhoeff := PMF.pi_sum_abs_sub_mean_ge
      (fun _ : Fin (forrWalkSteps m) × (Fin m → Bool) => PMF.uniformOfFintype Bool) score
      (bound := 2 * c) (ε := 1 / 2) (by linarith) hscore (by norm_num)
    have hmean (p : Fin (forrWalkSteps m) × (Fin m → Bool)) :
        ∑ b : Bool, (PMF.uniformOfFintype Bool b).toReal * score p b =
          if p.1.1 < r then c else 0 := by
      rw [Fintype.sum_bool]
      dsimp only [score]
      split_ifs
      · cases v ⬝ᵥ p.2 <;> simp [PMF.uniformOfFintype_apply] <;> ring
      · simp
    have hevent_eq :
        {ω : (Fin (forrWalkSteps m) × (Fin m → Bool)) → Bool |
          (1 / 2 : ℝ) ≤ |unstoppedSum m ω r (true, v)|} =
        {ω | (1 / 2 : ℝ) ≤ |(∑ p, score p (ω p)) -
          ∑ p, ∑ b, (PMF.uniformOfFintype Bool b).toReal * score p b|} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      simp_rw [hmean]
      have hdiff :
          (∑ p : Fin (forrWalkSteps m) × (Fin m → Bool), score p (ω p)) -
            (∑ p : Fin (forrWalkSteps m) × (Fin m → Bool), if p.1.1 < r then c else 0) =
          unstoppedSum m ω r (true, v) := by
        rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => ?_
        dsimp only [score, forrStep, c]
        by_cases hq : q.1 < r
        · simp only [hq, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
        · simp [hq]
      rw [hdiff]
    rw [hevent_eq]
    refine hhoeff.trans (le_of_eq ?_)
    congr 1
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    dsimp only [c]
    rw [mul_pow, div_pow (forrStepScale m), forrStepScale_sq, Real.sq_sqrt (by positivity)]
    push_cast
    have ht_ne : (forrWalkSteps m : ℝ) ≠ 0 := by unfold forrWalkSteps; positivity
    have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    have heq2 : (forrWalkSteps m : ℝ) * (2 : ℝ) ^ m *
        (2 ^ 2 * (forrEps m ^ 2 / (forrWalkSteps m : ℝ) / (2 : ℝ) ^ m)) = 4 * forrEps m ^ 2 := by
      field_simp [ht_ne, h2m_ne]; ring
    rw [heq2, hden_eq]

/-- **Correlation lower bound for `forrBlockDist`**: for all `m ≥ 4`,
`𝔼_{forrBlockDist m}[Φ^2] ≥ (forrEps m)^4 / 4`. -/
theorem expect_forrBlockDist_forrPhi_sq_ge {m : ℕ} (hm : 4 ≤ m) :
    forrEps m ^ 4 / 4 ≤
      ∑ w : ForrCoord m → Bool, (forrBlockDist m hm w).toReal * forrPhi m w ^ 2 := by
  -- Step 1: by Cauchy–Schwarz / Jensen, `(𝔼[Φ])^2 ≤ 𝔼[Φ^2]`.
  suffices hmean : forrEps m ^ 2 / 2 ≤
      ∑ w : ForrCoord m → Bool, (forrBlockDist m hm w).toReal * forrPhi m w by
    have hsum1 : ∑ w : ForrCoord m → Bool, (forrBlockDist m hm w).toReal = 1 := by
      have h1 := (forrBlockDist m hm).tsum_coe
      rw [tsum_fintype] at h1
      have h2 := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at h2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ForrCoord m → Bool))
      (fun w => Real.sqrt (forrBlockDist m hm w).toReal)
      (fun w => Real.sqrt (forrBlockDist m hm w).toReal * forrPhi m w)
    have hlhs : (∑ w : ForrCoord m → Bool,
          Real.sqrt (forrBlockDist m hm w).toReal *
            (Real.sqrt (forrBlockDist m hm w).toReal * forrPhi m w)) =
        ∑ w : ForrCoord m → Bool, (forrBlockDist m hm w).toReal * forrPhi m w := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hrhs1 : (∑ w : ForrCoord m → Bool, Real.sqrt (forrBlockDist m hm w).toReal ^ 2) = 1 := by
      simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]; exact hsum1
    have hrhs2 : (∑ w : ForrCoord m → Bool,
          (Real.sqrt (forrBlockDist m hm w).toReal * forrPhi m w) ^ 2) =
        ∑ w : ForrCoord m → Bool, (forrBlockDist m hm w).toReal * forrPhi m w ^ 2 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
    have hsq : (forrEps m ^ 2 / 2) ^ 2 ≤
        (∑ w : ForrCoord m → Bool, (forrBlockDist m hm w).toReal * forrPhi m w) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmean 2
    linarith [show (forrEps m ^ 2 / 2) ^ 2 = forrEps m ^ 4 / 4 by ring]
  -- Step 2: compute `𝔼_{forrBlockDist}[Φ]` by comparing `forrWalkState` with `unstoppedSum`.
  set t := forrWalkSteps m
  let Ω := (Fin t × (Fin m → Bool)) → Bool
  let quad (z : ForrCoord m → ℝ) : ℝ :=
    ((2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m))⁻¹ *
      ∑ v : Fin m → Bool, ∑ u : Fin m → Bool,
        signVal (u ⬝ᵥ v) * z (false, v) * z (true, u)
  have hexp_eq :
      ∑ w : ForrCoord m → Bool, (forrBlockDist m hm w).toReal * forrPhi m w =
      Finset.univ.expect fun ω : Ω => quad (forrWalkState m ω t) := by
    unfold forrBlockDist
    rw [PMF.sum_bind_mul]
    simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      sum_biasPMF_mul_forrPhi]
    rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum, Finset.card_univ]
  rw [hexp_eq]
  -- Exact mean of `quad (unstoppedSum m ω t)` is `forrEps m ^ 2`.
  have hunst_mean :
      Finset.univ.expect (fun ω : Ω => quad (unstoppedSum m ω t)) = forrEps m ^ 2 := by
    have hpair (v u : Fin m → Bool) :
        Finset.univ.expect (fun ω : Ω =>
          unstoppedSum m ω t (false, v) * unstoppedSum m ω t (true, u)) =
        (forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m)) * signVal (u ⬝ᵥ v) := by
      have hexpand (ω : Ω) :
          unstoppedSum m ω t (false, v) * unstoppedSum m ω t (true, u) =
          ∑ q₁ : Fin t, ∑ q₂ : Fin t,
            forrStep m (fun x => ω (q₁, x)) (false, v) *
              forrStep m (fun x => ω (q₂, x)) (true, u) := by
        unfold unstoppedSum
        have hlt : ∀ q : Fin (forrWalkSteps m), (q : ℕ) < t := fun q => q.isLt
        simp only [hlt, ↓reduceIte]
        rw [Finset.sum_mul_sum]
      simp_rw [hexpand, Finset.expect_sum_comm]
      have hterm (q₁ q₂ : Fin t) :
          Finset.univ.expect (fun ω : Ω =>
            forrStep m (fun x => ω (q₁, x)) (false, v) *
              forrStep m (fun x => ω (q₂, x)) (true, u)) =
          if q₁ = q₂ then
            (forrStepScale m ^ 2 / Real.sqrt ((2 : ℝ) ^ m)) * signVal (u ⬝ᵥ v)
          else 0 := by
        by_cases hq : q₁ = q₂
        · subst hq
          simp only [↓reduceIte]
          -- Project `ω` onto slice `q₁` (uniform on `(Fin m → Bool) → Bool`).
          let Rest := {p : Fin t × (Fin m → Bool) // p.1 ≠ q₁} → Bool
          let split : Ω ≃ Rest × ((Fin m → Bool) → Bool) :=
            { toFun := fun ω => (fun p => ω p.1, fun x => ω (q₁, x))
              invFun := fun rs p => if hp : p.1 = q₁ then rs.2 p.2 else rs.1 ⟨p, hp⟩
              left_inv := fun ω => funext fun ⟨q, x⟩ => by
                by_cases h : q = q₁
                · subst h; simp
                · simp [h]
              right_inv := fun ⟨r, s⟩ => Prod.ext
                (funext fun ⟨⟨q, x⟩, h⟩ => by simp [h]) (funext fun x => by simp) }
          have hproj :
              Finset.univ.expect (fun ω : Ω =>
                forrStep m (fun x => ω (q₁, x)) (false, v) *
                  forrStep m (fun x => ω (q₁, x)) (true, u)) =
              Finset.univ.expect (fun s : (Fin m → Bool) → Bool =>
                forrStep m s (false, v) * forrStep m s (true, u)) := by
            simp only [Finset.expect_eq_sum_div_card]
            rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
            have hconst : ∑ _r : Rest, ∑ s : (Fin m → Bool) → Bool,
                  forrStep m (fun x => split.symm (_r, s) (q₁, x)) (false, v) *
                    forrStep m (fun x => split.symm (_r, s) (q₁, x)) (true, u) =
                ((Finset.univ : Finset Rest).card : ℝ) *
                  ∑ s : (Fin m → Bool) → Bool,
                    forrStep m s (false, v) * forrStep m s (true, u) := by
              have hin (r : Rest) :
                  (∑ s : (Fin m → Bool) → Bool,
                    forrStep m (fun x => split.symm (r, s) (q₁, x)) (false, v) *
                      forrStep m (fun x => split.symm (r, s) (q₁, x)) (true, u)) =
                  ∑ s : (Fin m → Bool) → Bool,
                    forrStep m s (false, v) * forrStep m s (true, u) := by
                refine Finset.sum_congr rfl fun s _ => ?_
                have hs : (fun x => split.symm (r, s) (q₁, x)) = s :=
                  funext fun x => by simp [split]
                rw [hs]
              simp_rw [hin, Finset.sum_const, nsmul_eq_mul]
            rw [hconst]
            simp only [Finset.card_univ, Fintype.card_congr split, Fintype.card_prod, Nat.cast_mul]
            have hr_ne : (Fintype.card Rest : ℝ) ≠ 0 := by positivity
            rw [mul_div_mul_left _ _ hr_ne]
          rw [hproj, expect_forrStep_mul (false, v) (true, u) (by simp)]
        · simp only [hq, ↓reduceIte]
          -- Flip all bits of slice `q₁`: negates first factor and leaves second factor unchanged!
          let flip : Ω ≃ Ω :=
            { toFun := fun ω p => if p.1 = q₁ then !ω p else ω p
              invFun := fun ω p => if p.1 = q₁ then !ω p else ω p
              left_inv := fun ω => funext fun p => by dsimp only; split_ifs <;> simp
              right_inv := fun ω => funext fun p => by dsimp only; split_ifs <;> simp }
          have hneg :
              Finset.univ.expect (fun ω : Ω =>
                forrStep m (fun x => ω (q₁, x)) (false, v) *
                  forrStep m (fun x => ω (q₂, x)) (true, u)) =
              -Finset.univ.expect (fun ω : Ω =>
                forrStep m (fun x => ω (q₁, x)) (false, v) *
                  forrStep m (fun x => ω (q₂, x)) (true, u)) := by
            rw [Finset.expect_eq_sum_div_card, ← neg_div, ← Finset.sum_neg_distrib]
            congr 1
            rw [← Equiv.sum_comp flip]
            refine Finset.sum_congr rfl fun ω _ => ?_
            dsimp only [flip, Equiv.coe_fn_mk]
            have h1 : (fun x => if q₁ = q₁ then !ω (q₁, x) else ω (q₁, x)) =
                fun x => !ω (q₁, x) := funext fun x => by simp
            have h2 : (fun x => if q₂ = q₁ then !ω (q₂, x) else ω (q₂, x)) =
                fun x => ω (q₂, x) := funext fun x => by simp [Ne.symm hq]
            rw [h1, h2, forrStep_not, neg_mul]
          linarith
      simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, forrStepScale_sq]
      dsimp only [t]
      have ht_ne : (forrWalkSteps m : ℝ) ≠ 0 := by unfold forrWalkSteps; positivity
      field_simp [ht_ne]
    dsimp only [quad]
    rw [← Finset.mul_expect, Finset.expect_sum_comm]
    simp_rw [Finset.expect_sum_comm, mul_assoc, ← Finset.mul_expect, hpair]
    have hsum :
        ∑ v : Fin m → Bool, ∑ u : Fin m → Bool,
          signVal (u ⬝ᵥ v) * ((forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m)) * signVal (u ⬝ᵥ v)) =
        ((2 : ℝ) ^ m) ^ 2 * (forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m)) := by
      have hpt (v u : Fin m → Bool) :
          signVal (u ⬝ᵥ v) * ((forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m)) * signVal (u ⬝ᵥ v)) =
          forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m) := by
        rw [mul_comm (forrEps m ^ 2 / _), ← mul_assoc, signVal_mul_self, one_mul]
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, sq]
    rw [hsum]
    have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hsq_ne : Real.sqrt ((2 : ℝ) ^ m) ≠ 0 := by positivity
    field_simp [h2m_ne, hsq_ne]
    rw [Real.sq_sqrt (by positivity)]
  -- Bound the bad-event probability `Pr[¬ Good] ≤ 1 / (2^m)^12` by union bound + Hoeffding.
  let Bad : Finset Ω := Finset.univ.filter fun ω =>
    ∃ r : Fin t, ∃ a : ForrCoord m, (1 / 2 : ℝ) < |unstoppedSum m ω r.1 a|
  have hbad_prob : (Bad.card : ℝ) / (Fintype.card Ω : ℝ) ≤ 1 / ((2 : ℝ) ^ m) ^ 12 := by
    let P_all := PMF.uniformOfFintype Ω
    have hbad_le_sum : (Bad.card : ℝ) / (Fintype.card Ω : ℝ) ≤
        ∑ r : Fin t, ∑ a : ForrCoord m,
          (P_all.toOuterMeasure {ω | (1 / 2 : ℝ) ≤ |unstoppedSum m ω r.1 a|}).toReal := by
      have hcard_un : Bad.card ≤ ∑ r : Fin t, ∑ a : ForrCoord m,
          (Finset.univ.filter fun ω : Ω => (1 / 2 : ℝ) ≤ |unstoppedSum m ω r.1 a|).card := by
        have hsub : Bad ⊆ (Finset.univ : Finset (Fin t × ForrCoord m)).biUnion fun ra =>
            Finset.univ.filter fun ω : Ω => (1 / 2 : ℝ) ≤ |unstoppedSum m ω ra.1.1 ra.2| := by
          intro ω hω
          obtain ⟨r, a, hra⟩ := (Finset.mem_filter.mp hω).2
          exact Finset.mem_biUnion.mpr ⟨(r, a), Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hra.le⟩⟩
        exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans_eq
          (Fintype.sum_prod_type _)
      have hmeas_eq (r : Fin t) (a : ForrCoord m) :
          (P_all.toOuterMeasure {ω | (1 / 2 : ℝ) ≤ |unstoppedSum m ω r.1 a|}).toReal =
            ((Finset.univ.filter fun ω : Ω =>
                (1 / 2 : ℝ) ≤ |unstoppedSum m ω r.1 a|).card : ℝ) / (Fintype.card Ω : ℝ) := by
        rw [PMF.toOuterMeasure_apply, tsum_fintype,
          ENNReal.toReal_sum fun ω _ =>
            ((Set.indicator_le_self _ _ ω).trans_lt
              (lt_top_iff_ne_top.mpr (PMF.apply_ne_top _ _))).ne]
        have hpt (ω : Ω) :
            (Set.indicator {ω | (1 / 2 : ℝ) ≤ |unstoppedSum m ω r.1 a|} P_all ω).toReal =
              if (1 / 2 : ℝ) ≤ |unstoppedSum m ω r.1 a| then (Fintype.card Ω : ℝ)⁻¹ else 0 := by
          by_cases h : (1 / 2 : ℝ) ≤ |unstoppedSum m ω r.1 a|
          · rw [Set.indicator_of_mem h, ite_eq_left h]
            simp [P_all, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          · rw [Set.indicator_of_notMem h, ENNReal.toReal_zero, ite_eq_right h]
        have hsum_eq :
            ∑ ω : Ω, (Set.indicator {ω | (1 / 2 : ℝ) ≤ |unstoppedSum m ω r.1 a|} P_all ω).toReal =
            ∑ ω : Ω, if (1 / 2 : ℝ) ≤ |unstoppedSum m ω r.1 a| then
              (Fintype.card Ω : ℝ)⁻¹ else 0 :=
          Finset.sum_congr rfl fun ω _ => hpt ω
        rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
      simp_rw [hmeas_eq, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_un) (by positivity)
    have hsum_hoeff :
        ∑ r : Fin t, ∑ a : ForrCoord m,
          (P_all.toOuterMeasure {ω | (1 / 2 : ℝ) ≤ |unstoppedSum m ω r.1 a|}).toReal ≤
        ((4 : ℝ) * ((2 : ℝ) ^ m) ^ 6) * Real.exp (-32 * (m : ℝ) ^ 2) := by
      calc _ ≤ ∑ _r : Fin t, ∑ _a : ForrCoord m, (2 * Real.exp (-32 * (m : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun a _ =>
              prob_abs_unstoppedSum_ge_half hm r.1 a
        _ = (t : ℝ) * (2 * (2 : ℝ) ^ m) * (2 * Real.exp (-32 * (m : ℝ) ^ 2)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod,
              Fintype.card_bool, Fintype.card_fun, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
              Nat.cast_ofNat]
            ring
        _ = (4 * ((2 : ℝ) ^ m) ^ 6) * Real.exp (-32 * (m : ℝ) ^ 2) := by
            have ht_val : (t : ℝ) = ((2 : ℝ) ^ m) ^ 5 := by
              dsimp only [t, forrWalkSteps]; push_cast; rfl
            rw [ht_val]; ring
    have hexp_bound : (4 * ((2 : ℝ) ^ m) ^ 6) * Real.exp (-32 * (m : ℝ) ^ 2) ≤
        1 / ((2 : ℝ) ^ m) ^ 12 := by
      have hexp_inv : Real.exp (-32 * (m : ℝ) ^ 2) = (Real.exp ((32 * m ^ 2 : ℕ) : ℝ))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; push_cast; ring
      have h1 : (4 * ((2 : ℝ) ^ m) ^ 6) * ((2 : ℝ) ^ m) ^ 12 ≤ (2 : ℝ) ^ (32 * m ^ 2) := by
        have hnat : 4 * (2 ^ m) ^ 6 * (2 ^ m) ^ 12 ≤ 2 ^ (32 * m ^ 2) := by
          have hl : 4 * (2 ^ m) ^ 6 * (2 ^ m) ^ 12 = 2 ^ (18 * m + 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
            congr 1; ring
          rw [hl]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
        exact_mod_cast hnat
      rw [hexp_inv, le_div_iff₀ (by positivity), mul_right_comm,
        mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
      exact h1.trans (two_pow_le_exp (32 * m ^ 2))
    exact (hbad_le_sum.trans hsum_hoeff).trans hexp_bound
  have hdiff_le :
      |Finset.univ.expect (fun ω : Ω => quad (forrWalkState m ω t)) -
        Finset.univ.expect (fun ω : Ω => quad (unstoppedSum m ω t))| ≤
      2 * ((2 : ℝ) ^ m) ^ 7 * ((Bad.card : ℝ) / (Fintype.card Ω : ℝ)) := by
    have hcardΩ_pos : (0 : ℝ) < ((Finset.univ : Finset Ω).card : ℝ) :=
      Nat.cast_pos.mpr Finset.univ_nonempty.card_pos
    rw [← Finset.expect_sub_distrib, Finset.expect_eq_sum_div_card, abs_div,
      abs_of_pos hcardΩ_pos, Finset.card_univ]
    have hzero (ω : Ω) (hω : ω ∉ Bad) :
        quad (forrWalkState m ω t) - quad (unstoppedSum m ω t) = 0 := by
      have hgood : ∀ r' < t, ∀ a, |unstoppedSum m ω r' a| ≤ 1 / 2 := fun r' hr' a => by
        by_contra hgt
        exact hω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r', hr'⟩, a, not_le.mp hgt⟩)
      rw [forrWalkState_eq_unstoppedSum ω le_rfl hgood, sub_self]
    have hquad_bd (z : ForrCoord m → ℝ) (B : ℝ) (hB : 0 ≤ B) (hz : ∀ a, |z a| ≤ B) :
        |quad z| ≤ (2 : ℝ) ^ m * B ^ 2 := by
      unfold quad; rw [abs_mul, abs_of_pos (by positivity)]
      have hsum : |∑ v : Fin m → Bool, ∑ u : Fin m → Bool,
            signVal (u ⬝ᵥ v) * z (false, v) * z (true, u)| ≤ ((2 : ℝ) ^ m) ^ 2 * B ^ 2 := by
        have h1 : |∑ v : Fin m → Bool, ∑ u : Fin m → Bool,
              signVal (u ⬝ᵥ v) * z (false, v) * z (true, u)| ≤
            ∑ _v : Fin m → Bool, ∑ _u : Fin m → Bool, B ^ 2 :=
          ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)).trans
          (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => by
            rw [abs_mul, abs_mul, abs_signVal, one_mul, sq]
            exact mul_le_mul (hz _) (hz _) (abs_nonneg _) hB)
        exact h1.trans_eq (by
          simp [Finset.sum_const, Fintype.card_bool, sq, mul_assoc])
      have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ m) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); linarith
      calc ((2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m))⁻¹ *
            |∑ v : Fin m → Bool, ∑ u : Fin m → Bool,
              signVal (u ⬝ᵥ v) * z (false, v) * z (true, u)|
          ≤ ((2 : ℝ) ^ m * 1)⁻¹ * (((2 : ℝ) ^ m) ^ 2 * B ^ 2) :=
            mul_le_mul (inv_anti₀ (by positivity)
                (mul_le_mul_of_nonneg_left hsq_ge1 (by positivity)))
              hsum (abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ m * B ^ 2 := by
            have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
            field_simp [hne]
    have hbad_term (ω : Ω) :
        |quad (forrWalkState m ω t) - quad (unstoppedSum m ω t)| ≤ 2 * ((2 : ℝ) ^ m) ^ 7 := by
      have h1 := hquad_bd _ 1 (by norm_num) (abs_forrWalkState_le_one hm ω t)
      have hunst_bd (a : ForrCoord m) : |unstoppedSum m ω t a| ≤ ((2 : ℝ) ^ m) ^ 3 := by
        unfold unstoppedSum
        calc |∑ q : Fin t, if q.1 < t then forrStep m (fun v => ω (q, v)) a else 0|
            ≤ ∑ q : Fin t, |forrStep m (fun v => ω (q, v)) a| := by
              simp only [Fin.is_lt, ↓reduceIte]; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q : Fin t, (1 / ((2 : ℝ) ^ m) ^ 2) :=
              Finset.sum_le_sum fun q _ => abs_forrStep_le hm _ a
          _ = ((2 : ℝ) ^ m) ^ 3 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                show (t : ℝ) = ((2 : ℝ) ^ m) ^ 5 by dsimp only [t, forrWalkSteps]; push_cast; rfl]
              have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
              field_simp [hne]
      have h2 := hquad_bd _ (((2 : ℝ) ^ m) ^ 3) (by positivity) hunst_bd
      have hMle : (2 : ℝ) ^ m ≤ ((2 : ℝ) ^ m) ^ 7 := by
        have hMge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        calc (2 : ℝ) ^ m = (2 : ℝ) ^ m * 1 ^ 6 := by ring
          _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ 6 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hMge1 6) (by positivity)
          _ = ((2 : ℝ) ^ m) ^ 7 := by ring
      calc |quad (forrWalkState m ω t) - quad (unstoppedSum m ω t)|
          ≤ |quad (forrWalkState m ω t)| + |quad (unstoppedSum m ω t)| := abs_sub _ _
        _ ≤ (2 : ℝ) ^ m + ((2 : ℝ) ^ m) ^ 7 := by linarith
        _ ≤ 2 * ((2 : ℝ) ^ m) ^ 7 := by linarith
    have hsum_bad :
        |∑ ω : Ω, (quad (forrWalkState m ω t) - quad (unstoppedSum m ω t))| ≤
        (Bad.card : ℝ) * (2 * ((2 : ℝ) ^ m) ^ 7) := by
      rw [← Finset.sum_subset (Finset.subset_univ Bad) fun ω _ hω => hzero ω hω]
      exact ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun ω _ => hbad_term ω)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    calc |∑ ω : Ω, (quad (forrWalkState m ω t) - quad (unstoppedSum m ω t))| / (Fintype.card Ω : ℝ)
        ≤ ((Bad.card : ℝ) * (2 * ((2 : ℝ) ^ m) ^ 7)) / (Fintype.card Ω : ℝ) :=
          div_le_div_of_nonneg_right hsum_bad (by positivity)
      _ = 2 * ((2 : ℝ) ^ m) ^ 7 * ((Bad.card : ℝ) / (Fintype.card Ω : ℝ)) := by ring
  have herr_small : 2 * ((2 : ℝ) ^ m) ^ 7 * (1 / ((2 : ℝ) ^ m) ^ 12) ≤ forrEps m ^ 2 / 2 := by
    have hsimp : 2 * ((2 : ℝ) ^ m) ^ 7 * (1 / ((2 : ℝ) ^ m) ^ 12) = 2 / ((2 : ℝ) ^ m) ^ 5 := by
      have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hne]
    rw [hsimp]; unfold forrEps
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [div_pow, one_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat_all : ∀ k : ℕ, 4 ≤ k → 1024 * k ^ 2 ≤ 2 ^ (5 * k) := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ j hj ih =>
        have hstep : 1024 * (j + 1) ^ 2 ≤ 32 * (1024 * j ^ 2) := by nlinarith
        rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add, mul_comm (2 ^ (5 * j))]
        exact hstep.trans (Nat.mul_le_mul_left 32 ih)
    have hR : 1024 * (m : ℝ) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 5 := by
      have h1 : 1024 * m ^ 2 ≤ (2 ^ m) ^ 5 := by
        rw [← pow_mul, mul_comm m 5]; exact hnat_all m hm
      exact_mod_cast h1
    nlinarith
  have h1 := (abs_le.mp hdiff_le).1
  have h2 := mul_le_mul_of_nonneg_left hbad_prob (by positivity : 0 ≤ 2 * ((2 : ℝ) ^ m) ^ 7)
  linarith

end CslibFrontier.Foundations.BooleanAnalysis
