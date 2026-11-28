module

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Query Hybrid Method for Value Oracles

This module formalizes the multi-point Bennett–Bernstein–Brassard–Vazirani hybrid method for
general quantum value-query algorithms (`Cslib.Quantum.runValue`):

* `CslibFrontier.Quantum.queryWeight`: per-index squared query amplitude
  `W_i(φ) = ‖querySlice i φ‖²`.
* `CslibFrontier.Quantum.norm_valueOracle_sub_le`: single-step perturbation bound
  `‖O_x φ - O_y φ‖ ≤ 2 √(∑_{i ∈ F} W_i(φ))` whenever `x` and `y` agree outside a subset `F`.
* `CslibFrontier.Quantum.norm_runValue_sub_le_two_mul_sqrt`: multi-step hybrid bound
  `‖ψ_T(x) - ψ_T(y)‖ ≤ 2 √(T ∑_{t < T} ∑_{i ∈ F} W_i(ψ_t(x)))`.
-/

public section

namespace CslibFrontier.Quantum

open Finset Cslib.Quantum
open scoped BigOperators

/-- Query weight `W_i(φ) = ‖querySlice i φ‖²` of a value-query state `φ` on query index `i`. -/
@[expose] noncomputable def queryWeight {ι V W : Type*} [Fintype V] [Fintype W]
    (i : ι) (φ : ValueState ι V W) : ℝ :=
  ‖querySlice i φ‖ ^ 2

/-- One-step perturbation of `valueOracle`: modifying `x` to `y` on a subset `F` shifts the state
by at most `2 √(∑_{i ∈ F} W_i(φ))`. -/
theorem norm_valueOracle_sub_le {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (x y : ι → α) (F : Finset ι) (hagree : ∀ i ∉ F, x i = y i) (φ : ValueState ι V W) :
    ‖valueOracle step x φ - valueOracle step y φ‖ ≤
      2 * Real.sqrt (∑ i ∈ F, queryWeight i φ) := by
  classical
  have hsq : ‖valueOracle step x φ - valueOracle step y φ‖ ^ 2 ≤
      4 * ∑ i ∈ F, queryWeight i φ := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hsplit : ∀ i : ι,
        ∑ vw : V × W, ‖(valueOracle step x φ - valueOracle step y φ).ofLp (i, vw)‖ ^ 2 =
          ‖querySlice i (valueOracle step x φ) - querySlice i (valueOracle step y φ)‖ ^ 2 := by
      intro i
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    simp_rw [hsplit]
    have hzero : ∀ i ∉ F,
        ‖querySlice i (valueOracle step x φ) - querySlice i (valueOracle step y φ)‖ ^ 2 = 0 := by
      intro i hi
      have heq : querySlice i (valueOracle step x φ) = querySlice i (valueOracle step y φ) := by
        ext ⟨v, w⟩
        simp [querySlice_apply, valueOracle_apply, hagree i hi]
      simp [heq]
    rw [← sum_subset (subset_univ F) (fun i _ hi => hzero i hi), mul_sum]
    refine sum_le_sum fun i _ => ?_
    have htri : ‖querySlice i (valueOracle step x φ) - querySlice i (valueOracle step y φ)‖ ≤
        2 * ‖querySlice i φ‖ := by
      calc ‖querySlice i (valueOracle step x φ) - querySlice i (valueOracle step y φ)‖
          ≤ ‖querySlice i (valueOracle step x φ)‖ + ‖querySlice i (valueOracle step y φ)‖ :=
            norm_sub_le _ _
        _ = ‖querySlice i φ‖ + ‖querySlice i φ‖ := by
            rw [norm_querySlice_valueOracle, norm_querySlice_valueOracle]
        _ = 2 * ‖querySlice i φ‖ := by ring
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hpow
    exact hpow
  have hsum0 : 0 ≤ ∑ i ∈ F, queryWeight i φ := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_sq (norm_nonneg _)]
  calc Real.sqrt (‖valueOracle step x φ - valueOracle step y φ‖ ^ 2)
      ≤ Real.sqrt (4 * ∑ i ∈ F, queryWeight i φ) := Real.sqrt_le_sqrt hsq
    _ = 2 * Real.sqrt (∑ i ∈ F, queryWeight i φ) := by
        rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Multi-point quantum query hybrid method for value oracles: if two value oracles `x` and `y`
agree outside `F`, then after `T` queries the final states differ in Euclidean norm by at most
`2 √(T ∑_{t < T} ∑_{i ∈ F} W_i(φ_t))`. -/
theorem norm_runValue_sub_le_two_mul_sqrt {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (x y : ι → α) (F : Finset ι)
    (hagree : ∀ i ∉ F, x i = y i) (T : ℕ) :
    ‖runValue step U ψ₀ x T - runValue step U ψ₀ y T‖ ≤
      2 * Real.sqrt ((T : ℝ) * ∑ t ∈ range T, ∑ i ∈ F, queryWeight i (runValue step U ψ₀ x t)) := by
  have hlin : ‖runValue step U ψ₀ x T - runValue step U ψ₀ y T‖ ≤
      2 * ∑ t ∈ range T, Real.sqrt (∑ i ∈ F, queryWeight i (runValue step U ψ₀ x t)) := by
    induction T with
    | zero => simp [runValue]
    | succ t ih =>
      rw [sum_range_succ, mul_add]
      set φx := runValue step U ψ₀ x t
      set φy := runValue step U ψ₀ y t
      have hstep :
          ‖runValue step U ψ₀ x (t + 1) - runValue step U ψ₀ y (t + 1)‖ =
            ‖valueOracle step x φx - valueOracle step y φy‖ := by
        simp only [runValue, ← map_sub, LinearIsometry.norm_map]; rfl
      rw [hstep]
      have htri :
          ‖valueOracle step x φx - valueOracle step y φy‖ ≤
            ‖valueOracle step x φx - valueOracle step y φx‖ +
              ‖valueOracle step y φx - valueOracle step y φy‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (valueOracle step x φx - valueOracle step y φx)
            (valueOracle step y φx - valueOracle step y φy)
      have hiso : ‖valueOracle step y φx - valueOracle step y φy‖ = ‖φx - φy‖ := by
        rw [← map_sub, LinearIsometryEquiv.norm_map]
      linarith [norm_valueOracle_sub_le step x y F hagree φx, hiso, ih]
  refine hlin.trans ?_
  gcongr
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range T)
    (fun _ => (1 : ℝ)) (fun t => Real.sqrt (∑ i ∈ F, queryWeight i (runValue step U ψ₀ x t)))
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∀ t ∈ range T,
      Real.sqrt (∑ i ∈ F, queryWeight i (runValue step U ψ₀ x t)) ^ 2 =
        ∑ i ∈ F, queryWeight i (runValue step U ψ₀ x t) := fun t _ =>
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  rw [sum_congr rfl hsq] at hcs
  rw [← Real.sqrt_sq (sum_nonneg fun _ _ => Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt hcs

end CslibFrontier.Quantum
