module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Computability.QueryComplexity.Aborting
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strong Direct Sum for Randomized Query Complexity

This module proves an unconditional strong direct sum theorem for average-case randomized query
complexity: computing `k` independent copies of any Boolean function with error `ε ≤ 1 / 20`
requires `Ω(k · R̄_{ε / k}(f))` expected queries.

## Main definitions

* `directSum`: `k`-fold direct sum of a Boolean function.
* `coordQueries`, `simulateCoord`: per-coordinate query accounting and single-coordinate
  simulation of a `k`-copy decision tree.
* `prodInputSimplex`: `k`-fold product input distribution on `Fin k × ι → Bool`.

## Main results

* `distributional_strong_direct_sum`: distributional aborting strong direct sum under product
  distributions.
* `abort_strong_direct_sum`: aborting randomized strong direct sum bound.
* `strong_direct_sum_avg_query_complexity`: unconditional strong direct sum for average-case
  randomized query complexity.
-/

public section
namespace CslibFrontier.Computability.QueryComplexity

/-- `k`-fold direct sum `f^k(x₁, ..., x_k) = (f(x₁), ..., f(x_k))`. -/
@[expose] def directSum {ι β : Type*} (k : ℕ) (f : (ι → Bool) → β) :
    (Fin k × ι → Bool) → (Fin k → β) :=
  fun x j => f (fun i => x (j, i))

/-- Coordinatewise evaluation of `directSum k f`. -/
theorem directSum_apply {ι β : Type*} (k : ℕ) (f : (ι → Bool) → β) (x : Fin k × ι → Bool)
    (j : Fin k) : directSum k f x j = f (fun i => x (j, i)) := rfl

open Cslib Convexity Finset
open scoped NNReal BigOperators

/-! ### Result and Result : Distributional Strong Direct Sum -/

section DistributionalDirectSum

variable {ι β : Type*}

/-- Number of queries that `t` makes to coordinate block `i : Fin k` on input `x`. -/
def coordQueries {k : ℕ} : DecisionTree (Fin k × ι) β → Fin k → (Fin k × ι → Bool) → ℕ
  | .leaf _, _, _ => 0
  | .node p t₀ t₁, i, x =>
      (if p.1 = i then 1 else 0) +
        cond (x p) (coordQueries t₁ i x) (coordQueries t₀ i x)

/-- Summing `coordQueries` over all `k` blocks gives the exact executed query count `t.cost x`. -/
theorem sum_coordQueries {k : ℕ} (t : DecisionTree (Fin k × ι) β) (x : Fin k × ι → Bool) :
    ∑ i : Fin k, coordQueries t i x = t.cost x := by
  induction t with
  | leaf b => simp [coordQueries]
  | node p t₀ t₁ ih₀ ih₁ =>
    simp only [coordQueries, DecisionTree.cost_node, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin k, if p.1 = i then (1 : ℕ) else 0) = 1 := by simp
    rw [h1]
    cases hx : x p <;> simp [ih₀, ih₁, Nat.add_comm]

/-- Single-instance aborting tree extracted from a deterministic tree `t` for `f^k`: fixes all
blocks other than `i₀` to `z`, aborts if more than `budget` queries are made to block `i₀` or if
`t` aborts or errs on any block `j < i₀`, and otherwise outputs coordinate `i₀` of `t`'s answer. -/
def simulateCoord [DecidableEq β] {k : ℕ} :
    DecisionTree (Fin k × ι) (Option (Fin k → β)) →
      Fin k → (Fin k → ι → Bool) → ((ι → Bool) → β) → ℕ → DecisionTree ι (Option β)
  | .leaf none, _, _, _, _ => .leaf none
  | .leaf (some v), i₀, z, f, _ =>
      if ∀ j : Fin k, j < i₀ → v j = f (z j) then .leaf (some (v i₀)) else .leaf none
  | .node p t₀ t₁, i₀, z, f, budget =>
      if p.1 = i₀ then
        match budget with
        | 0 => .leaf none
        | b + 1 => .node p.2 (simulateCoord t₀ i₀ z f b) (simulateCoord t₁ i₀ z f b)
      else
        cond (z p.1 p.2) (simulateCoord t₁ i₀ z f budget) (simulateCoord t₀ i₀ z f budget)

/-- `simulateCoord` has depth at most `budget`. -/
theorem depth_simulateCoord_le [DecidableEq β] {k : ℕ}
    (t : DecisionTree (Fin k × ι) (Option (Fin k → β))) (i₀ : Fin k)
    (z : Fin k → ι → Bool) (f : (ι → Bool) → β) (budget : ℕ) :
    (simulateCoord t i₀ z f budget).depth ≤ budget := by
  induction t generalizing budget with
  | leaf o =>
    cases o with
    | none => simp [simulateCoord]
    | some v =>
      unfold simulateCoord
      split_ifs <;> simp
  | node p t₀ t₁ ih₀ ih₁ =>
    unfold simulateCoord
    by_cases hp : p.1 = i₀
    · simp only [hp, ↓reduceIte]
      cases budget with
      | zero => simp
      | succ b =>
        simp only [DecisionTree.depth_node]
        have h0 := ih₀ b
        have h1 := ih₁ b
        omega
    · simp only [hp, ↓reduceIte]
      cases z p.1 p.2
      · exact ih₀ budget
      · exact ih₁ budget

/-- Exact output behavior of `simulateCoord` when `coordQueries ≤ budget`. -/
theorem eval_simulateCoord_of_le [DecidableEq β] {k : ℕ}
    (t : DecisionTree (Fin k × ι) (Option (Fin k → β))) (i₀ : Fin k)
    (z : Fin k → ι → Bool) (f : (ι → Bool) → β) (budget : ℕ) (x : ι → Bool)
    (h : coordQueries t i₀ (Function.uncurry (Function.update z i₀ x)) ≤ budget) :
    (simulateCoord t i₀ z f budget).eval x =
      match t.eval (Function.uncurry (Function.update z i₀ x)) with
      | none => none
      | some v => if ∀ j : Fin k, j < i₀ → v j = f (z j) then some (v i₀) else none := by
  induction t generalizing budget with
  | leaf o =>
    cases o with
    | none => rfl
    | some v =>
      simp only [DecisionTree.eval_leaf]
      unfold simulateCoord
      split_ifs <;> rfl
  | node p t₀ t₁ ih₀ ih₁ =>
    unfold simulateCoord
    simp only [coordQueries, DecisionTree.eval_node] at h ⊢
    by_cases hp : p.1 = i₀
    · simp only [hp, ↓reduceIte] at h ⊢
      have hupd : Function.uncurry (Function.update z i₀ x) p = x p.2 := by
        simp [Function.uncurry, hp]
      rw [hupd] at h ⊢
      cases budget with
      | zero => omega
      | succ b =>
        cases hx : x p.2
        · simp only [hx, Bool.cond_false, DecisionTree.eval_node] at h ⊢
          exact ih₀ b (by omega)
        · simp only [hx, Bool.cond_true, DecisionTree.eval_node] at h ⊢
          exact ih₁ b (by omega)
    · simp only [hp, ↓reduceIte] at h ⊢
      have hupd : Function.uncurry (Function.update z i₀ x) p = z p.1 p.2 := by
        simp [Function.uncurry, Function.update_of_ne hp]
      rw [hupd] at h ⊢
      cases hz : z p.1 p.2
      · simp only [hz, Bool.cond_false] at h ⊢
        exact ih₀ budget (by omega)
      · simp only [hz, Bool.cond_true] at h ⊢
        exact ih₁ budget (by omega)

/-- When `coordQueries > budget`, `simulateCoord` aborts (`none`). -/
theorem eval_simulateCoord_of_gt [DecidableEq β] {k : ℕ}
    (t : DecisionTree (Fin k × ι) (Option (Fin k → β))) (i₀ : Fin k)
    (z : Fin k → ι → Bool) (f : (ι → Bool) → β) (budget : ℕ) (x : ι → Bool)
    (h : budget < coordQueries t i₀ (Function.uncurry (Function.update z i₀ x))) :
    (simulateCoord t i₀ z f budget).eval x = none := by
  induction t generalizing budget with
  | leaf o => simp [coordQueries] at h
  | node p t₀ t₁ ih₀ ih₁ =>
    unfold simulateCoord
    simp only [coordQueries] at h
    by_cases hp : p.1 = i₀
    · simp only [hp, ↓reduceIte] at h ⊢
      have hupd : Function.uncurry (Function.update z i₀ x) p = x p.2 := by
        simp [Function.uncurry, hp]
      rw [hupd] at h
      cases budget with
      | zero => rfl
      | succ b =>
        cases hx : x p.2
        · simp only [hx, Bool.cond_false, DecisionTree.eval_node] at h ⊢
          exact ih₀ b (by omega)
        · simp only [hx, Bool.cond_true, DecisionTree.eval_node] at h ⊢
          exact ih₁ b (by omega)
    · simp only [hp, ↓reduceIte] at h ⊢
      have hupd : Function.uncurry (Function.update z i₀ x) p = z p.1 p.2 := by
        simp [Function.uncurry, Function.update_of_ne hp]
      rw [hupd] at h
      cases hz : z p.1 p.2
      · simp only [hz, Bool.cond_false] at h ⊢
        exact ih₀ budget (by omega)
      · simp only [hz, Bool.cond_true] at h ⊢
        exact ih₁ budget (by omega)

/-- Product distribution `μ^k` on `Fin k × ι → Bool` induced by `μ` on `ι → Bool`. -/
noncomputable def prodInputSimplex (μ : StdSimplex ℝ (ι → Bool)) (k : ℕ) :
    StdSimplex ℝ (Fin k × ι → Bool) :=
  (simplexIid μ k).map Function.uncurry

/-- Elementary exponential bound: `exp (-4 * ε) < 1 - 2 * ε` for `0 < ε ≤ 1 / 4`. -/
private theorem exp_neg_four_mul_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    Real.exp (-4 * ε) < 1 - 2 * ε := by
  have h1 : Real.exp (-1 : ℝ) < 1 / 2 := by
    have he : (2 : ℝ) < Real.exp 1 := by
      have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      linarith
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num; exact he
  have hconv := convexOn_exp.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (0 : ℝ))
    (show (0 : ℝ) ≤ 4 * ε by linarith) (show (0 : ℝ) ≤ 1 - 4 * ε by linarith) (by ring)
  simp only [smul_eq_mul, mul_neg, mul_one, mul_zero, add_zero, Real.exp_zero] at hconv
  have hstrict : 4 * ε * Real.exp (-1) < 4 * ε * (1 / 2) :=
    mul_lt_mul_of_pos_left h1 (by linarith)
  have heq : (-4 : ℝ) * ε = -(4 * ε) := by ring
  rw [heq]
  linarith

/-- Helper for Result: given a coordinate `i₀`, a fixed padding `z`, and a query budget satisfying
Markov bounds on abort, prefix-error, coordinate-`i₀` error, and coordinate-`i₀` queries, the
simulated tree `simulateCoord t i₀ z f budget` achieves the target abort and error bounds. -/
private theorem lem_ds_Dmu2_simulate_bounds [DecidableEq β] {k : ℕ} {δ ε : ℝ} {q : ℕ}
    (hk : 1 ≤ k) (μ : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → β)
    (t : DecisionTree (Fin k × ι) (Option (Fin k → β))) (i₀ : Fin k) (z : Fin k → ι → Bool)
    (hz1 : (μ.weights.sum fun x wx =>
        wx * if t.eval (Function.uncurry (Function.update z i₀ x)) = none then (1 : ℝ) else 0) ≤
      4 * δ)
    (hz2 : (μ.weights.sum fun x wx =>
        wx * if (∃ v : Fin k → β, t.eval (Function.uncurry (Function.update z i₀ x)) = some v ∧
            ∃ j : Fin k, j < i₀ ∧ v j ≠ f (Function.update z i₀ x j))
          then (1 : ℝ) else 0) ≤ 4 * ε)
    (hz3 : (μ.weights.sum fun x wx =>
        wx * if (∃ v : Fin k → β, t.eval (Function.uncurry (Function.update z i₀ x)) = some v ∧
            (∀ j : Fin k, j < i₀ → v j = f (Function.update z i₀ x j)) ∧
            v i₀ ≠ f (Function.update z i₀ x i₀))
          then (1 : ℝ) else 0) ≤ 48 * ε / (k : ℝ))
    (hz4 : (μ.weights.sum fun x wx =>
        wx * (coordQueries t i₀ (Function.uncurry (Function.update z i₀ x)) : ℝ)) ≤
      12 * (q : ℝ) / (k : ℝ)) :
    let budget := 120 * q / k
    distAbortProb (simulateCoord t i₀ z f budget) μ ≤ 1 / 10 + 4 * δ + 4 * ε ∧
    distAbortErrProb (simulateCoord t i₀ z f budget) μ f ≤ 48 * ε / (k : ℝ) := by
  classical
  intro budget
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  let t' : DecisionTree ι (Option β) := simulateCoord t i₀ z f budget
  have hbudget_gt : 120 * (q : ℝ) / (k : ℝ) < (budget : ℝ) + 1 := by
    have hnat : 120 * q < (budget + 1) * k := by
      dsimp only [budget]
      have := Nat.lt_div_mul_add (a := 120 * q) (b := k) (by omega)
      linarith
    have hcast : (120 * (q : ℝ)) < ((budget : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hnat
    exact (div_lt_iff₀ hkpos).mpr hcast
  constructor
  · rw [distAbortProb_eq_sum]
    have hq_prob : (μ.weights.sum fun x wx =>
        wx * if budget < coordQueries t i₀ (Function.uncurry (Function.update z i₀ x))
          then (1 : ℝ) else 0) ≤ 1 / 10 := by
      have hmarkov : ((budget : ℝ) + 1) * (μ.weights.sum fun x wx =>
          wx * if budget < coordQueries t i₀ (Function.uncurry (Function.update z i₀ x))
            then (1 : ℝ) else 0) ≤
          μ.weights.sum fun x wx =>
            wx * (coordQueries t i₀ (Function.uncurry (Function.update z i₀ x)) : ℝ) := by
        rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← mul_assoc, mul_comm ((budget : ℝ) + 1), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg x)
        split_ifs with hgt
        · simp only [mul_one]; exact_mod_cast hgt
        · simp only [mul_zero]; exact Nat.cast_nonneg _
      have hle : ((budget : ℝ) + 1) * (μ.weights.sum fun x wx =>
          wx * if budget < coordQueries t i₀ (Function.uncurry (Function.update z i₀ x))
            then (1 : ℝ) else 0) ≤ 12 * (q : ℝ) / (k : ℝ) := hmarkov.trans hz4
      have hbp : (0 : ℝ) < (budget : ℝ) + 1 := by positivity
      have h120 : 12 * (q : ℝ) / (k : ℝ) = (1 / 10 : ℝ) * (120 * (q : ℝ) / (k : ℝ)) := by ring
      have h12 : 12 * (q : ℝ) / (k : ℝ) ≤ (1 / 10 : ℝ) * ((budget : ℝ) + 1) := by linarith
      nlinarith
    have hpt : ∀ x : ι → Bool,
        (if t'.eval x = none then (1 : ℝ) else 0) ≤
          (if budget < coordQueries t i₀ (Function.uncurry (Function.update z i₀ x))
            then 1 else 0) +
          (if t.eval (Function.uncurry (Function.update z i₀ x)) = none then 1 else 0) +
          (if (∃ v : Fin k → β, t.eval (Function.uncurry (Function.update z i₀ x)) = some v ∧
              ∃ j : Fin k, j < i₀ ∧ v j ≠ f (Function.update z i₀ x j))
            then 1 else 0) := by
      intro x
      by_cases hgt : budget < coordQueries t i₀ (Function.uncurry (Function.update z i₀ x))
      · simp only [hgt, ↓reduceIte]
        split_ifs <;> norm_num
      · push Not at hgt
        have hnotgt : ¬budget < coordQueries t i₀ (Function.uncurry (Function.update z i₀ x)) :=
          not_lt_of_ge hgt
        simp only [hnotgt, ↓reduceIte, zero_add]
        dsimp only [t']
        rw [eval_simulateCoord_of_le t i₀ z f budget x hgt]
        have htv_cases : t.eval (Function.uncurry (Function.update z i₀ x)) = none ∨
            ∃ v : Fin k → β, t.eval (Function.uncurry (Function.update z i₀ x)) = some v := by
          cases t.eval (Function.uncurry (Function.update z i₀ x)) <;> simp
        rcases htv_cases with htv | ⟨v, htv⟩
        · simp only [htv, ↓reduceIte]
          split_ifs <;> norm_num
        · simp only [htv]
          by_cases hpre : ∀ j : Fin k, j < i₀ → v j = f (z j)
          · have hite : (if ∀ j : Fin k, j < i₀ → v j = f (z j) then some (v i₀) else none) =
                some (v i₀) := ite_eq_left_iff.mpr fun h => absurd hpre h
            rw [hite]
            simp only [reduceCtorEq, ↓reduceIte]
            split_ifs <;> norm_num
          · have hite : (if ∀ j : Fin k, j < i₀ → v j = f (z j) then some (v i₀) else none) =
                none := ite_eq_right_iff.mpr fun h => absurd h hpre
            rw [hite]
            push Not at hpre
            obtain ⟨j, hj, hne⟩ := hpre
            have hpe : ∃ v' : Fin k → β, some v = some v' ∧
                ∃ j' : Fin k, j' < i₀ ∧ v' j' ≠ f (Function.update z i₀ x j') := by
              refine ⟨v, rfl, j, hj, ?_⟩
              have hjne : j ≠ i₀ := Fin.ne_of_lt hj
              simpa [Function.update_of_ne hjne] using hne
            simp only [hpe, ↓reduceIte]
            split_ifs <;> norm_num
    have hle_sum : (μ.weights.sum fun x wx => wx * if t'.eval x = none then (1 : ℝ) else 0) ≤
        (μ.weights.sum fun x wx =>
          wx * if budget < coordQueries t i₀ (Function.uncurry (Function.update z i₀ x))
            then 1 else 0) +
        (μ.weights.sum fun x wx =>
          wx * if t.eval (Function.uncurry (Function.update z i₀ x)) = none then 1 else 0) +
        (μ.weights.sum fun x wx =>
          wx * if (∃ v : Fin k → β, t.eval (Function.uncurry (Function.update z i₀ x)) = some v ∧
              ∃ j : Fin k, j < i₀ ∧ v j ≠ f (Function.update z i₀ x j))
            then 1 else 0) := by
      have h1 : (μ.weights.sum fun x wx => wx * if t'.eval x = none then (1 : ℝ) else 0) ≤
          μ.weights.sum fun x wx => wx * (
            (if budget < coordQueries t i₀ (Function.uncurry (Function.update z i₀ x))
              then 1 else 0) +
            (if t.eval (Function.uncurry (Function.update z i₀ x)) = none then 1 else 0) +
            (if (∃ v : Fin k → β, t.eval (Function.uncurry (Function.update z i₀ x)) = some v ∧
                ∃ j : Fin k, j < i₀ ∧ v j ≠ f (Function.update z i₀ x j))
              then 1 else 0)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (μ.weights_nonneg x)
      refine h1.trans_eq ?_
      simp_rw [mul_add, Finsupp.sum, Finset.sum_add_distrib]
    exact hle_sum.trans (add_le_add (add_le_add hq_prob hz1) hz2)
  · rw [distAbortErrProb_eq_sum]
    refine le_trans ?_ hz3
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg x)
    by_cases hgt : budget < coordQueries t i₀ (Function.uncurry (Function.update z i₀ x))
    · have hev : (simulateCoord t i₀ z f budget).eval x = none :=
        eval_simulateCoord_of_gt t i₀ z f budget x hgt
      simp only [hev, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      split_ifs <;> norm_num
    · push Not at hgt
      have hev := eval_simulateCoord_of_le t i₀ z f budget x hgt
      rw [hev]
      have htv_cases : t.eval (Function.uncurry (Function.update z i₀ x)) = none ∨
          ∃ v : Fin k → β, t.eval (Function.uncurry (Function.update z i₀ x)) = some v := by
        cases t.eval (Function.uncurry (Function.update z i₀ x)) <;> simp
      rcases htv_cases with htv | ⟨v, htv⟩
      · simp only [htv, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
        split_ifs <;> norm_num
      · simp only [htv]
        by_cases hpre : ∀ j : Fin k, j < i₀ → v j = f (z j)
        · have hite : (if ∀ j : Fin k, j < i₀ → v j = f (z j) then some (v i₀) else none) =
              some (v i₀) := ite_eq_left_iff.mpr fun h => absurd hpre h
          rw [hite]
          by_cases hvi : v i₀ = f x
          · simp only [hvi, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
            split_ifs <;> norm_num
          · have hce : ∃ v' : Fin k → β, some v = some v' ∧
                (∀ j : Fin k, j < i₀ → v' j = f (Function.update z i₀ x j)) ∧
                v' i₀ ≠ f (Function.update z i₀ x i₀) := by
              refine ⟨v, rfl, fun j hj => ?_, by simpa using hvi⟩
              have hjne : j ≠ i₀ := Fin.ne_of_lt hj
              simpa [Function.update_of_ne hjne] using hpre j hj
            rw [ite_eq_left_iff.mpr fun h => absurd hce h]
            split_ifs <;> norm_num
        · have hite : (if ∀ j : Fin k, j < i₀ → v j = f (z j) then some (v i₀) else none) =
              none := ite_eq_right_iff.mpr fun h => absurd h hpre
          rw [hite]
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
          split_ifs <;> norm_num

/-- **Result **: Strong direct sum for aborting distributional query complexity.
For every `f : (ι → Bool) → β`, `k ≥ 1`, input distribution `μ`, and `0 ≤ δ, ε ≤ 1 / 4`:
`k · D^μ_{1/10 + 4δ + 4ε, 48ε/k}(f) ≤ 120 · D^{μ^k}_{δ, ε}(f^k)`. -/
theorem distributional_strong_direct_sum [Finite ι] {k : ℕ} (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (μ : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → β) :
    k * abortDistComplexity (1 / 10 + 4 * δ + 4 * ε) (48 * ε / k) μ f ≤
      120 * abortDistComplexity δ ε (prodInputSimplex μ k) (directSum k f) := by
  classical
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨t, ht_abort, ht_err, ht_depth⟩ :=
    exists_distAbort_depth_eq hδ0 hε0 (prodInputSimplex μ k) (directSum k f)
  let q : ℕ := abortDistComplexity δ ε (prodInputSimplex μ k) (directSum k f)
  let μk : StdSimplex ℝ (Fin k → ι → Bool) := simplexIid μ k
  let prob (P : (Fin k → ι → Bool) → Prop) [DecidablePred P] : ℝ :=
    μk.weights.sum fun w u => u * if P w then 1 else 0
  have hprob_nonneg : ∀ (P : (Fin k → ι → Bool) → Prop) [DecidablePred P], 0 ≤ prob P :=
    fun P _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (μk.weights_nonneg w) (by split_ifs <;> norm_num)
  have hprob_le_one : ∀ (P : (Fin k → ι → Bool) → Prop) [DecidablePred P], prob P ≤ 1 :=
    fun P _ => StdSimplex.sum_mul_le_of_forall_le fun _ _ => by split_ifs <;> norm_num
  have hprob_mono : ∀ (P Q : (Fin k → ι → Bool) → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ w, P w → Q w) → prob P ≤ prob Q := fun P Q _ _ hPQ =>
    Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by
      by_cases hP : P w
      · simp [hP, hPQ w hP]
      · simp [hP]; split_ifs <;> norm_num) (μk.weights_nonneg w)
  let evAbort : (Fin k → ι → Bool) → Prop := fun w => t.eval (Function.uncurry w) = none
  let evErr : (Fin k → ι → Bool) → Prop := fun w =>
    t.eval (Function.uncurry w) ≠ none ∧
      t.eval (Function.uncurry w) ≠ some (directSum k f (Function.uncurry w))
  have hAbort : prob evAbort ≤ δ := by
    rw [distAbortProb_eq_sum, prodInputSimplex, sum_simplexMap] at ht_abort
    exact ht_abort
  have hErr : prob evErr ≤ ε := by
    rw [distAbortErrProb_eq_sum, prodInputSimplex, sum_simplexMap] at ht_err
    exact ht_err
  let evPref : ℕ → (Fin k → ι → Bool) → Prop := fun m w =>
    ∃ v : Fin k → β, t.eval (Function.uncurry w) = some v ∧
      ∀ j : Fin k, j.val < m → v j = f (w j)
  have hPref0 : prob (evPref 0) = 1 - prob evAbort := by
    have hsum1 : prob (evPref 0) + prob evAbort = 1 := by
      dsimp only [prob, evPref, evAbort]
      rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
      trans (∑ w ∈ μk.weights.support, μk.weights w)
      · refine Finset.sum_congr rfl fun w _ => ?_
        cases ht : t.eval (Function.uncurry w) with
        | none => simp
        | some v => simp
      · exact μk.total
    linarith
  have hPrefk : 1 - prob evAbort - prob evErr ≤ prob (evPref k) := by
    have hsum1 : prob (evPref k) + prob evAbort + prob evErr = 1 := by
      dsimp only [prob, evPref, evAbort, evErr]
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      trans (∑ w ∈ μk.weights.support, μk.weights w)
      · refine Finset.sum_congr rfl fun w _ => ?_
        have hcases : t.eval (Function.uncurry w) = none ∨
            ∃ v : Fin k → β, t.eval (Function.uncurry w) = some v := by
          cases t.eval (Function.uncurry w) <;> simp
        rcases hcases with ht | ⟨v, ht⟩
        · simp [ht]
        · have heq_iff : (∀ j : Fin k, j.val < k → v j = f (w j)) ↔
              v = directSum k f (Function.uncurry w) := by
            constructor
            · intro h; funext j; exact h j j.isLt
            · intro h j _; exact congrFun h j
          simp only [ht, Option.some.injEq, exists_eq_left', reduceCtorEq,
            not_false_eq_true, true_and, ne_eq, heq_iff]
          by_cases hv : v = directSum k f (Function.uncurry w) <;> simp [hv]
      · exact μk.total
    linarith
  have hPref_pos : ∀ m : ℕ, m ≤ k → 0 < prob (evPref m) := fun m hm => by
    have hge : prob (evPref k) ≤ prob (evPref m) :=
      hprob_mono _ _ fun w ⟨v, hv, hall⟩ => ⟨v, hv, fun j hj => hall j (lt_of_lt_of_le hj hm)⟩
    linarith
  let evCoordErr (i : Fin k) : (Fin k → ι → Bool) → Prop := fun w =>
    ∃ v : Fin k → β, t.eval (Function.uncurry w) = some v ∧
      (∀ j : Fin k, j < i → v j = f (w j)) ∧ v i ≠ f (w i)
  have hsplit_pref : ∀ i : Fin k,
      prob (evPref (i.val + 1)) + prob (evCoordErr i) = prob (evPref i.val) := fun i => by
    dsimp only [prob, evPref, evCoordErr]
    rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hcases : t.eval (Function.uncurry w) = none ∨
        ∃ v : Fin k → β, t.eval (Function.uncurry w) = some v := by
      cases t.eval (Function.uncurry w) <;> simp
    rcases hcases with ht | ⟨v, ht⟩
    · simp [ht]
    · simp only [ht, Option.some.injEq, exists_eq_left']
      have hsucc_iff : (∀ j : Fin k, j.val < i.val + 1 → v j = f (w j)) ↔
          (∀ j : Fin k, j.val < i.val → v j = f (w j)) ∧ v i = f (w i) := by
        constructor
        · intro h; exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h i (Nat.lt_succ_self _)⟩
        · rintro ⟨hpre, hi⟩ j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact hpre j hlt
          · have : j = i := Fin.ext heq; subst this; exact hi
      have hfin_iff : (∀ j : Fin k, j < i → v j = f (w j)) ↔
          (∀ j : Fin k, j.val < i.val → v j = f (w j)) := Iff.rfl
      simp only [hsucc_iff, hfin_iff]
      split_ifs <;> simp_all
  have hprod_tel : ∏ i : Fin k, (prob (evPref (i.val + 1)) / prob (evPref i.val)) =
      prob (evPref k) / prob (evPref 0) := by
    have htel : ∀ m : ℕ, m ≤ k →
        (∏ j ∈ Finset.range m, (prob (evPref (j + 1)) / prob (evPref j))) =
          prob (evPref m) / prob (evPref 0) := by
      intro m
      induction m with
      | zero => intro _; rw [Finset.prod_range_zero, div_self (hPref_pos 0 (Nat.zero_le k)).ne']
      | succ m ih =>
        intro hm
        rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hm)]
        have hpm := (hPref_pos m (Nat.le_of_succ_le hm)).ne'
        field_simp [hpm]
    rw [Fin.prod_univ_eq_prod_range (fun j => prob (evPref (j + 1)) / prob (evPref j)) k]
    exact htel k le_rfl
  let badErr : Finset (Fin k) :=
    Finset.univ.filter fun i => 12 * ε / (k : ℝ) < prob (evCoordErr i) / prob (evPref i.val)
  have hbadErr_card : (badErr.card : ℝ) ≤ (k : ℝ) / 3 := by
    by_contra hgt
    push Not at hgt
    have hlow : 1 - 2 * ε ≤ prob (evPref k) / prob (evPref 0) := by
      have hp0 : 0 < prob (evPref 0) := hPref_pos 0 (Nat.zero_le k)
      rw [le_div_iff₀ hp0, hPref0]
      have h1 : 1 - prob evAbort ≥ 1 / 2 := by linarith
      nlinarith
    have hfac_nonneg : ∀ i : Fin k, 0 ≤ prob (evPref (i.val + 1)) / prob (evPref i.val) :=
      fun i => div_nonneg (hprob_nonneg _) (hPref_pos i.val (le_of_lt i.isLt)).le
    have hfac_le_one : ∀ i : Fin k, prob (evPref (i.val + 1)) / prob (evPref i.val) ≤ 1 :=
      fun i => (div_le_one (hPref_pos i.val (le_of_lt i.isLt))).mpr
        (by linarith [hsplit_pref i, hprob_nonneg (evCoordErr i)])
    have hbad_lt : ∀ i ∈ badErr,
        prob (evPref (i.val + 1)) / prob (evPref i.val) < 1 - 12 * ε / (k : ℝ) := by
      intro i hi
      have hmem := (Finset.mem_filter.mp hi).2
      have hpi := hPref_pos i.val (le_of_lt i.isLt)
      have hsub : prob (evPref (i.val + 1)) / prob (evPref i.val) =
          1 - prob (evCoordErr i) / prob (evPref i.val) := by
        have := hsplit_pref i
        field_simp [hpi.ne']
        linarith
      linarith
    have hbad_ne : badErr.Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < badErr.card := lt_trans (by positivity) hgt
      exact_mod_cast this
    rcases eq_or_lt_of_le hε0 with rfl | hεpos
    · obtain ⟨i, hi⟩ := hbad_ne
      have hpi := hPref_pos i.val (le_of_lt i.isLt)
      have hlt0 : 0 < prob (evCoordErr i) / prob (evPref i.val) := by
        simpa using (Finset.mem_filter.mp hi).2
      have hce : 0 < prob (evCoordErr i) := (div_pos_iff_of_pos_right hpi).mp hlt0
      have hle0 : prob (evCoordErr i) ≤ prob evErr :=
        hprob_mono _ _ fun w ⟨v, hv, _, hne⟩ => by
          refine ⟨by simp [hv], ?_⟩
          intro heq
          rw [hv, Option.some.injEq] at heq
          exact hne (by simpa [directSum_apply, Function.uncurry] using congrFun heq i)
      linarith
    · have hprod_le : prob (evPref k) / prob (evPref 0) ≤
          ∏ i ∈ badErr, (prob (evPref (i.val + 1)) / prob (evPref i.val)) := by
        rw [← hprod_tel, ← Finset.prod_mul_prod_compl badErr]
        have hcompl_le1 :
            ∏ i ∈ badErrᶜ, (prob (evPref (i.val + 1)) / prob (evPref i.val)) ≤ 1 := by
          induction badErrᶜ using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            exact (mul_le_mul_of_nonneg_right (hfac_le_one a)
              (Finset.prod_nonneg fun i _ => hfac_nonneg i)).trans (by linarith)
        exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => hfac_nonneg i) hcompl_le1
      have hexp_each : ∀ i ∈ badErr,
          prob (evPref (i.val + 1)) / prob (evPref i.val) ≤ Real.exp (-(12 * ε / (k : ℝ))) :=
        fun i hi => by
          have h1 := (hbad_lt i hi).le
          have h2 := Real.add_one_le_exp (-(12 * ε / (k : ℝ)))
          linarith
      have hprod_exp : (∏ i ∈ badErr, (prob (evPref (i.val + 1)) / prob (evPref i.val))) ≤
          Real.exp (-(12 * ε / (k : ℝ)) * (badErr.card : ℝ)) := by
        have hsub_prod : ∀ s : Finset (Fin k), s ⊆ badErr →
            (∏ i ∈ s, (prob (evPref (i.val + 1)) / prob (evPref i.val))) ≤
              ∏ _i ∈ s, Real.exp (-(12 * ε / (k : ℝ))) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hsub
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hexp_each a (hsub (Finset.mem_insert_self a s)))
              (ih (fun x hx => hsub (Finset.mem_insert_of_mem hx)))
              (Finset.prod_nonneg fun i _ => hfac_nonneg i) (Real.exp_pos _).le
        calc (∏ i ∈ badErr, (prob (evPref (i.val + 1)) / prob (evPref i.val)))
            ≤ ∏ _i ∈ badErr, Real.exp (-(12 * ε / (k : ℝ))) := hsub_prod badErr subset_rfl
          _ = (Real.exp (-(12 * ε / (k : ℝ)))) ^ badErr.card := Finset.prod_const _
          _ = Real.exp ((badErr.card : ℝ) * -(12 * ε / (k : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-(12 * ε / (k : ℝ)) * (badErr.card : ℝ)) := by ring_nf
      have hexp_lt : Real.exp (-(12 * ε / (k : ℝ)) * (badErr.card : ℝ)) < Real.exp (-4 * ε) := by
        apply Real.exp_lt_exp.mpr
        have hmul : 4 * ε < (12 * ε / (k : ℝ)) * (badErr.card : ℝ) := by
          have : (12 * ε / (k : ℝ)) * ((k : ℝ) / 3) = 4 * ε := by field_simp; ring
          rw [← this]
          exact mul_lt_mul_of_pos_left hgt (by positivity)
        linarith
      have hfinal := exp_neg_four_mul_lt hεpos hε1
      linarith
  let expQ (i : Fin k) : ℝ :=
    μk.weights.sum fun w u => u * (coordQueries t i (Function.uncurry w) : ℝ)
  have hexpQ_nonneg : ∀ i, 0 ≤ expQ i := fun i =>
    Finset.sum_nonneg fun w _ => mul_nonneg (μk.weights_nonneg w) (Nat.cast_nonneg _)
  have hsum_expQ : ∑ i : Fin k, expQ i ≤ (q : ℝ) := by
    dsimp only [expQ]
    simp_rw [Finsupp.sum]
    rw [Finset.sum_comm]
    trans (μk.weights.sum fun w u => u * (t.cost (Function.uncurry w) : ℝ))
    · refine le_of_eq (Finset.sum_congr rfl fun w _ => ?_)
      rw [← Finset.mul_sum, ← Nat.cast_sum, sum_coordQueries]
    · exact StdSimplex.sum_mul_le_of_forall_le fun w _ => by
        exact_mod_cast (t.cost_le_depth (Function.uncurry w)).trans_eq ht_depth
  let badQ : Finset (Fin k) := Finset.univ.filter fun i => 3 * (q : ℝ) / (k : ℝ) < expQ i
  have hbadQ_card : (badQ.card : ℝ) < (k : ℝ) / 3 := by
    by_contra hge
    push Not at hge
    have hbadQ_ne : badQ.Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < badQ.card := lt_of_lt_of_le (by positivity) hge
      exact_mod_cast this
    have hlt : ∑ i ∈ badQ, (3 * (q : ℝ) / (k : ℝ)) < ∑ i ∈ badQ, expQ i :=
      Finset.sum_lt_sum_of_nonempty hbadQ_ne fun i hi => (Finset.mem_filter.mp hi).2
    have hle : ∑ i ∈ badQ, expQ i ≤ ∑ i : Fin k, expQ i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hexpQ_nonneg i
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hmul : (q : ℝ) ≤ (badQ.card : ℝ) * (3 * (q : ℝ) / (k : ℝ)) := by
      calc (q : ℝ) = ((k : ℝ) / 3) * (3 * (q : ℝ) / (k : ℝ)) := by field_simp
        _ ≤ (badQ.card : ℝ) * (3 * (q : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hge (by positivity)
    linarith
  have hex_i0 : ∃ i₀ : Fin k, i₀ ∉ badErr ∧ i₀ ∉ badQ := by
    have hlt_card : (badErr ∪ badQ).card < k := by
      have h1 : ((badErr ∪ badQ).card : ℝ) ≤ (badErr.card : ℝ) + (badQ.card : ℝ) := by
        exact_mod_cast Finset.card_union_le badErr badQ
      have h2 : ((badErr ∪ badQ).card : ℝ) < k := by linarith
      exact_mod_cast h2
    have hne : (Finset.univ \ (badErr ∪ badQ)).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨i₀, hi₀⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_union] at hi₀
    push Not at hi₀
    exact ⟨i₀, hi₀.2.1, hi₀.2.2⟩
  obtain ⟨i₀, hi₀_err, hi₀_q⟩ := hex_i0
  have hi₀_err' : prob (evCoordErr i₀) ≤ 12 * ε / (k : ℝ) := by
    have h1 : prob (evCoordErr i₀) / prob (evPref i₀.val) ≤ 12 * ε / (k : ℝ) := by
      by_contra hgt; exact hi₀_err (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hgt⟩)
    have hpi := hPref_pos i₀.val (le_of_lt i₀.isLt)
    have hle1 : prob (evPref i₀.val) ≤ 1 := hprob_le_one _
    have hnn : (0 : ℝ) ≤ 12 * ε / (k : ℝ) := by positivity
    have := (div_le_iff₀ hpi).mp h1
    nlinarith
  have hi₀_q' : expQ i₀ ≤ 3 * (q : ℝ) / (k : ℝ) := by
    by_contra hgt; exact hi₀_q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hgt⟩)
  have hupd_law : ∀ (g : (Fin k → ι → Bool) → ℝ),
      (μk.weights.sum fun z wz => wz * (μ.weights.sum fun x wx =>
        wx * g (Function.update z i₀ x))) = μk.weights.sum fun w ww => ww * g w := by
    intro g
    let d1 : StdSimplex ℝ (Fin k → ι → Bool) :=
      simplexBind μk fun z => μ.map fun x => Function.update z i₀ x
    have hpmf : simplexToPMF d1 = simplexToPMF μk := by
      dsimp only [d1, μk]
      rw [simplexToPMF_bind, simplexToPMF_iid]
      have hmap : (fun z : Fin k → ι → Bool =>
            simplexToPMF (μ.map fun x => Function.update z i₀ x)) =
          (fun z : Fin k → ι → Bool =>
            (simplexToPMF μ).bind fun x => PMF.pure (Function.update z i₀ x)) := by
        funext z
        rw [simplexToPMF_map]
        rfl
      rw [hmap]
      exact Probability.PMF.iid_bind_update (simplexToPMF μ) i₀
    have hweights : d1.weights = μk.weights := by
      ext w
      have h := congrArg (fun p : PMF _ => (p w).toReal) hpmf
      simpa only [simplexToPMF_apply, ENNReal.toReal_ofReal (d1.weights_nonneg w),
        ENNReal.toReal_ofReal (μk.weights_nonneg w)] using h
    have hsum1 : (d1.weights.sum fun w ww => ww * g w) =
        μk.weights.sum fun z wz => wz * (μ.weights.sum fun x wx =>
          wx * g (Function.update z i₀ x)) := by
      dsimp only [d1]
      rw [sum_simplexBind]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only
      rw [sum_simplexMap]
    rw [← hsum1, hweights]
  let evPreErr : (Fin k → ι → Bool) → Prop := fun w =>
    ∃ v : Fin k → β, t.eval (Function.uncurry w) = some v ∧
      ∃ j : Fin k, j < i₀ ∧ v j ≠ f (w j)
  have hPreErr : prob evPreErr ≤ ε :=
    (hprob_mono _ _ fun w ⟨v, hv, j, _, hne⟩ => by
      refine ⟨by simp [hv], ?_⟩
      intro heq
      rw [hv, Option.some.injEq] at heq
      exact hne (by simpa [directSum_apply, Function.uncurry] using congrFun heq j)).trans hErr
  let g1 (z : Fin k → ι → Bool) : ℝ :=
    μ.weights.sum fun x wx => wx * if evAbort (Function.update z i₀ x) then 1 else 0
  let g2 (z : Fin k → ι → Bool) : ℝ :=
    μ.weights.sum fun x wx => wx * if evPreErr (Function.update z i₀ x) then 1 else 0
  let g3 (z : Fin k → ι → Bool) : ℝ :=
    μ.weights.sum fun x wx => wx * if evCoordErr i₀ (Function.update z i₀ x) then 1 else 0
  let g4 (z : Fin k → ι → Bool) : ℝ :=
    μ.weights.sum fun x wx => wx *
      (coordQueries t i₀ (Function.uncurry (Function.update z i₀ x)) : ℝ)
  have hg1_nn : ∀ z, 0 ≤ g1 z := fun z =>
    Finset.sum_nonneg fun x _ => mul_nonneg (μ.weights_nonneg x) (by split_ifs <;> norm_num)
  have hg2_nn : ∀ z, 0 ≤ g2 z := fun z =>
    Finset.sum_nonneg fun x _ => mul_nonneg (μ.weights_nonneg x) (by split_ifs <;> norm_num)
  have hg3_nn : ∀ z, 0 ≤ g3 z := fun z =>
    Finset.sum_nonneg fun x _ => mul_nonneg (μ.weights_nonneg x) (by split_ifs <;> norm_num)
  have hg4_nn : ∀ z, 0 ≤ g4 z := fun z =>
    Finset.sum_nonneg fun x _ => mul_nonneg (μ.weights_nonneg x) (Nat.cast_nonneg _)
  have hmean1 : (μk.weights.sum fun z wz => wz * g1 z) ≤ δ := by
    rw [hupd_law (fun w => if evAbort w then 1 else 0)]; exact hAbort
  have hmean2 : (μk.weights.sum fun z wz => wz * g2 z) ≤ ε := by
    rw [hupd_law (fun w => if evPreErr w then 1 else 0)]; exact hPreErr
  have hmean3 : (μk.weights.sum fun z wz => wz * g3 z) ≤ 12 * ε / (k : ℝ) := by
    rw [hupd_law (fun w => if evCoordErr i₀ w then 1 else 0)]; exact hi₀_err'
  have hmean4 : (μk.weights.sum fun z wz => wz * g4 z) ≤ 3 * (q : ℝ) / (k : ℝ) := by
    rw [hupd_law (fun w => (coordQueries t i₀ (Function.uncurry w) : ℝ))]; exact hi₀_q'
  have hb1 := sum_weights_gt_lt_of_sum_mul_le μk hg1_nn (α := 1 / 4) (by norm_num) hmean1
  have hb2 := sum_weights_gt_lt_of_sum_mul_le μk hg2_nn (α := 1 / 4) (by norm_num) hmean2
  have hb3 := sum_weights_gt_lt_of_sum_mul_le μk hg3_nn (α := 1 / 4) (by norm_num) hmean3
  have hb4 := sum_weights_gt_lt_of_sum_mul_le μk hg4_nn (α := 1 / 4) (by norm_num) hmean4
  have hex_z : ∃ z ∈ μk.weights.support,
      g1 z ≤ 4 * δ ∧ g2 z ≤ 4 * ε ∧ g3 z ≤ 48 * ε / (k : ℝ) ∧
        g4 z ≤ 12 * (q : ℝ) / (k : ℝ) := by
    by_contra hall
    push Not at hall
    let S1 := μk.weights.support.filter fun z => δ / (1 / 4) < g1 z
    let S2 := μk.weights.support.filter fun z => ε / (1 / 4) < g2 z
    let S3 := μk.weights.support.filter fun z => (12 * ε / (k : ℝ)) / (1 / 4) < g3 z
    let S4 := μk.weights.support.filter fun z => (3 * (q : ℝ) / (k : ℝ)) / (1 / 4) < g4 z
    have hcover : μk.weights.support ⊆ ((S1 ∪ S2) ∪ S3) ∪ S4 := by
      intro z hz
      simp only [Finset.mem_union, S1, S2, S3, S4, Finset.mem_filter]
      by_cases h1 : g1 z ≤ 4 * δ
      · by_cases h2 : g2 z ≤ 4 * ε
        · by_cases h3 : g3 z ≤ 48 * ε / (k : ℝ)
          · have h4 := hall z hz h1 h2 h3
            have hq4 : (3 * (q : ℝ) / (k : ℝ)) / (1 / 4) = 12 * (q : ℝ) / (k : ℝ) := by ring
            exact Or.inr ⟨hz, by linarith⟩
          · push Not at h3
            have he4 : (12 * ε / (k : ℝ)) / (1 / 4) = 48 * ε / (k : ℝ) := by ring
            exact Or.inl (Or.inr ⟨hz, by linarith⟩)
        · push Not at h2
          exact Or.inl (Or.inl (Or.inr ⟨hz, by linarith⟩))
      · push Not at h1
        exact Or.inl (Or.inl (Or.inl ⟨hz, by linarith⟩))
    have htot : (1 : ℝ) ≤ ∑ z ∈ ((S1 ∪ S2) ∪ S3) ∪ S4, μk.weights z := by
      rw [← μk.total]
      exact Finset.sum_le_sum_of_subset_of_nonneg hcover fun z _ _ => μk.weights_nonneg z
    have hsum_union : ∀ A B : Finset (Fin k → ι → Bool),
        ∑ z ∈ A ∪ B, μk.weights z ≤ (∑ z ∈ A, μk.weights z) + ∑ z ∈ B, μk.weights z := fun A B => by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg fun z (_ : z ∈ A ∩ B) => μk.weights_nonneg z]
    have hu1 := hsum_union ((S1 ∪ S2) ∪ S3) S4
    have hu2 := hsum_union (S1 ∪ S2) S3
    have hu3 := hsum_union S1 S2
    change ∑ z ∈ S1, μk.weights z < 1 / 4 at hb1
    change ∑ z ∈ S2, μk.weights z < 1 / 4 at hb2
    change ∑ z ∈ S3, μk.weights z < 1 / 4 at hb3
    change ∑ z ∈ S4, μk.weights z < 1 / 4 at hb4
    linarith
  obtain ⟨z, -, hz1, hz2, hz3, hz4⟩ := hex_z
  let budget : ℕ := 120 * q / k
  have ⟨ht'_abort, ht'_err⟩ := lem_ds_Dmu2_simulate_bounds hk μ f t i₀ z hz1 hz2 hz3 hz4
  have hD : abortDistComplexity (1 / 10 + 4 * δ + 4 * ε) (48 * ε / k) μ f ≤ budget :=
    (abortDistComplexity_le_depth ht'_abort ht'_err).trans
      (depth_simulateCoord_le t i₀ z f budget)
  calc k * abortDistComplexity (1 / 10 + 4 * δ + 4 * ε) (48 * ε / k) μ f
      ≤ k * budget := Nat.mul_le_mul_left k hD
    _ ≤ 120 * q := Nat.mul_div_le (120 * q) k

/-- **Result **: Distributional strong direct sum for `0 ≤ δ, ε ≤ 1 / 40`. -/
theorem abort_strong_direct_sum [Finite ι] {k : ℕ} (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 40) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 40)
    (μ : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → β) :
    k * abortDistComplexity (1 / 3) (48 * ε / k) μ f ≤
      120 * abortDistComplexity δ ε (prodInputSimplex μ k) (directSum k f) := by
  have hmono : abortDistComplexity (1 / 3) (48 * ε / k) μ f ≤
      abortDistComplexity (1 / 10 + 4 * δ + 4 * ε) (48 * ε / k) μ f :=
    abortDistComplexity_antitone (by linarith) (by positivity) (by linarith) le_rfl μ f
  exact (Nat.mul_le_mul_left k hmono).trans
    (distributional_strong_direct_sum hk hδ0 (by linarith) hε0 (by linarith) μ f)

end DistributionalDirectSum

/-! ### Result : Strong Direct Sum for Average-Case Query Complexity -/

section MainDirectSumTheorem

variable {ι β : Type*}

/-- Project a direct-sum decision tree onto coordinate `i₀` by fixing all other blocks to `false`.
-/
private def projDirectSumTree {k : ℕ} (i₀ : Fin k) :
    DecisionTree (Fin k × ι) (Fin k → β) → DecisionTree ι β
  | .leaf v => .leaf (v i₀)
  | .node p t₀ t₁ =>
      if p.1 = i₀ then .node p.2 (projDirectSumTree i₀ t₀) (projDirectSumTree i₀ t₁)
      else projDirectSumTree i₀ t₀

/-- Computing a single instance `f(x)` reduces to computing `f^k` with no extra queries or error. -/
theorem avgRandQueryComplexity_le_directSum [Finite ι] {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 ≤ ε) (f : (ι → Bool) → β) :
    avgRandQueryComplexity ε f ≤ avgRandQueryComplexity ε (directSum k f) := by
  classical
  let i₀ : Fin k := ⟨0, hk⟩
  let z0 : Fin k → ι → Bool := fun _ _ => false
  have heval : ∀ (t : DecisionTree (Fin k × ι) (Fin k → β)) (x : ι → Bool),
      (projDirectSumTree i₀ t).eval x =
        t.eval (Function.uncurry (Function.update z0 i₀ x)) i₀ := by
    intro t x
    induction t with
    | leaf v => rfl
    | node p t₀ t₁ ih₀ ih₁ =>
      simp only [projDirectSumTree]
      by_cases hp : p.1 = i₀
      · simp only [hp, ↓reduceIte]
        have hupd : Function.uncurry (Function.update z0 i₀ x) p = x p.2 := by
          simp [Function.uncurry, hp]
        cases hx : x p.2 <;> simp [hupd, hx, ih₀, ih₁]
      · simp only [hp, ↓reduceIte]
        have hupd : Function.uncurry (Function.update z0 i₀ x) p = false := by
          simp [Function.uncurry, Function.update_of_ne hp, z0]
        simp [hupd, ih₀]
  have hcost : ∀ (t : DecisionTree (Fin k × ι) (Fin k → β)) (x : ι → Bool),
      (projDirectSumTree i₀ t).cost x ≤ t.cost (Function.uncurry (Function.update z0 i₀ x)) := by
    intro t x
    induction t with
    | leaf v => simp [projDirectSumTree]
    | node p t₀ t₁ ih₀ ih₁ =>
      simp only [projDirectSumTree]
      by_cases hp : p.1 = i₀
      · simp only [hp, ↓reduceIte]
        have hupd : Function.uncurry (Function.update z0 i₀ x) p = x p.2 := by
          simp [Function.uncurry, hp]
        cases hx : x p.2 <;> simp [hupd, hx] <;> omega
      · simp only [hp, ↓reduceIte]
        have hupd : Function.uncurry (Function.update z0 i₀ x) p = false := by
          simp [Function.uncurry, Function.update_of_ne hp, z0]
        simp only [DecisionTree.cost_node, hupd, Bool.cond_false]
        omega
  refine le_avgRandQueryComplexity hε fun μ c hμ hc => ?_
  refine avgRandQueryComplexity_le (μ := μ.map (projDirectSumTree i₀)) (fun x => ?_) (fun x => ?_)
  · rw [RandomizedDecisionTree.errorProb_eq_sum, sum_simplexMap]
    refine le_trans ?_ (hμ (Function.uncurry (Function.update z0 i₀ x)))
    rw [RandomizedDecisionTree.errorProb_eq_sum]
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg t)
    have hfx : directSum k f (Function.uncurry (Function.update z0 i₀ x)) i₀ = f x := by
      simp [directSum_apply, Function.uncurry]
    by_cases h : t.eval (Function.uncurry (Function.update z0 i₀ x)) =
        directSum k f (Function.uncurry (Function.update z0 i₀ x))
    · have hp : (projDirectSumTree i₀ t).eval x = f x := by rw [heval, h, hfx]
      simp [h, hp]
    · simp only [h, ↓reduceIte]
      split_ifs <;> norm_num
  · rw [RandomizedDecisionTree.expectedCost_map]
    refine le_trans ?_ (hc (Function.uncurry (Function.update z0 i₀ x)))
    rw [RandomizedDecisionTree.expectedCost_eq_sum]
    refine Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcost t x)) (μ.weights_nonneg t)

/-- **Result**: Strong Direct Sum Theorem for
average-case randomized query complexity. For every function `f : (ι → Bool) → β`, every
`k ≥ 2`, and every `0 ≤ ε ≤ 1 / 20`,
`k · R̄_{ε / k}(f) ≤ 38400000 · R̄_ε(f^k)`. -/
theorem strong_direct_sum_avg_query_complexity_explicit [Finite ι] [Inhabited β] {k : ℕ}
    (hk : 2 ≤ k)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 20) (f : (ι → Bool) → β) :
    (k : ℝ) * avgRandQueryComplexity (ε / k) f ≤
      38400000 * avgRandQueryComplexity ε (directSum k f) := by
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  by_cases hsmall : 2880 * ε / (k : ℝ) ≤ 1 / 3
  · let δ : ℝ := 1 / 160
    have hδ0 : 0 < δ := by positivity
    have h1 : avgRandQueryComplexity (2880 * ε / k) f ≤
        10 * (abortRandComplexity (9 / 10) (288 * ε / k) f : ℝ) := by
      have hp := avgRandQueryComplexity_le_div_mul_abortRandComplexity
        (δ := 9 / 10) (ε := 2880 * ε / k) (by norm_num) (by norm_num) (by positivity) f
      have harg : (1 - (9 / 10 : ℝ)) * (2880 * ε / k) = 288 * ε / k := by ring
      have hinv : (1 : ℝ) / (1 - 9 / 10) = 10 := by norm_num
      rwa [harg, hinv] at hp
    have h2 : abortRandComplexity (9 / 10) (288 * ε / k) f ≤
        ⨆ μ : StdSimplex ℝ (ι → Bool),
          abortDistComplexity (1 / 10 + 8 * δ + 8 * ε) (96 * ε / k) μ f := by
      have hanti : abortRandComplexity (9 / 10) (288 * ε / k) f ≤
          abortRandComplexity (3 / 2 * (1 / 10 + 8 * δ + 8 * ε)) (288 * ε / k) f :=
        abortRandComplexity_antitone (by dsimp [δ]; linarith) (by positivity)
          (by dsimp [δ]; linarith) le_rfl f
      have hyao := (yao_minimax_abort (α := 2 / 3) (βc := 1 / 3)
        (δ := 3 / 2 * (1 / 10 + 8 * δ + 8 * ε)) (ε := 288 * ε / k)
        (by norm_num) (by norm_num) (by norm_num) (by dsimp [δ]; linarith) (by positivity) f).2
      have hαδ : (2 / 3 : ℝ) * (3 / 2 * (1 / 10 + 8 * δ + 8 * ε)) =
          1 / 10 + 8 * δ + 8 * ε := by ring
      have hβε : (1 / 3 : ℝ) * (288 * ε / k) = 96 * ε / k := by ring
      rw [hαδ, hβε] at hyao
      exact hanti.trans hyao
    have h3 : k * (⨆ μ : StdSimplex ℝ (ι → Bool),
          abortDistComplexity (1 / 10 + 8 * δ + 8 * ε) (96 * ε / k) μ f) ≤
        120 * abortRandComplexity δ ε (directSum k f) := by
      have hbound : ∀ μ : StdSimplex ℝ (ι → Bool),
          k * abortDistComplexity (1 / 10 + 8 * δ + 8 * ε) (96 * ε / k) μ f ≤
            120 * abortRandComplexity δ ε (directSum k f) := fun μ => by
        have hds := distributional_strong_direct_sum hk1 (δ := 2 * δ) (ε := 2 * ε)
          (by dsimp [δ]; linarith) (by dsimp [δ]; linarith) (by linarith) (by linarith) μ f
        have h1' : 1 / 10 + 4 * (2 * δ) + 4 * (2 * ε) = 1 / 10 + 8 * δ + 8 * ε := by ring
        have h2' : 48 * (2 * ε) / (k : ℝ) = 96 * ε / (k : ℝ) := by ring
        rw [h1', h2'] at hds
        have hyao1 := abortDistComplexity_le_abortRandComplexity (α := 1 / 2) (βc := 1 / 2)
          (δ := δ) (ε := ε) (by norm_num) (by norm_num) (by norm_num) hδ0.le hε0
          (prodInputSimplex μ k) (directSum k f)
        have hδa : δ / (1 / 2 : ℝ) = 2 * δ := by ring
        have hεb : ε / (1 / 2 : ℝ) = 2 * ε := by ring
        rw [hδa, hεb] at hyao1
        exact hds.trans (Nat.mul_le_mul_left 120 hyao1)
      have hsup : (⨆ μ : StdSimplex ℝ (ι → Bool),
          abortDistComplexity (1 / 10 + 8 * δ + 8 * ε) (96 * ε / k) μ f) ≤
          120 * abortRandComplexity δ ε (directSum k f) / k := by
        refine ciSup_le fun μ => (Nat.le_div_iff_mul_le (by omega)).mpr ?_
        simpa [Nat.mul_comm] using hbound μ
      exact (Nat.mul_le_mul_left k hsup).trans (Nat.mul_div_le _ k)
    have h4 := mul_abortRandComplexity_le_avgRandQueryComplexity hδ0 hε0 (directSum k f)
    have h5 := avgRandQueryComplexity_div_le (ε := 2880 * ε / k) (by positivity) hsmall f
    have hdiv_eq : (2880 * ε / (k : ℝ)) / 2880 = ε / (k : ℝ) := by ring
    rw [hdiv_eq] at h5
    have h23 : (k : ℝ) * (abortRandComplexity (9 / 10) (288 * ε / k) f : ℝ) ≤
        120 * (abortRandComplexity δ ε (directSum k f) : ℝ) := by
      have hnat : k * abortRandComplexity (9 / 10) (288 * ε / k) f ≤
          120 * abortRandComplexity δ ε (directSum k f) :=
        (Nat.mul_le_mul_left k h2).trans h3
      exact_mod_cast hnat
    have h4' : (abortRandComplexity δ ε (directSum k f) : ℝ) ≤
        160 * avgRandQueryComplexity ε (directSum k f) := by
      dsimp only [δ] at h4; linarith
    calc (k : ℝ) * avgRandQueryComplexity (ε / k) f
        ≤ (k : ℝ) * (200 * avgRandQueryComplexity (2880 * ε / k) f) :=
          mul_le_mul_of_nonneg_left h5 hkpos.le
      _ ≤ (k : ℝ) * (200 * (10 * (abortRandComplexity (9 / 10) (288 * ε / k) f : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) hkpos.le
      _ = 2000 * ((k : ℝ) * (abortRandComplexity (9 / 10) (288 * ε / k) f : ℝ)) := by ring
      _ ≤ 2000 * (120 * (abortRandComplexity δ ε (directSum k f) : ℝ)) :=
          mul_le_mul_of_nonneg_left h23 (by norm_num)
      _ ≤ 2000 * (120 * (160 * avgRandQueryComplexity ε (directSum k f))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4' (by norm_num)) (by norm_num)
      _ = 38400000 * avgRandQueryComplexity ε (directSum k f) := by ring
  · push Not at hsmall
    have hk_le : (k : ℝ) ≤ 432 := by
      have hmul := (lt_div_iff₀ hkpos).mp hsmall
      nlinarith
    have hanti : avgRandQueryComplexity (ε / k) f ≤ avgRandQueryComplexity (ε / 2880) f :=
      avgRandQueryComplexity_antitone (by positivity)
        (div_le_div_of_nonneg_left hε0 (by positivity) (by linarith)) f
    have hamp := avgRandQueryComplexity_div_le hε0 (by linarith) f
    have hred := avgRandQueryComplexity_le_directSum hk1 hε0 f
    have hnn := avgRandQueryComplexity_nonneg hε0 (directSum k f)
    have hle1 : avgRandQueryComplexity (ε / k) f ≤
        200 * avgRandQueryComplexity ε (directSum k f) :=
      hanti.trans (hamp.trans (mul_le_mul_of_nonneg_left hred (by norm_num)))
    calc (k : ℝ) * avgRandQueryComplexity (ε / k) f
        ≤ 432 * (200 * avgRandQueryComplexity ε (directSum k f)) :=
          mul_le_mul hk_le hle1 (avgRandQueryComplexity_nonneg (by positivity) f) (by norm_num)
      _ ≤ 38400000 * avgRandQueryComplexity ε (directSum k f) := by linarith

/-- **Result **: Strong Direct Sum Theorem for average-case randomized query
complexity. There exists a universal constant `c > 0` such that for every Boolean function
`f : (Fin n → Bool) → Bool`, every `k ≥ 2`, and every `0 ≤ ε ≤ 1 / 20`,
`R̄_ε(f^k) ≥ c · k · R̄_{ε / k}(f)`. -/
theorem strong_direct_sum_avg_query_complexity :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n k : ℕ) (_ : 2 ≤ k) (ε : ℝ) (_ : 0 ≤ ε) (_ : ε ≤ 1 / 20)
        (f : (Fin n → Bool) → Bool),
        c * (k : ℝ) * avgRandQueryComplexity (ε / k) f ≤
          avgRandQueryComplexity ε (directSum k f) := by
  refine ⟨1 / 38400000, by norm_num, fun n k hk ε hε0 hε1 f => ?_⟩
  have h := strong_direct_sum_avg_query_complexity_explicit hk hε0 hε1 f
  linarith

end MainDirectSumTheorem

end CslibFrontier.Computability.QueryComplexity
