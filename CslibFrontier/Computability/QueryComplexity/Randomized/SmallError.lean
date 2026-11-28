/-
Copyright (c) 2026 Formalized Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Randomized
import Mathlib.Data.Fintype.Pi

/-!
# Small-error randomized decision tree complexity equals deterministic complexity

When a randomized decision tree `μ` has total failure probability strictly less than `1` summed
across a finite set `s` of inputs, some deterministic tree in the support of `μ` agrees with `f` on
all of `s` (`Cslib.RandomizedDecisionTree.exists_mem_support_eval_eq_of_sum_errorProb_lt_one`).

Over `n = Fintype.card ι` Boolean variables there are `2 ^ n` inputs, so any randomized decision
tree computing `f` with worst-case error `ε < 1 / 2 ^ n` contains in its support a deterministic
decision tree of no greater depth that computes `f` on every input
(`Cslib.RandomizedDecisionTree.Computes.exists_computes_of_lt`). Consequently, below the
exponentially small error threshold `1 / 2 ^ Fintype.card ι`, randomness gives no worst-case query
advantage over deterministic decision trees: `R_ε(f) = D(f) = R_0(f)`
(`Cslib.QueryComplexity.randomizedComplexity_eq_complexity_of_lt`,
`Cslib.QueryComplexity.randomizedComplexity_eq_randomizedComplexity_zero_of_lt`).

## Main results

* `Cslib.RandomizedDecisionTree.exists_mem_support_eval_eq_of_sum_errorProb_lt_one`: union-bound
  derandomization on any finite set of inputs where total error probability is `< 1`.
* `Cslib.RandomizedDecisionTree.Computes.exists_computes_of_lt`: derandomization of randomized
  decision trees with error `< 1 / 2 ^ Fintype.card ι`.
* `Cslib.QueryComplexity.randomizedComplexity_eq_complexity_of_lt`: `R_ε(f) = D(f)` whenever
  `ε < 1 / 2 ^ Fintype.card ι`.
* `Cslib.QueryComplexity.randomizedComplexity_eq_randomizedComplexity_zero_of_lt`:
  `R_ε(f) = R_0(f)` whenever `ε < 1 / 2 ^ Fintype.card ι`.
-/

public section

open scoped NNReal BigOperators

namespace Cslib

open Convexity Finset

namespace RandomizedDecisionTree

variable {ι β : Type*}

/-- Sum of pointwise error probabilities over a finite input set `s`, expressed as an expectation
over the sampled deterministic decision trees. -/
theorem sum_errorProb_eq [DecidableEq β] (μ : RandomizedDecisionTree ι β)
    (f : (ι → Bool) → β) (s : Finset (ι → Bool)) :
    ∑ x ∈ s, μ.errorProb f x =
      μ.weights.sum fun t w => w * ∑ x ∈ s, if t.eval x = f x then (0 : ℝ) else 1 := by
  simp_rw [errorProb_eq_sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Union-bound derandomization on a finite input set**: if the failure probabilities of `μ`
across `x ∈ s` sum to strictly less than `1`, then some deterministic decision tree in the support
of `μ` evaluates `f` without error on all of `s` and has depth at most `μ.depth`. -/
theorem exists_mem_support_eval_eq_of_sum_errorProb_lt_one
    {μ : RandomizedDecisionTree ι β} {f : (ι → Bool) → β} {s : Finset (ι → Bool)}
    (hsum : ∑ x ∈ s, μ.errorProb f x < 1) :
    ∃ t ∈ μ.weights.support, (∀ x ∈ s, t.eval x = f x) ∧ t.depth ≤ μ.depth := by
  classical
  have hex : ∃ t ∈ μ.weights.support, ∀ x ∈ s, t.eval x = f x := by
    by_contra! hbad
    have hge_one : ∀ t ∈ μ.weights.support,
        (1 : ℝ) ≤ ∑ x ∈ s, if t.eval x = f x then (0 : ℝ) else 1 := fun t ht => by
      obtain ⟨x₀, hx₀, hne⟩ := hbad t ht
      refine le_trans ?_
        (Finset.single_le_sum
          (f := fun x => if t.eval x = f x then (0 : ℝ) else 1)
          (fun x _ => by split_ifs <;> norm_num) hx₀)
      simp [hne]
    have h1 : (1 : ℝ) ≤ ∑ x ∈ s, μ.errorProb f x := by
      rw [sum_errorProb_eq]
      calc (1 : ℝ)
          = μ.weights.sum fun _ w => w * 1 := by
            simp only [mul_one]
            exact μ.total.symm
        _ ≤ μ.weights.sum fun t w => w * ∑ x ∈ s, if t.eval x = f x then (0 : ℝ) else 1 :=
            Finset.sum_le_sum fun t ht =>
              mul_le_mul_of_nonneg_left (hge_one t ht) (μ.weights_nonneg t)
    exact not_lt_of_ge h1 hsum
  obtain ⟨t, ht, heval⟩ := hex
  exact ⟨t, ht, heval, depth_le_depth ht⟩

/-- If `μ` computes `f` over finitely many Boolean variables with worst-case error strictly below
`1 / 2 ^ Fintype.card ι`, then some deterministic decision tree in the support of `μ` computes `f`
everywhere with depth at most `μ.depth`. -/
theorem Computes.exists_computes_of_lt [Fintype ι]
    {μ : RandomizedDecisionTree ι β} {ε : ℝ} {f : (ι → Bool) → β}
    (hμ : μ.Computes ε f) (hε : ε < 1 / (2 : ℝ) ^ Fintype.card ι) :
    ∃ t ∈ μ.weights.support, t.Computes f ∧ t.depth ≤ μ.depth := by
  classical
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hsum : ∑ x : ι → Bool, μ.errorProb f x < 1 := by
    calc ∑ x : ι → Bool, μ.errorProb f x
        ≤ ∑ _x : ι → Bool, ε := Finset.sum_le_sum fun x _ => hμ x
      _ = ((2 : ℝ) ^ Fintype.card ι) * ε := by
          simp [Fintype.card_bool]
      _ < 1 := by
          have := (lt_div_iff₀ hpow_pos).mp hε
          linarith
  obtain ⟨t, ht, hall, hdepth⟩ := exists_mem_support_eval_eq_of_sum_errorProb_lt_one hsum
  exact ⟨t, ht, fun x => hall x (Finset.mem_univ x), hdepth⟩

end RandomizedDecisionTree

namespace QueryComplexity

open RandomizedDecisionTree

variable {ι β : Type*} [Fintype ι] {f : (ι → Bool) → β} {ε : ℝ≥0}

/-- **Small-error derandomization of query complexity**: for any error budget
`ε < 1 / 2 ^ Fintype.card ι`, the worst-case randomized decision tree complexity `R_ε(f)` equals
the deterministic decision tree complexity `D(f)`. -/
theorem randomizedComplexity_eq_complexity_of_lt (hε : (ε : ℝ) < 1 / (2 : ℝ) ^ Fintype.card ι)
    (f : (ι → Bool) → β) :
    randomizedComplexity ε f = DecisionTree.complexity f := by
  refine le_antisymm (DecisionTree.randomizedComplexity_le_complexity f) ?_
  obtain ⟨μ, hμ, hd⟩ := exists_computes_depth_eq_randomizedComplexity (ε := ε) f
  obtain ⟨t, -, ht, htd⟩ := hμ.exists_computes_of_lt hε
  exact hd ▸ (DecisionTree.complexity_le_depth ht).trans htd

/-- Below error `1 / 2 ^ Fintype.card ι`, `R_ε(f) = R_0(f)`. -/
theorem randomizedComplexity_eq_randomizedComplexity_zero_of_lt
    (hε : (ε : ℝ) < 1 / (2 : ℝ) ^ Fintype.card ι) (f : (ι → Bool) → β) :
    randomizedComplexity ε f = randomizedComplexity 0 f := by
  rw [randomizedComplexity_eq_complexity_of_lt hε, randomizedComplexity_zero]

end QueryComplexity

end Cslib
