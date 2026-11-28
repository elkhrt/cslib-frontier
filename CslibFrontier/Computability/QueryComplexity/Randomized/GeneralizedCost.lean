module

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Cost
public import CslibFrontier.Computability.QueryComplexity.Randomized.DistributionalCost
public import CslibFrontier.Computability.QueryComplexity.Randomized.ZeroError
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.Computability.DecisionTree.Dual
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Generalized and local cost functions for randomized decision trees

This module introduces generalized input- and variable-dependent query cost functions for
deterministic and randomized Boolean decision trees, together with local (bit-dependent) cost
functions, linearity and monotonicity properties, Fubini-style expectation identities, a
distributional lower bound principle for zero-error randomized query complexity, and coordinate
reindexing invariance of `Cslib.QueryComplexity.zeroErrorComplexity`.

## Main definitions

* `CslibFrontier.QueryComplexity.CostFunction`: real-valued cost assigned to querying a variable
  `z : ι` on a Boolean assignment `σ : ι → Bool`.
* `CslibFrontier.QueryComplexity.localCost`: local cost function whose charge for querying `z`
  depends only on `z` and the bit value `σ z`.
* `CslibFrontier.QueryComplexity.unitCost`: constant unit cost charging `1` per queried variable.
* `CslibFrontier.QueryComplexity.detGenCost`: deterministic generalized cost summed over the set
  of variables queried by a decision tree.
* `CslibFrontier.QueryComplexity.randGenCost`: expected generalized cost of a randomized decision
  tree on a fixed input.
* `CslibFrontier.QueryComplexity.expGenCost`: expected generalized cost of a randomized decision
  tree over an input distribution.

## Main results

* `CslibFrontier.QueryComplexity.detGenCost_linear`, `detGenCost_mono`, `randGenCost_linear`,
  `randGenCost_mono`, `expGenCost_linear`, `expGenCost_sub`, `expGenCost_mono`: linearity and
  monotonicity of deterministic, randomized, and distributional generalized costs.
* `CslibFrontier.QueryComplexity.expGenCost_eq_sum_trees`, `expGenCost_eq_sum_trees_fin`: Fubini
  identities swapping the expectations over random trees and random inputs.
* `CslibFrontier.QueryComplexity.le_zeroErrorComplexity_of_expGenCost_unit`: Yao-style
  distributional lower bound principle for `Cslib.QueryComplexity.zeroErrorComplexity`.
* `CslibFrontier.QueryComplexity.zeroErrorComplexity_congr_equiv`: invariance of
  `Cslib.QueryComplexity.zeroErrorComplexity` under equivalences of the input coordinate type.
-/

public section

namespace CslibFrontier.QueryComplexity

open Cslib Convexity Finset
open scoped BigOperators

/-- A generalized cost function relative to a variable set `ι`: assigns a real cost to querying
variable `z` when the input assignment is `σ`. -/
abbrev CostFunction (ι : Type*) : Type _ := (ι → Bool) → ι → ℝ

/-- A local cost function `c = (c₀, c₁)` whose charge on querying `z` depends only on `σ z`. -/
@[expose] def localCost {ι : Type*} (c₀ c₁ : ι → ℝ) : CostFunction ι :=
  fun σ z ↦ cond (σ z) (c₁ z) (c₀ z)

/-- The unit local cost function charging `1` for every queried variable regardless of its bit. -/
@[expose] def unitCost {ι : Type*} : CostFunction ι :=
  localCost (fun _ ↦ 1) (fun _ ↦ 1)

theorem localCost_apply {ι : Type*} (c₀ c₁ : ι → ℝ) (σ : ι → Bool) (z : ι) :
    localCost c₀ c₁ σ z = cond (σ z) (c₁ z) (c₀ z) :=
  rfl

@[simp]
theorem unitCost_apply {ι : Type*} (σ : ι → Bool) (z : ι) : unitCost σ z = 1 := by
  simp only [unitCost, localCost, Bool.cond_self]

/-- The cost of a deterministic decision tree `Q` under cost function `φ` on input `σ`: the sum
of `φ σ z` over all variables `z` queried by `Q` on `σ`. -/
def detGenCost {ι β : Type*} [DecidableEq ι] (Q : DecisionTree ι β) (φ : CostFunction ι)
    (σ : ι → Bool) : ℝ :=
  ∑ z ∈ Q.queries σ, φ σ z

/-- Expansion of `detGenCost` as a finite sum over `Q.queries σ`. -/
theorem detGenCost_eq_sum {ι β : Type*} [DecidableEq ι] (Q : DecisionTree ι β)
    (φ : CostFunction ι) (σ : ι → Bool) :
    detGenCost Q φ σ = ∑ z ∈ Q.queries σ, φ σ z := by
  rfl

@[simp]
theorem detGenCost_leaf {ι β : Type*} [DecidableEq ι] (b : β) (φ : CostFunction ι)
    (σ : ι → Bool) : detGenCost (.leaf b) φ σ = 0 := by
  simp [detGenCost]

/-- Linearity of deterministic generalized cost in the cost function. -/
theorem detGenCost_linear {ι β : Type*} [DecidableEq ι] (Q : DecisionTree ι β)
    (φ ψ : CostFunction ι) (σ : ι → Bool) (a b : ℝ) :
    a * detGenCost Q φ σ + b * detGenCost Q ψ σ =
      detGenCost Q (fun τ z ↦ a * φ τ z + b * ψ τ z) σ := by
  simp only [detGenCost, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Monotonicity of deterministic generalized cost in the cost function. -/
theorem detGenCost_mono {ι β : Type*} [DecidableEq ι] (Q : DecisionTree ι β)
    {φ ψ : CostFunction ι} (h : ∀ τ z, ψ τ z ≤ φ τ z) (σ : ι → Bool) :
    detGenCost Q ψ σ ≤ detGenCost Q φ σ :=
  Finset.sum_le_sum fun z _ ↦ h σ z

/-- Under the unit cost function, `detGenCost` equals the number of distinct variables queried. -/
theorem detGenCost_unit {ι β : Type*} [DecidableEq ι] (Q : DecisionTree ι β) (σ : ι → Bool) :
    detGenCost Q unitCost σ = ((Q.queries σ).card : ℝ) := by
  simp [detGenCost]

/-- Under the unit cost function, `detGenCost` is at most the executed query count `Q.cost σ`. -/
theorem detGenCost_unit_le_cost {ι β : Type*} [DecidableEq ι] (Q : DecisionTree ι β)
    (σ : ι → Bool) : detGenCost Q unitCost σ ≤ (Q.cost σ : ℝ) := by
  rw [detGenCost_unit]
  exact_mod_cast DecisionTree.card_queries_le_cost Q σ

/-- The cost of a randomized decision tree `Q` under cost function `φ` on input `σ`. -/
noncomputable def randGenCost {ι β : Type*} [DecidableEq ι]
    (Q : RandomizedDecisionTree ι β) (φ : CostFunction ι) (σ : ι → Bool) : ℝ :=
  Q.weights.sum fun t w ↦ w * detGenCost t φ σ

/-- The expected cost of a randomized decision tree `Q` under cost function `φ` and input
distribution `μ`. -/
noncomputable def expGenCost {ι β : Type*} [DecidableEq ι]
    (Q : RandomizedDecisionTree ι β) (φ : CostFunction ι)
    (μ : StdSimplex ℝ (ι → Bool)) : ℝ :=
  μ.weights.sum fun σ w ↦ w * randGenCost Q φ σ

@[simp]
theorem randGenCost_single {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β)
    (φ : CostFunction ι) (σ : ι → Bool) :
    randGenCost (StdSimplex.single t) φ σ = detGenCost t φ σ := by
  simp [randGenCost]

/-- Linearity of `randGenCost` in the cost function. -/
theorem randGenCost_linear {ι β : Type*} [DecidableEq ι] (Q : RandomizedDecisionTree ι β)
    (φ ψ : CostFunction ι) (σ : ι → Bool) (a b : ℝ) :
    a * randGenCost Q φ σ + b * randGenCost Q ψ σ =
      randGenCost Q (fun τ z ↦ a * φ τ z + b * ψ τ z) σ := by
  simp only [randGenCost, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← detGenCost_linear]
  ring

/-- Monotonicity of `randGenCost` in the cost function. -/
theorem randGenCost_mono {ι β : Type*} [DecidableEq ι] (Q : RandomizedDecisionTree ι β)
    {φ ψ : CostFunction ι} (h : ∀ τ z, ψ τ z ≤ φ τ z) (σ : ι → Bool) :
    randGenCost Q ψ σ ≤ randGenCost Q φ σ :=
  Finset.sum_le_sum fun t _ ↦
    mul_le_mul_of_nonneg_left (detGenCost_mono t h σ) (Q.weights_nonneg t)

/-- Linearity of `expGenCost` in the cost function. -/
theorem expGenCost_linear {ι β : Type*} [DecidableEq ι] (Q : RandomizedDecisionTree ι β)
    (φ ψ : CostFunction ι) (μ : StdSimplex ℝ (ι → Bool)) (a b : ℝ) :
    a * expGenCost Q φ μ + b * expGenCost Q ψ μ =
      expGenCost Q (fun τ z ↦ a * φ τ z + b * ψ τ z) μ := by
  simp only [expGenCost, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← randGenCost_linear]
  ring

/-- Difference identity for `expGenCost`. -/
theorem expGenCost_sub {ι β : Type*} [DecidableEq ι] (Q : RandomizedDecisionTree ι β)
    (φ ψ : CostFunction ι) (μ : StdSimplex ℝ (ι → Bool)) :
    expGenCost Q φ μ - expGenCost Q ψ μ =
      expGenCost Q (fun τ z ↦ φ τ z - ψ τ z) μ := by
  have h := expGenCost_linear Q φ ψ μ 1 (-1)
  simpa [sub_eq_add_neg] using h

/-- Monotonicity of `expGenCost` in the cost function. -/
theorem expGenCost_mono {ι β : Type*} [DecidableEq ι] (Q : RandomizedDecisionTree ι β)
    {φ ψ : CostFunction ι} (h : ∀ τ z, ψ τ z ≤ φ τ z) (μ : StdSimplex ℝ (ι → Bool)) :
    expGenCost Q ψ μ ≤ expGenCost Q φ μ :=
  Finset.sum_le_sum fun σ _ ↦
    mul_le_mul_of_nonneg_left (randGenCost_mono Q h σ) (μ.weights_nonneg σ)

/-- Fubini swap: expected generalized cost averages deterministic distributional costs over `Q`. -/
theorem expGenCost_eq_sum_trees {ι β : Type*} [DecidableEq ι]
    (Q : RandomizedDecisionTree ι β) (φ : CostFunction ι)
    (μ : StdSimplex ℝ (ι → Bool)) :
    expGenCost Q φ μ =
      Q.weights.sum fun t wt ↦ wt * (μ.weights.sum fun σ wσ ↦ wσ * detGenCost t φ σ) := by
  simp only [expGenCost, randGenCost, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

/-- Fubini swap on finite variable sets with inner `Fintype` sum over all Boolean assignments. -/
theorem expGenCost_eq_sum_trees_fin {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (Q : RandomizedDecisionTree ι β) (φ : CostFunction ι) (μ : StdSimplex ℝ (ι → Bool)) :
    expGenCost Q φ μ =
      Q.weights.sum fun t wt ↦ wt * ∑ σ : ι → Bool, μ.weights σ * detGenCost t φ σ := by
  rw [expGenCost_eq_sum_trees]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only
  congr 1
  exact Finsupp.sum_fintype μ.weights (fun σ wσ ↦ wσ * detGenCost t φ σ) fun _ ↦ zero_mul _

/-- `randGenCost` under `unitCost` is at most `RandomizedDecisionTree.expectedCost`. -/
theorem randGenCost_unit_le_expectedCost {ι β : Type*} [DecidableEq ι]
    (Q : RandomizedDecisionTree ι β) (σ : ι → Bool) :
    randGenCost Q unitCost σ ≤ Q.expectedCost σ := by
  rw [randGenCost, RandomizedDecisionTree.expectedCost_eq_sum]
  exact Finset.sum_le_sum fun t _ ↦
    mul_le_mul_of_nonneg_left (detGenCost_unit_le_cost t σ) (Q.weights_nonneg t)

/-- `expGenCost` under `unitCost` is bounded by any uniform upper bound on `expectedCost`. -/
theorem expGenCost_unit_le_of_expectedCost_le {ι β : Type*} [DecidableEq ι]
    {Q : RandomizedDecisionTree ι β} {c : ℝ}
    (hc : ∀ σ, Q.expectedCost σ ≤ c) (μ : StdSimplex ℝ (ι → Bool)) :
    expGenCost Q unitCost μ ≤ c :=
  StdSimplex.sum_mul_le_of_forall_le fun σ _ ↦
    (randGenCost_unit_le_expectedCost Q σ).trans (hc σ)

/-- Distributional lower bound principle for zero-error randomized query complexity: if every
zero-error randomized decision tree computing `f` has `expGenCost Q unitCost μ ≥ c`, then
`c ≤ Cslib.QueryComplexity.zeroErrorComplexity f`. -/
theorem le_zeroErrorComplexity_of_expGenCost_unit {ι β : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → Bool) → β} {μ : StdSimplex ℝ (ι → Bool)} {c : ℝ}
    (h : ∀ Q : RandomizedDecisionTree ι β, Q.Computes 0 f → c ≤ expGenCost Q unitCost μ) :
    c ≤ Cslib.QueryComplexity.zeroErrorComplexity f :=
  Cslib.QueryComplexity.le_zeroErrorComplexity fun Q _ hQ hd ↦
    (h Q hQ).trans (expGenCost_unit_le_of_expectedCost_le hd μ)

private theorem zeroErrorComplexity_le_of_equiv {α γ β : Type*} [Finite α] [Finite γ]
    (e' : α ≃ γ) {f₁ : (α → Bool) → β} {f₂ : (γ → Bool) → β}
    (h12 : ∀ x, f₂ x = f₁ (x ∘ e')) :
    Cslib.QueryComplexity.zeroErrorComplexity f₂ ≤
      Cslib.QueryComplexity.zeroErrorComplexity f₁ := by
  refine Cslib.QueryComplexity.le_zeroErrorComplexity fun μ c hμ hc ↦ ?_
  let μ' : RandomizedDecisionTree γ β := StdSimplex.map (DecisionTree.mapQueries e') μ
  have hμ' : μ'.Computes 0 f₂ := by
    rw [RandomizedDecisionTree.computes_zero_iff] at hμ ⊢
    intro u hu x
    obtain ⟨t, ht, rfl⟩ := StdSimplex.exists_of_mem_support_map hu
    rw [DecisionTree.eval_mapQueries, hμ t ht, h12]
  have hc' : ∀ x, μ'.expectedCost x ≤ c := by
    intro x
    rw [show μ'.expectedCost x =
        μ.weights.sum (fun t w ↦ w * ((t.mapQueries e').cost x : ℝ)) from
      RandomizedDecisionTree.expectedCost_map μ (DecisionTree.mapQueries e') x]
    have heq : (μ.weights.sum fun t w ↦ w * ((t.mapQueries e').cost x : ℝ)) =
        μ.expectedCost (x ∘ e') := by
      rw [RandomizedDecisionTree.expectedCost_eq_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by dsimp only; rw [DecisionTree.cost_mapQueries]
    rw [heq]
    exact hc (x ∘ e')
  exact Cslib.QueryComplexity.zeroErrorComplexity_le hμ' hc'

/-- Transporting a randomized decision tree along a coordinate equivalence preserves zero-error
computation and expected query cost. -/
theorem zeroErrorComplexity_congr_equiv {ι κ β : Type*} [Finite ι] [Finite κ]
    (e : ι ≃ κ) {f : (ι → Bool) → β} {g : (κ → Bool) → β}
    (hfg : ∀ x, g x = f (x ∘ e)) :
    Cslib.QueryComplexity.zeroErrorComplexity g =
      Cslib.QueryComplexity.zeroErrorComplexity f := by
  refine le_antisymm (zeroErrorComplexity_le_of_equiv e hfg)
    (zeroErrorComplexity_le_of_equiv e.symm fun y ↦ ?_)
  have h := hfg (y ∘ e.symm)
  have hcomp : (y ∘ e.symm) ∘ e = y := by funext i; simp
  rw [hcomp] at h
  exact h.symm

end CslibFrontier.QueryComplexity
