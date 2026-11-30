/-
Copyright (c) 2026 Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib contributors
-/

module

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Composition
public import CslibFrontier.Computability.DecisionTree.Cost
public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Computability.DecisionTree.Prune
public import CslibFrontier.Computability.QueryComplexity.Randomized.DistributionalCost
public import CslibFrontier.Computability.QueryComplexity.Yao
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Sum Theorems for Deterministic and Randomized Decision Tree Complexity

This module develops direct sum theorems for deterministic and bounded-error randomized decision
tree query complexity over arbitrary finite block index types `J` and finite per-block Boolean
variable sets `ι`, formulated for possibly partial relations `R : (ι → Bool) → β → Prop` and
specialized to total functions `f : (ι → Bool) → β`.

## Overview

1. **Relational query complexity and minimax duality:** A deterministic tree computes a relation
   `R` (`ComputesRel`) if it outputs a valid answer on every input in the domain of `R`, which is
   equivalent to solving the totalization `totalizeRel R` everywhere. Deterministic relational
   complexity `detRelComplexity R`, bounded-error randomized relational complexity
   `randRelComplexity ε R`, and distributional relational complexity `distRelComplexity ε ν R`
   extend `Cslib.DecisionTree.complexity`, `Cslib.QueryComplexity.randomizedComplexity`, and
   `Cslib.QueryComplexity.distributionalComplexity`, and satisfy Yao's minimax principle
   (`randRelComplexity_eq_iSup_distRelComplexity`).
2. **Coordinate-independent relations and deterministic direct sum:** Given a multi-block decision
   tree `t : DecisionTree (J × ι) (J → β)`, choosing the shallower branch whenever `t` queries a
   variable outside block `j` yields projected trees `projTree t j` whose depths sum to at most
   `t.depth` (`sum_depth_projTree_le`). When `t` is parsimonious (`IsParsimonious`, i.e., no
   variable is queried twice on any root-to-leaf path), every input to block `j` extends to a full
   input on which `projTree t j` agrees with the `j`-th output of `t` (`exists_eval_projTree_eq`).
   For any coordinate-independent relation `R` (`IsCoordIndependent`), this yields the additive
   lower bound `∑ j, D(R^(j)) ≤ D(R)` (`deterministic_direct_sum`). Pruning to the Cartesian
   product of domains (`pruneToProductDom`) then gives the exact tensor-power identity
   `D(R^{⊗ J}) = |J| · D(R)` (`deterministic_direct_sum_tensor`) and its total-function corollary
   (`deterministic_direct_sum_fun`).
3. **Simultaneous Markov inequality and randomized direct sum:** For any finitely supported
   distribution `P : StdSimplex ℝ Ω` and two nonnegative random variables `A, B` with expectations
   at most `a, b`, there is an outcome in the support with `A ω ≤ a / δ` and `B ω ≤ b / (1 - δ)`
   (`simultaneous_markov`). Combining Yao's minimax principle, coordinate averaging of per-block
   query counts, simultaneous Markov selection of the remaining blocks, block restriction
   (`restrictBlock`), and depth truncation (`truncate`) yields the randomized direct sum lower
   bound `δ^2 · |J| · R_{ε / (1 - δ) + δ}(R) ≤ R_ε(R^{⊗ J})` (`randomized_direct_sum`) and its
   total-function corollary (`randomized_direct_sum_fun`).

## Main definitions

* `CslibFrontier.QueryComplexity.totalizeRel`, `ComputesRel`, `detRelComplexity`,
  `randRelComplexity`, `distRelComplexity`: relational query complexity measures.
* `CslibFrontier.QueryComplexity.relProj`, `IsCoordIndependent`, `tensorPower`, `uncurryRel`,
  `blockProj`: multi-block relations and tensor powers.
* `CslibFrontier.QueryComplexity.IsParsimonious`, `projTree`, `pruneToProductDom`,
  `restrictBlock`, `truncate`: structural decision tree transformations.

## Main results

* `CslibFrontier.QueryComplexity.randRelComplexity_eq_iSup_distRelComplexity`: Yao's minimax
  principle for arbitrary relations.
* `CslibFrontier.QueryComplexity.sum_depth_projTree_le`, `exists_eval_projTree_eq`: depth budget
  and simultaneous evaluation of projected trees.
* `CslibFrontier.QueryComplexity.deterministic_direct_sum`: additive deterministic direct sum for
  coordinate-independent relations.
* `CslibFrontier.QueryComplexity.deterministic_direct_sum_tensor`,
  `deterministic_direct_sum_fun`: exact deterministic direct sum for tensor powers of relations
  and functions.
* `CslibFrontier.QueryComplexity.simultaneous_markov`: simultaneous Markov inequality for two
  nonnegative functions under a finitely supported distribution.
* `CslibFrontier.QueryComplexity.randomized_direct_sum`, `randomized_direct_sum_fun`:
  bounded-error randomized direct sum lower bounds for relations and functions.
-/

@[expose] public section

open scoped NNReal

namespace CslibFrontier.QueryComplexity

open Cslib Cslib.DecisionTree Cslib.BitString Convexity

/-! ## Relational Decision Tree Complexity -/

section RelationalComplexity

variable {ι β : Type*}

/-- Totalization of a relation `R`: outside the domain `{x | ∃ y, R x y}`, every output is
accepted. -/
def totalizeRel (R : (ι → Bool) → β → Prop) : (ι → Bool) → β → Prop :=
  fun x y => R x y ∨ ¬ ∃ y', R x y'

/-- A deterministic decision tree `t` computes a relation `R` if for every input `x` in the domain
of `R`, the output `t.eval x` is related to `x` by `R`. -/
def ComputesRel (t : DecisionTree ι β) (R : (ι → Bool) → β → Prop) : Prop :=
  ∀ x, (∃ y, R x y) → R x (t.eval x)

/-- Computing `R` on its domain is equivalent to satisfying `totalizeRel R` everywhere. -/
theorem computesRel_iff_totalizeRel {t : DecisionTree ι β} {R : (ι → Bool) → β → Prop} :
    ComputesRel t R ↔ ∀ x, totalizeRel R x (t.eval x) := by
  constructor
  · intro ht x
    by_cases hx : ∃ y, R x y
    · exact Or.inl (ht x hx)
    · exact Or.inr hx
  · intro ht x hx
    rcases ht x with h | h
    · exact h
    · exact absurd hx h

/-- For a total function `f`, relational computation of its graph coincides with
`DecisionTree.Computes`. -/
theorem computesRel_eq_iff {t : DecisionTree ι β} {f : (ι → Bool) → β} :
    ComputesRel t (fun x y => y = f x) ↔ t.Computes f :=
  ⟨fun ht x => ht x ⟨f x, rfl⟩, fun ht x _ => ht x⟩

/-- The deterministic decision tree complexity `D(R)` of a relation `R`: the minimum depth of a
deterministic decision tree computing `R`. -/
noncomputable def detRelComplexity (R : (ι → Bool) → β → Prop) : ℕ :=
  sInf {d : ℕ | ∃ t : DecisionTree ι β, ComputesRel t R ∧ t.depth ≤ d}

/-- Every relation over finitely many Boolean variables with nonempty output type is computed by
some deterministic decision tree. -/
theorem exists_computesRel_of_finite [Finite ι] [Nonempty β] (R : (ι → Bool) → β → Prop) :
    ∃ t : DecisionTree ι β, ComputesRel t R := by
  classical
  have := Fintype.ofFinite ι
  let f : (ι → Bool) → β := fun x =>
    if h : ∃ y, R x y then Classical.choose h else Classical.arbitrary β
  obtain ⟨t, ht, _⟩ := DecisionTree.exists_computes f
  refine ⟨t, fun x hx => ?_⟩
  rw [ht x]
  simpa [f, hx] using Classical.choose_spec hx

/-- Any tree computing `R` upper-bounds `detRelComplexity R`. -/
theorem detRelComplexity_le_depth {t : DecisionTree ι β} {R : (ι → Bool) → β → Prop}
    (ht : ComputesRel t R) : detRelComplexity R ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- Over finitely many Boolean variables with nonempty output type, `detRelComplexity R` is attained
by some deterministic decision tree. -/
theorem exists_computesRel_depth_eq [Finite ι] [Nonempty β] (R : (ι → Bool) → β → Prop) :
    ∃ t : DecisionTree ι β, ComputesRel t R ∧ t.depth = detRelComplexity R := by
  obtain ⟨t₀, ht₀⟩ := exists_computesRel_of_finite R
  have hne : {d : ℕ | ∃ t : DecisionTree ι β, ComputesRel t R ∧ t.depth ≤ d}.Nonempty :=
    ⟨t₀.depth, t₀, ht₀, le_rfl⟩
  obtain ⟨t, ht, hle⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hle (detRelComplexity_le_depth ht)⟩

/-- Totalizing a relation does not change its deterministic decision tree complexity. -/
theorem detRelComplexity_totalizeRel (R : (ι → Bool) → β → Prop) :
    detRelComplexity (totalizeRel R) = detRelComplexity R := by
  have h : ∀ t : DecisionTree ι β, ComputesRel t (totalizeRel R) ↔ ComputesRel t R := by
    intro t
    constructor
    · intro ht x ⟨y, hy⟩
      rcases ht x ⟨y, Or.inl hy⟩ with h1 | h2
      · exact h1
      · exact absurd ⟨y, hy⟩ h2
    · intro ht x _
      by_cases hx : ∃ y, R x y
      · exact Or.inl (ht x hx)
      · exact Or.inr hx
  simp only [detRelComplexity, h]

/-- On the graph of a total function `f`, `detRelComplexity` agrees with `DecisionTree.complexity`.
-/
theorem detRelComplexity_eq_complexity [Finite ι] (f : (ι → Bool) → β) :
    detRelComplexity (fun x y => y = f x) = DecisionTree.complexity f := by
  simp only [detRelComplexity, DecisionTree.complexity, computesRel_eq_iff]

/-- The `ε`-error randomized decision tree complexity `R_ε(R)` of a relation `R`, defined via
`Cslib.RandomizedCost.simplexComplexity` on `totalizeRel R`. -/
noncomputable def randRelComplexity (ε : ℝ≥0) (R : (ι → Bool) → β → Prop) : ℕ :=
  (DecisionTree.randomizedCost ι β).simplexComplexity ε (totalizeRel R)

/-- The `ε`-error distributional decision tree complexity `D^ν_ε(R)` of a relation `R` under a
finitely supported input distribution `ν`. -/
noncomputable def distRelComplexity (ε : ℝ≥0) (ν : StdSimplex ℝ (ι → Bool))
    (R : (ι → Bool) → β → Prop) : ℕ :=
  (DecisionTree.randomizedCost ι β).simplexDistributionalComplexity ε ν (totalizeRel R)

/-- On the graph of a total function `f`, `totalizeRel` is equivalent to equality with `f`. -/
theorem totalizeRel_eq_iff (f : (ι → Bool) → β) (x : ι → Bool) (y : β) :
    totalizeRel (fun x y => y = f x) x y ↔ y = f x := by
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd ⟨f x, rfl⟩ h
  · exact Or.inl

/-- On the graph of a total function `f`, `randRelComplexity` agrees with
`Cslib.QueryComplexity.randomizedComplexity`. -/
theorem randRelComplexity_eq_randomizedComplexity [Finite ι] (ε : ℝ≥0) (f : (ι → Bool) → β) :
    randRelComplexity ε (fun x y => y = f x) = Cslib.QueryComplexity.randomizedComplexity ε f := by
  simp only [randRelComplexity, Cslib.QueryComplexity.randomizedComplexity]
  congr 1
  funext x y
  exact propext (totalizeRel_eq_iff f x y)

/-- On the graph of a total function `f`, `distRelComplexity` agrees with
`Cslib.QueryComplexity.distributionalComplexity`. -/
theorem distRelComplexity_eq_distributionalComplexity [Finite ι] (ε : ℝ≥0)
    (ν : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → β) :
    distRelComplexity ε ν (fun x y => y = f x) =
      Cslib.QueryComplexity.distributionalComplexity ε ν f := by
  simp only [distRelComplexity, Cslib.QueryComplexity.distributionalComplexity]
  congr 1
  funext x y
  exact propext (totalizeRel_eq_iff f x y)

/-- Attainment of `randRelComplexity`: there exists a randomized decision tree of depth equal to
`randRelComplexity ε R` solving `totalizeRel R` with worst-case error at most `ε`. -/
theorem exists_computesRandRel_depth_eq [Finite ι] [Nonempty β] (ε : ℝ≥0)
    (R : (ι → Bool) → β → Prop) :
    ∃ μ : RandomizedDecisionTree ι β,
      (∀ x, StdSimplex.errorProb (fun t : DecisionTree ι β => totalizeRel R x (t.eval x)) μ ≤ ε) ∧
        μ.depth = randRelComplexity ε R := by
  obtain ⟨t, ht⟩ := exists_computesRel_of_finite R
  exact RandomizedCost.exists_simplexComplexity_eq
    (C := DecisionTree.randomizedCost ι β) (ε := ε) (R := totalizeRel R)
    ⟨t, computesRel_iff_totalizeRel.mp ht⟩

/-- **Yao's minimax principle for relations** (budget form): `R_ε(R) ≤ d` iff `D^ν_ε(R) ≤ d` for
every input distribution `ν`. -/
theorem randRelComplexity_le_iff_forall_distRelComplexity_le [Finite ι] [Nonempty β]
    (ε : ℝ≥0) (R : (ι → Bool) → β → Prop) (d : ℕ) :
    randRelComplexity ε R ≤ d ↔ ∀ ν : StdSimplex ℝ (ι → Bool), distRelComplexity ε ν R ≤ d := by
  obtain ⟨t, ht⟩ := exists_computesRel_of_finite R
  exact RandomizedCost.simplexComplexity_le_iff_forall_simplexDistributionalComplexity_le
    (C := DecisionTree.randomizedCost ι β) (ε := ε) (R := totalizeRel R)
    ⟨t, computesRel_iff_totalizeRel.mp ht⟩

/-- **Yao's minimax principle for relations** (supremum form): `R_ε(R) = ⨆ ν, D^ν_ε(R)`. -/
theorem randRelComplexity_eq_iSup_distRelComplexity [Finite ι] [Nonempty β]
    (ε : ℝ≥0) (R : (ι → Bool) → β → Prop) :
    randRelComplexity ε R = ⨆ ν : StdSimplex ℝ (ι → Bool), distRelComplexity ε ν R := by
  obtain ⟨t, ht⟩ := exists_computesRel_of_finite R
  exact RandomizedCost.simplexComplexity_eq_iSup_simplexDistributionalComplexity
    (C := DecisionTree.randomizedCost ι β) (ε := ε) (R := totalizeRel R)
    ⟨t, computesRel_iff_totalizeRel.mp ht⟩

/-- For a relation with nonempty domain, any input distribution `ν` can be replaced by a
distribution `ν'` supported on `{x | ∃ y, R x y}` without decreasing `distRelComplexity`. -/
theorem exists_dom_support_distRelComplexity_ge [Finite ι] [Nonempty β]
    (ε : ℝ≥0) (R : (ι → Bool) → β → Prop) (hdom : ∃ x y, R x y)
    (ν : StdSimplex ℝ (ι → Bool)) :
    ∃ ν' : StdSimplex ℝ (ι → Bool),
      (∀ x ∈ ν'.weights.support, ∃ y, R x y) ∧
      distRelComplexity ε ν R ≤ distRelComplexity ε ν' R := by
  classical
  have := Fintype.ofFinite ι
  let M : ℝ := ∑ x : ι → Bool, if (∃ y, R x y) then ν.weights x else 0
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact ν.weights_nonneg x
    · exact le_rfl
  by_cases hM : M = 0
  · obtain ⟨x₀, y₀, hx₀⟩ := hdom
    refine ⟨StdSimplex.single x₀, ?_, ?_⟩
    · intro x hx
      have hx' : x = x₀ := by
        simpa [StdSimplex.weights_single] using hx
      exact hx' ▸ ⟨y₀, hx₀⟩
    · have herr0 : ν.errorProb (fun x => totalizeRel R x ((DecisionTree.leaf y₀).eval x)) = 0 := by
        rw [StdSimplex.errorProb_eq_sum, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
        apply le_antisymm
        · refine le_trans (Finset.sum_le_sum fun x _ => ?_) hM.le
          by_cases hx : ∃ y, R x y
          · simp only [hx, ↓reduceIte]
            split_ifs
            · rw [mul_zero]; exact ν.weights_nonneg x
            · rw [mul_one]
          · have htot : totalizeRel R x y₀ := Or.inr hx
            simp [hx, htot]
        · exact Finset.sum_nonneg fun x _ =>
            mul_nonneg (ν.weights_nonneg x) (by split_ifs <;> norm_num)
      have herr_le :
          ν.errorProb (fun x => totalizeRel R x ((DecisionTree.randomizedCost ι β).eval
            (DecisionTree.leaf y₀) x)) ≤ ε := by
        change ν.errorProb (fun x => totalizeRel R x ((DecisionTree.leaf y₀).eval x)) ≤ ε
        rw [herr0]
        exact ε.coe_nonneg
      have hle0 : distRelComplexity ε ν R ≤ 0 :=
        RandomizedCost.simplexDistributionalComplexity_le_cost
          (C := DecisionTree.randomizedCost ι β) (m := DecisionTree.leaf y₀) herr_le
      exact hle0.trans (Nat.zero_le _)
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM)
    have hM_le : M ≤ 1 := by
      calc M ≤ ∑ x : ι → Bool, ν.weights x := by
            refine Finset.sum_le_sum fun x _ => ?_
            split_ifs
            · exact le_rfl
            · exact ν.weights_nonneg x
        _ = 1 := by simp
    let ν' : StdSimplex ℝ (ι → Bool) :=
      { weights := Finsupp.equivFunOnFinite.symm fun x =>
          if (∃ y, R x y) then ν.weights x / M else 0
        nonneg := fun x => by
          change 0 ≤ if (∃ y, R x y) then ν.weights x / M else 0
          split_ifs
          · exact div_nonneg (ν.weights_nonneg x) hM_nonneg
          · exact le_rfl
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          have hsum : (∑ x : ι → Bool,
              if (∃ y, R x y) then ν.weights x / M else 0) = M / M := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> simp [zero_div]
          exact hsum.trans (div_self hM) }
    refine ⟨ν', ?_, ?_⟩
    · intro x hx
      rw [Finsupp.mem_support_iff] at hx
      by_contra hnx
      exact hx (by change (if (∃ y, R x y) then ν.weights x / M else 0) = 0; simp [hnx])
    · obtain ⟨t₀, ht₀⟩ := exists_computesRel_of_finite R
      obtain ⟨t, ht_err, ht_depth⟩ :=
        RandomizedCost.exists_simplexDistributionalComplexity_eq
          (C := DecisionTree.randomizedCost ι β) (ε := ε) (R := totalizeRel R) ν'
          ⟨t₀, computesRel_iff_totalizeRel.mp ht₀⟩
      have h_err_le :
          ν.errorProb (fun x => totalizeRel R x (t.eval x)) ≤
            ν'.errorProb (fun x => totalizeRel R x (t.eval x)) := by
        rw [StdSimplex.errorProb_eq_sum, StdSimplex.errorProb_eq_sum,
          Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
          Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases htot : totalizeRel R x (t.eval x)
        · simp [htot]
        · have hx : ∃ y, R x y := by
            by_contra hnx
            exact htot (Or.inr hnx)
          simp only [htot, ↓reduceIte, mul_one]
          change ν.weights x ≤ if (∃ y, R x y) then ν.weights x / M else 0
          simp only [hx, ↓reduceIte]
          exact (le_div_iff₀ hM_pos).mpr (mul_le_of_le_one_right (ν.weights_nonneg x) hM_le)
      exact (RandomizedCost.simplexDistributionalComplexity_le_cost
        (C := DecisionTree.randomizedCost ι β) (h_err_le.trans ht_err)).trans ht_depth.le

end RelationalComplexity

/-! ## Multi-Block Relations, Coordinate Independence, and Tensor Powers -/

section MultiBlockRelations

variable {J ι β γ : Type*}

/-- The `j`-th projected relation `R^(j)` of a multi-block relation `R`. -/
def relProj (R : (J → ι → Bool) → (J → β) → Prop) (j : J) :
    (J → ι → Bool) → β → Prop :=
  fun x y => ∃ ys : J → β, ys j = y ∧ R x ys

/-- A multi-block relation `R` is coordinate-independent if for every block `j`, the projected
relation `relProj R j` depends only on the `j`-th input block `x j`. -/
def IsCoordIndependent (R : (J → ι → Bool) → (J → β) → Prop) : Prop :=
  ∀ j : J, ∀ x x' : J → ι → Bool, x j = x' j → ∀ y : β, relProj R j x y ↔ relProj R j x' y

/-- The `J`-fold tensor power `R^{⊗ J}` of a relation `R : (ι → Bool) → β → Prop`. -/
def tensorPower (R : (ι → Bool) → β → Prop) (J : Type*) :
    (J → ι → Bool) → (J → β) → Prop :=
  fun x ys => ∀ j : J, R (x j) (ys j)

/-- Uncurry a multi-block relation on `J → ι → Bool` to one on `J × ι → Bool`. -/
def uncurryRel (R : (J → ι → Bool) → γ → Prop) : (J × ι → Bool) → γ → Prop :=
  fun x y => R (Function.curry x) y

/-- Single-block projection obtained from `relProj R j` by fixing all other blocks to `false`. -/
def blockProj [DecidableEq J] (R : (J → ι → Bool) → (J → β) → Prop) (j : J) :
    (ι → Bool) → β → Prop :=
  fun xj y => relProj R j (fun i => if i = j then xj else fun _ => false) y

/-- The `J`-fold tensor power of a totalized relation is coordinate-independent. -/
theorem isCoordIndependent_tensorPower_totalizeRel [Nonempty β]
    (R : (ι → Bool) → β → Prop) (J : Type*) :
    IsCoordIndependent (tensorPower (totalizeRel R) J) := by
  classical
  intro j x x' hxj y
  have htot : ∀ z, ∃ w, totalizeRel R z w := fun z => by
    by_cases h : ∃ w, R z w
    · obtain ⟨w, hw⟩ := h
      exact ⟨w, Or.inl hw⟩
    · exact ⟨Classical.arbitrary β, Or.inr h⟩
  constructor
  · rintro ⟨ys, rfl, hys⟩
    refine ⟨fun i => if i = j then ys j else Classical.choose (htot (x' i)), by simp, fun i => ?_⟩
    by_cases hi : i = j
    · subst hi
      simpa [hxj] using hys i
    · simp only [hi, ↓reduceIte]
      exact Classical.choose_spec (htot (x' i))
  · rintro ⟨ys, rfl, hys⟩
    refine ⟨fun i => if i = j then ys j else Classical.choose (htot (x i)), by simp, fun i => ?_⟩
    by_cases hi : i = j
    · subst hi
      simpa [hxj] using hys i
    · simp only [hi, ↓reduceIte]
      exact Classical.choose_spec (htot (x i))

end MultiBlockRelations

/-! ## Parsimonious Trees, Projections, Domain Pruning, Restriction, and Truncation -/

section TreeOperations

variable {J ι β : Type*}

/-- A decision tree is *parsimonious* if no variable appears twice on any root-to-leaf path. -/
def IsParsimonious [DecidableEq ι] : DecisionTree ι β → Prop
  | .leaf _ => True
  | .node i t₀ t₁ =>
      i ∉ t₀.allQueries ∧ i ∉ t₁.allQueries ∧ IsParsimonious t₀ ∧ IsParsimonious t₁

/-- Pruning a tree with a partial assignment `ρ` removes every variable already fixed by `ρ`. -/
theorem not_mem_allQueries_prune [DecidableEq ι] (t : DecisionTree ι β)
    (ρ : PartialAssignment ι) (v : ι) (hv : (ρ v).isSome) :
    v ∉ (t.prune ρ).allQueries := by
  induction t generalizing ρ with
  | leaf b =>
    simp [DecisionTree.prune, DecisionTree.allQueries]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.prune]
    cases hρ : ρ i with
    | some b =>
      cases b
      · exact ih₀ ρ hv
      · exact ih₁ ρ hv
    | none =>
      have hne : v ≠ i := by
        rintro rfl
        simp [hρ] at hv
      have hv₀ : (Function.update ρ i (some false) v).isSome := by
        simpa [Function.update_of_ne hne] using hv
      have hv₁ : (Function.update ρ i (some true) v).isSome := by
        simpa [Function.update_of_ne hne] using hv
      simp only [DecisionTree.allQueries, Finset.mem_insert, Finset.mem_union, not_or]
      exact ⟨hne, ih₀ _ hv₀, ih₁ _ hv₁⟩

/-- Pruning any decision tree produces a parsimonious tree. -/
theorem isParsimonious_prune [DecidableEq ι] (t : DecisionTree ι β) (ρ : PartialAssignment ι) :
    IsParsimonious (t.prune ρ) := by
  induction t generalizing ρ with
  | leaf b =>
    simp [DecisionTree.prune, IsParsimonious]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.prune]
    cases h : ρ i with
    | some b =>
      cases b with
      | false => exact ih₀ ρ
      | true => exact ih₁ ρ
    | none =>
      refine ⟨not_mem_allQueries_prune t₀ _ i (by simp),
        not_mem_allQueries_prune t₁ _ i (by simp), ih₀ _, ih₁ _⟩

/-- Pruning a decision tree does not increase its structural depth. -/
theorem depth_prune_le [DecidableEq ι] (t : DecisionTree ι β) (ρ : PartialAssignment ι) :
    (t.prune ρ).depth ≤ t.depth := by
  induction t generalizing ρ with
  | leaf b => simp [DecisionTree.prune]
  | node i l r ihl ihr =>
    simp only [DecisionTree.prune]
    cases ρ i with
    | none =>
      simp only [DecisionTree.depth_node]
      have h1 := ihl (Function.update ρ i (some false))
      have h2 := ihr (Function.update ρ i (some true))
      omega
    | some b =>
      cases b with
      | false =>
        simp only [DecisionTree.depth_node]
        have h1 := ihl ρ
        omega
      | true =>
        simp only [DecisionTree.depth_node]
        have h2 := ihr ρ
        omega

/-- Changing a variable that does not occur in `t.allQueries` does not affect `t.eval`. -/
theorem eval_eq_of_not_mem_allQueries [DecidableEq ι] (t : DecisionTree ι β)
    {x y : ι → Bool} {v : ι} (hv : v ∉ t.allQueries) (hxy : ∀ w, w ≠ v → y w = x w) :
    t.eval y = t.eval x :=
  t.eval_eq_of_forall_mem_queries fun w hw =>
    hxy w fun h => hv (h ▸ t.queries_subset_allQueries x hw)

/-- Minimum-depth projection of a multi-block decision tree `t` onto block `j`: queries outside
block `j` are eliminated by taking whichever child has smaller projected depth. -/
def projTree [DecidableEq J] : DecisionTree (J × ι) (J → β) → J → DecisionTree ι β
  | .leaf b, j => .leaf (b j)
  | .node (i, p) t₀ t₁, j =>
      if i = j then
        .node p (projTree t₀ j) (projTree t₁ j)
      else if (projTree t₀ j).depth ≤ (projTree t₁ j).depth then
        projTree t₀ j
      else
        projTree t₁ j

/-- The sum of the depths of the projected trees `projTree t j` is at most `t.depth`. -/
theorem sum_depth_projTree_le [Fintype J] [DecidableEq J]
    (t : DecisionTree (J × ι) (J → β)) :
    ∑ j : J, (projTree t j).depth ≤ t.depth := by
  induction t with
  | leaf b =>
    simp [projTree, DecisionTree.depth_leaf]
  | node ip t₀ t₁ ih₀ ih₁ =>
    rcases ip with ⟨i, p⟩
    by_cases h : (projTree t₀ i).depth ≤ (projTree t₁ i).depth
    · have hsum : ∑ j : J, (projTree (.node (i, p) t₀ t₁) j).depth ≤
          ∑ j : J, ((projTree t₁ j).depth + if j = i then 1 else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · subst hij
          simp [projTree, h]
        · have hij' : j ≠ i := Ne.symm hij
          simp only [projTree, hij, ↓reduceIte, hij']
          split_ifs <;> omega
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
      simp only [Finset.mem_univ, ↓reduceIte] at hsum
      simp only [DecisionTree.depth_node]
      omega
    · have hsum : ∑ j : J, (projTree (.node (i, p) t₀ t₁) j).depth ≤
          ∑ j : J, ((projTree t₀ j).depth + if j = i then 1 else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · subst hij
          simp only [projTree, ↓reduceIte, DecisionTree.depth_node]
          omega
        · have hij' : j ≠ i := Ne.symm hij
          simp only [projTree, hij, ↓reduceIte, hij']
          split_ifs <;> omega
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
      simp only [Finset.mem_univ, ↓reduceIte] at hsum
      simp only [DecisionTree.depth_node]
      omega

/-- Simultaneous completion for parsimonious trees: for every block `j` and every input `xj` on
block `j`, there exists a full input `x` with `x j = xj` on which `projTree t j` agrees with the
`j`-th output of `t`. -/
theorem exists_eval_projTree_eq [DecidableEq J] [DecidableEq ι]
    (t : DecisionTree (J × ι) (J → β)) (ht : IsParsimonious t)
    (j : J) (xj : ι → Bool) :
    ∃ x : J → ι → Bool, x j = xj ∧ (projTree t j).eval xj = t.eval (Function.uncurry x) j := by
  induction t with
  | leaf b =>
    exact ⟨fun _ => xj, rfl, rfl⟩
  | node ip t₀ t₁ ih₀ ih₁ =>
    rcases ip with ⟨i, p⟩
    obtain ⟨h0, h1, ht0, ht1⟩ := ht
    by_cases hij : i = j
    · subst hij
      cases hxj : xj p
      · obtain ⟨x, hx, heval⟩ := ih₀ ht0
        refine ⟨x, hx, ?_⟩
        simp only [projTree, ↓reduceIte, DecisionTree.eval_node, Function.uncurry_apply_pair,
          hx, hxj, Bool.cond_false]
        exact heval
      · obtain ⟨x, hx, heval⟩ := ih₁ ht1
        refine ⟨x, hx, ?_⟩
        simp only [projTree, ↓reduceIte, DecisionTree.eval_node, Function.uncurry_apply_pair,
          hx, hxj, Bool.cond_true]
        exact heval
    · by_cases hd : (projTree t₀ j).depth ≤ (projTree t₁ j).depth
      · obtain ⟨x', hx', heval'⟩ := ih₀ ht0
        let x : J → ι → Bool := fun a b => if (a, b) = (i, p) then false else x' a b
        refine ⟨x, ?_, ?_⟩
        · funext b
          simp [x, Ne.symm hij, hx']
        · have hip : x i p = false := by simp [x]
          simp only [projTree, hij, ↓reduceIte, hd, DecisionTree.eval_node,
            Function.uncurry_apply_pair, hip, Bool.cond_false]
          rw [heval', eval_eq_of_not_mem_allQueries t₀ h0]
          intro ⟨a, b⟩ hab
          dsimp [Function.uncurry, x]
          rw [ite_eq_right hab]
      · obtain ⟨x', hx', heval'⟩ := ih₁ ht1
        let x : J → ι → Bool := fun a b => if (a, b) = (i, p) then true else x' a b
        refine ⟨x, ?_, ?_⟩
        · funext b
          simp [x, Ne.symm hij, hx']
        · have hip : x i p = true := by simp [x]
          simp only [projTree, hij, ↓reduceIte, hd, DecisionTree.eval_node,
            Function.uncurry_apply_pair, hip, Bool.cond_true]
          rw [heval', eval_eq_of_not_mem_allQueries t₁ h1]
          intro ⟨a, b⟩ hab
          dsimp [Function.uncurry, x]
          rw [ite_eq_right hab]

/-- Prune a multi-block decision tree to branches reachable by a Cartesian product of finite sets
`S : J → Finset (ι → Bool)`. -/
def pruneToProductDom [DecidableEq J] :
    DecisionTree (J × ι) (J → β) → (J → Finset (ι → Bool)) → DecisionTree (J × ι) (J → β)
  | .leaf b, _ => .leaf b
  | .node (j, p) t₀ t₁, S =>
      let S₀ : J → Finset (ι → Bool) :=
        fun i => if i = j then (S j).filter (fun x => x p = false) else S i
      let S₁ : J → Finset (ι → Bool) :=
        fun i => if i = j then (S j).filter (fun x => x p = true) else S i
      if (S₀ j).Nonempty ∧ (S₁ j).Nonempty then
        .node (j, p) (pruneToProductDom t₀ S₀) (pruneToProductDom t₁ S₁)
      else if (S₀ j).Nonempty then
        pruneToProductDom t₀ S₀
      else
        pruneToProductDom t₁ S₁

/-- Correctness and depth bound for `pruneToProductDom`. -/
theorem pruneToProductDom_spec [DecidableEq J]
    (t : DecisionTree (J × ι) (J → β))
    (S : J → Finset (ι → Bool)) (hS : ∀ i, (S i).Nonempty) :
    (pruneToProductDom t S).depth ≤ t.depth ∧
      ∀ x : J → ι → Bool, ∃ x' : J → ι → Bool,
        (∀ i, x' i ∈ S i) ∧ (∀ i, x i ∈ S i → x' i = x i) ∧
        (pruneToProductDom t S).eval (Function.uncurry x) = t.eval (Function.uncurry x') := by
  classical
  induction t generalizing S with
  | leaf b =>
    refine ⟨le_rfl, fun x => ?_⟩
    refine ⟨fun i => if x i ∈ S i then x i else (hS i).choose, ?_, ?_, rfl⟩
    · intro i
      dsimp only
      split_ifs with hi
      · exact hi
      · exact (hS i).choose_spec
    · intro i hi
      simp [hi]
  | node jp t₀ t₁ ih₀ ih₁ =>
    rcases jp with ⟨j, p⟩
    let S₀ : J → Finset (ι → Bool) :=
      fun i => if i = j then (S j).filter (fun x => x p = false) else S i
    let S₁ : J → Finset (ι → Bool) :=
      fun i => if i = j then (S j).filter (fun x => x p = true) else S i
    have hS₀_mem : ∀ {i y}, y ∈ S₀ i → y ∈ S i := by
      intro i y hy
      dsimp only [S₀] at hy
      split_ifs at hy with hij
      · rw [hij]
        exact (Finset.mem_filter.mp hy).1
      · exact hy
    have hS₁_mem : ∀ {i y}, y ∈ S₁ i → y ∈ S i := by
      intro i y hy
      dsimp only [S₁] at hy
      split_ifs at hy with hij
      · rw [hij]
        exact (Finset.mem_filter.mp hy).1
      · exact hy
    by_cases h0 : (S₀ j).Nonempty
    · have hS₀ : ∀ i, (S₀ i).Nonempty := fun i => by
        by_cases hij : i = j
        · rw [hij]; exact h0
        · simp only [S₀, ite_eq_right hij]; exact hS i
      by_cases h1 : (S₁ j).Nonempty
      · have hS₁ : ∀ i, (S₁ i).Nonempty := fun i => by
          by_cases hij : i = j
          · rw [hij]; exact h1
          · simp only [S₁, ite_eq_right hij]; exact hS i
        have hprune : pruneToProductDom (.node (j, p) t₀ t₁) S =
            .node (j, p) (pruneToProductDom t₀ S₀) (pruneToProductDom t₁ S₁) := by
          dsimp only [pruneToProductDom]
          exact ite_eq_left ⟨h0, h1⟩
        obtain ⟨hd₀, he₀⟩ := ih₀ S₀ hS₀
        obtain ⟨hd₁, he₁⟩ := ih₁ S₁ hS₁
        rw [hprune]
        refine ⟨?_, fun x => ?_⟩
        · simp only [DecisionTree.depth_node]
          omega
        · cases hxp : x j p
          · obtain ⟨x', hx'S, hx'eq, heval⟩ := he₀ x
            have hx'jp : x' j p = false := by
              have hmem := hx'S j
              simp only [S₀, ↓reduceIte, Finset.mem_filter] at hmem
              exact hmem.2
            refine ⟨x', fun i => hS₀_mem (hx'S i), fun i hi => ?_, ?_⟩
            · apply hx'eq
              dsimp only [S₀]
              split_ifs with hij
              · rw [hij] at hi ⊢
                exact Finset.mem_filter.mpr ⟨hi, hxp⟩
              · exact hi
            · simp only [DecisionTree.eval_node, Function.uncurry_apply_pair, hxp, hx'jp,
                Bool.cond_false]
              exact heval
          · obtain ⟨x', hx'S, hx'eq, heval⟩ := he₁ x
            have hx'jp : x' j p = true := by
              have hmem := hx'S j
              simp only [S₁, ↓reduceIte, Finset.mem_filter] at hmem
              exact hmem.2
            refine ⟨x', fun i => hS₁_mem (hx'S i), fun i hi => ?_, ?_⟩
            · apply hx'eq
              dsimp only [S₁]
              split_ifs with hij
              · rw [hij] at hi ⊢
                exact Finset.mem_filter.mpr ⟨hi, hxp⟩
              · exact hi
            · simp only [DecisionTree.eval_node, Function.uncurry_apply_pair, hxp, hx'jp,
                Bool.cond_true]
              exact heval
      · have hprune : pruneToProductDom (.node (j, p) t₀ t₁) S = pruneToProductDom t₀ S₀ := by
          dsimp only [pruneToProductDom]
          rw [ite_eq_right (fun h => h1 h.2), ite_eq_left h0]
        obtain ⟨hd₀, he₀⟩ := ih₀ S₀ hS₀
        rw [hprune]
        refine ⟨?_, fun x => ?_⟩
        · simp only [DecisionTree.depth_node]
          omega
        · obtain ⟨x', hx'S, hx'eq, heval⟩ := he₀ x
          have hx'jp : x' j p = false := by
            have hmem := hx'S j
            simp only [S₀, ↓reduceIte, Finset.mem_filter] at hmem
            exact hmem.2
          refine ⟨x', fun i => hS₀_mem (hx'S i), fun i hi => ?_, ?_⟩
          · apply hx'eq
            dsimp only [S₀]
            split_ifs with hij
            · rw [hij] at hi ⊢
              refine Finset.mem_filter.mpr ⟨hi, ?_⟩
              cases hxp : x j p
              · rfl
              · exact absurd
                  ⟨x j, by simp only [S₁, ↓reduceIte, Finset.mem_filter]; exact ⟨hi, hxp⟩⟩ h1
            · exact hi
          · simp only [DecisionTree.eval_node, Function.uncurry_apply_pair, hx'jp, Bool.cond_false]
            exact heval
    · have h1 : (S₁ j).Nonempty := by
        obtain ⟨y, hy⟩ := hS j
        refine ⟨y, ?_⟩
        simp only [S₁, ↓reduceIte, Finset.mem_filter]
        refine ⟨hy, ?_⟩
        cases hyp : y p
        · exact absurd
            ⟨y, by simp only [S₀, ↓reduceIte, Finset.mem_filter]; exact ⟨hy, hyp⟩⟩ h0
        · rfl
      have hS₁ : ∀ i, (S₁ i).Nonempty := fun i => by
        by_cases hij : i = j
        · rw [hij]; exact h1
        · simp only [S₁, ite_eq_right hij]; exact hS i
      have hprune : pruneToProductDom (.node (j, p) t₀ t₁) S = pruneToProductDom t₁ S₁ := by
        dsimp only [pruneToProductDom]
        rw [ite_eq_right (fun h => h0 h.1), ite_eq_right h0]
      obtain ⟨hd₁, he₁⟩ := ih₁ S₁ hS₁
      rw [hprune]
      refine ⟨?_, fun x => ?_⟩
      · simp only [DecisionTree.depth_node]
        omega
      · obtain ⟨x', hx'S, hx'eq, heval⟩ := he₁ x
        have hx'jp : x' j p = true := by
          have hmem := hx'S j
          simp only [S₁, ↓reduceIte, Finset.mem_filter] at hmem
          exact hmem.2
        refine ⟨x', fun i => hS₁_mem (hx'S i), fun i hi => ?_, ?_⟩
        · apply hx'eq
          dsimp only [S₁]
          split_ifs with hij
          · rw [hij] at hi ⊢
            refine Finset.mem_filter.mpr ⟨hi, ?_⟩
            cases hxp : x j p
            · exact absurd
                ⟨x j, by simp only [S₀, ↓reduceIte, Finset.mem_filter]; exact ⟨hi, hxp⟩⟩ h0
            · rfl
          · exact hi
        · simp only [DecisionTree.eval_node, Function.uncurry_apply_pair, hx'jp, Bool.cond_true]
          exact heval

/-- Restrict a multi-block tree `t` to block `j` by fixing all other blocks `i ≠ j` to `xrest`
and projecting the output to coordinate `j`. -/
def restrictBlock [DecidableEq J] (t : DecisionTree (J × ι) (J → β)) (j : J)
    (xrest : {i : J // i ≠ j} → ι → Bool) : DecisionTree ι β :=
  match t with
  | .leaf b => .leaf (b j)
  | .node (i, p) tL tR =>
      if h : i = j then
        .node p (restrictBlock tL j xrest) (restrictBlock tR j xrest)
      else
        if xrest ⟨i, h⟩ p then restrictBlock tR j xrest else restrictBlock tL j xrest

/-- The query cost of `restrictBlock t j xrest` on `xj` equals the block-`j` weighted cost of `t`
on the combined input. -/
theorem cost_restrictBlock [DecidableEq J] (t : DecisionTree (J × ι) (J → β)) (j : J)
    (xrest : {i : J // i ≠ j} → ι → Bool) (xj : ι → Bool) :
    (restrictBlock t j xrest).cost xj =
      t.weightedCost (fun p => if p.1 = j then 1 else 0)
        (Function.uncurry fun i => if h : i = j then xj else xrest ⟨i, h⟩) := by
  induction t with
  | leaf b =>
    simp [restrictBlock]
  | node ip tL tR ihL ihR =>
    rcases ip with ⟨i, p⟩
    by_cases hij : i = j
    · subst hij
      simp only [restrictBlock, ↓reduceDIte, DecisionTree.cost_node,
        DecisionTree.weightedCost_node, ↓reduceIte, Function.uncurry_apply_pair, ihL, ihR]
    · simp only [restrictBlock, hij, ↓reduceDIte, DecisionTree.weightedCost_node, ↓reduceIte,
        Function.uncurry_apply_pair, Nat.add_zero]
      cases xrest ⟨i, hij⟩ p <;> simp [ihL, ihR]

/-- The output of `restrictBlock t j xrest` on `xj` equals the `j`-th output of `t` on the
combined input. -/
theorem eval_restrictBlock [DecidableEq J] (t : DecisionTree (J × ι) (J → β)) (j : J)
    (xrest : {i : J // i ≠ j} → ι → Bool) (xj : ι → Bool) :
    (restrictBlock t j xrest).eval xj =
      t.eval (Function.uncurry fun i => if h : i = j then xj else xrest ⟨i, h⟩) j := by
  induction t with
  | leaf b =>
    simp [restrictBlock]
  | node ip tL tR ihL ihR =>
    rcases ip with ⟨i, p⟩
    by_cases hij : i = j
    · subst hij
      simp only [restrictBlock, ↓reduceDIte, DecisionTree.eval_node, Function.uncurry_apply_pair]
      cases xj p <;> simp [ihL, ihR]
    · simp only [restrictBlock, hij, ↓reduceDIte, DecisionTree.eval_node,
        Function.uncurry_apply_pair]
      cases xrest ⟨i, hij⟩ p <;> simp [ihL, ihR]

/-- Truncate a decision tree `t` at depth `bound`, replacing subtrees beyond depth `bound` by a
default leaf `dflt`. -/
def truncate (dflt : β) : DecisionTree ι β → ℕ → DecisionTree ι β
  | .leaf b, _ => .leaf b
  | .node _ _ _, 0 => .leaf dflt
  | .node i t₀ t₁, bound + 1 => .node i (truncate dflt t₀ bound) (truncate dflt t₁ bound)

/-- The depth of `truncate dflt t bound` is at most `bound`. -/
theorem depth_truncate_le (dflt : β) (t : DecisionTree ι β) (bound : ℕ) :
    (truncate dflt t bound).depth ≤ bound := by
  induction t generalizing bound with
  | leaf b =>
    simp [truncate]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases bound with
    | zero =>
      simp [truncate]
    | succ bound =>
      simp only [truncate, DecisionTree.depth_node]
      have h₀ := ih₀ bound
      have h₁ := ih₁ bound
      omega

/-- On every input `x` with `t.cost x ≤ bound`, `truncate dflt t bound` outputs the same value as
`t`. -/
theorem eval_truncate_of_cost_le (dflt : β) (t : DecisionTree ι β) (bound : ℕ)
    (x : ι → Bool) (hx : t.cost x ≤ bound) :
    (truncate dflt t bound).eval x = t.eval x := by
  induction t generalizing bound with
  | leaf b => simp [truncate]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases bound with
    | zero =>
      rw [DecisionTree.cost_node] at hx
      omega
    | succ bound' =>
      rw [DecisionTree.cost_node] at hx
      simp only [truncate, DecisionTree.eval_node]
      cases hxi : x i <;> simp only [hxi, Bool.cond_false, Bool.cond_true] at hx ⊢
      · exact ih₀ bound' (by omega)
      · exact ih₁ bound' (by omega)

/-- Truncating `t` at depth `bound` increases its distributional error under `ν` by at most
`t.distributionalCost ν / (bound + 1)`. -/
theorem distError_truncate_le (dflt : β) (t : DecisionTree ι β)
    (ν : StdSimplex ℝ (ι → Bool)) (R : (ι → Bool) → β → Prop) (bound : ℕ) :
    ν.errorProb (fun x => totalizeRel R x ((truncate dflt t bound).eval x)) ≤
      ν.errorProb (fun x => totalizeRel R x (t.eval x)) +
        t.distributionalCost ν / ((bound : ℝ) + 1) := by
  classical
  rw [StdSimplex.errorProb_eq_sum, StdSimplex.errorProb_eq_sum,
    DecisionTree.distributionalCost_eq_sum]
  simp only [Finsupp.sum]
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hp : 0 ≤ ν.weights x := ν.weights_nonneg x
  by_cases hx : t.cost x ≤ bound
  · rw [eval_truncate_of_cost_le dflt t bound x hx]
    have hnonneg : 0 ≤ ν.weights x * (t.cost x : ℝ) / ((bound : ℝ) + 1) := by positivity
    linarith
  · have hx_lt : bound + 1 ≤ t.cost x := Nat.lt_of_not_le hx
    have hx_real : (bound : ℝ) + 1 ≤ (t.cost x : ℝ) := by exact_mod_cast hx_lt
    have hpos : (0 : ℝ) < (bound : ℝ) + 1 := by positivity
    have hdiv : ν.weights x ≤ ν.weights x * (t.cost x : ℝ) / ((bound : ℝ) + 1) := by
      rw [le_div_iff₀ hpos]
      exact mul_le_mul_of_nonneg_left hx_real hp
    split_ifs <;> linarith

end TreeOperations

/-! ## Deterministic Direct Sum Theorems -/

section DeterministicDirectSum

variable {J ι β : Type*}

/-- If `R` is coordinate-independent and `t` is parsimonious and computes `uncurryRel R`, then
`projTree t j` computes `blockProj R j`. -/
theorem computesRel_projTree_of_isCoordIndependent [DecidableEq J] [DecidableEq ι]
    {R : (J → ι → Bool) → (J → β) → Prop} (hR : IsCoordIndependent R)
    {t : DecisionTree (J × ι) (J → β)} (ht_pars : IsParsimonious t)
    (ht_comp : ComputesRel t (uncurryRel R)) (j : J) :
    ComputesRel (projTree t j) (blockProj R j) := by
  intro xj ⟨y, hy⟩
  obtain ⟨x, hxj, heval⟩ := exists_eval_projTree_eq t ht_pars j xj
  have hx_eq : (fun i => if i = j then xj else fun _ => false) j = x j := by simp [hxj]
  have hrel_x : relProj R j x y := (hR j _ x hx_eq y).mp hy
  obtain ⟨ys, -, hys⟩ := hrel_x
  have huncurry : ∃ ys', uncurryRel R (Function.uncurry x) ys' :=
    ⟨ys, by simpa [uncurryRel] using hys⟩
  have ht_eval : R x (t.eval (Function.uncurry x)) := by
    simpa [uncurryRel] using ht_comp (Function.uncurry x) huncurry
  have hrel_eval : relProj R j x ((projTree t j).eval xj) :=
    ⟨t.eval (Function.uncurry x), heval.symm, ht_eval⟩
  exact (hR j x _ hx_eq.symm ((projTree t j).eval xj)).mp hrel_eval

/-- For a coordinate-independent relation `R`, the deterministic complexity of `uncurryRel (relProj
R j)` equals the deterministic complexity of `blockProj R j`. -/
theorem detRelComplexity_relProj_eq_blockProj [DecidableEq J]
    {R : (J → ι → Bool) → (J → β) → Prop} (hR : IsCoordIndependent R) (j : J) :
    detRelComplexity (uncurryRel (relProj R j)) = detRelComplexity (blockProj R j) := by
  have h_restrict : ∀ t : DecisionTree (J × ι) β,
      ∃ t' : DecisionTree ι β,
        t'.depth ≤ t.depth ∧
        ∀ xj, t'.eval xj =
          t.eval (Function.uncurry fun i => if i = j then xj else fun _ => false) := by
    intro t
    induction t with
    | leaf y => exact ⟨.leaf y, le_rfl, fun _ => rfl⟩
    | node ip t₀ t₁ ih₀ ih₁ =>
      rcases ip with ⟨i, p⟩
      rcases ih₀ with ⟨t₀', hd₀, he₀⟩
      rcases ih₁ with ⟨t₁', hd₁, he₁⟩
      by_cases hi : i = j
      · subst hi
        refine ⟨.node p t₀' t₁', ?_, ?_⟩
        · simp only [DecisionTree.depth_node]; omega
        · intro xj
          cases hxj : xj p <;>
            simp [DecisionTree.eval_node, Function.uncurry_apply_pair, hxj, he₀, he₁]
      · refine ⟨t₀', ?_, ?_⟩
        · simp only [DecisionTree.depth_node]; omega
        · intro xj
          simp [DecisionTree.eval_node, Function.uncurry_apply_pair, hi, he₀]
  refine congrArg sInf (Set.ext fun d => ⟨?_, ?_⟩)
  · rintro ⟨t, ht, htd⟩
    obtain ⟨t', htd', hte⟩ := h_restrict t
    refine ⟨t', fun xj ⟨y, hy⟩ => ?_, htd'.trans htd⟩
    rw [hte]
    exact ht (Function.uncurry fun i => if i = j then xj else fun _ => false) ⟨y, hy⟩
  · rintro ⟨t, ht, htd⟩
    refine ⟨t.mapQueries (fun p => (j, p)), fun x ⟨y, hy⟩ => ?_,
      (t.depth_mapQueries _).le.trans htd⟩
    rw [DecisionTree.eval_mapQueries]
    have h_ind := hR j (Function.curry x)
      (fun i => if i = j then Function.curry x j else fun _ => false) (by simp)
    rw [uncurryRel, h_ind]
    exact ht (Function.curry x j) ⟨y, (h_ind y).mp hy⟩

/-- **Deterministic Direct Sum for Coordinate-Independent Relations**: for every
coordinate-independent multi-block relation `R`,
`∑ j : J, D(R^(j)) ≤ D(R)`. -/
theorem deterministic_direct_sum [Fintype J] [Finite ι] [Nonempty β]
    (R : (J → ι → Bool) → (J → β) → Prop) (hR : IsCoordIndependent R) :
    ∑ j : J, detRelComplexity (uncurryRel (relProj R j)) ≤
      detRelComplexity (uncurryRel R) := by
  classical
  obtain ⟨t, ht_comp, ht_depth⟩ := exists_computesRel_depth_eq (uncurryRel R)
  let t' := t.prune PartialAssignment.empty
  have ht'_pars : IsParsimonious t' := isParsimonious_prune t PartialAssignment.empty
  have ht'_comp : ComputesRel t' (uncurryRel R) := by
    intro x hx
    simpa [t'] using ht_comp x hx
  have h_le : ∀ j : J, detRelComplexity (uncurryRel (relProj R j)) ≤ (projTree t' j).depth := by
    intro j
    rw [detRelComplexity_relProj_eq_blockProj hR j]
    exact detRelComplexity_le_depth
      (computesRel_projTree_of_isCoordIndependent hR ht'_pars ht'_comp j)
  calc
    ∑ j : J, detRelComplexity (uncurryRel (relProj R j))
      ≤ ∑ j : J, (projTree t' j).depth := Finset.sum_le_sum fun j _ => h_le j
    _ ≤ t'.depth := sum_depth_projTree_le t'
    _ ≤ t.depth := depth_prune_le t PartialAssignment.empty
    _ = detRelComplexity (uncurryRel R) := ht_depth

/-- Sequential composition upper bound for tensor powers: `D(R^{⊗ J}) ≤ |J| · D(R)`. -/
theorem detRelComplexity_tensorPower_le [Fintype J] [Finite ι] [Nonempty β]
    (R : (ι → Bool) → β → Prop) :
    detRelComplexity (uncurryRel (tensorPower R J)) ≤ Fintype.card J * detRelComplexity R := by
  obtain ⟨t, ht_comp, ht_depth⟩ := exists_computesRel_depth_eq R
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let T : DecisionTree (J × ι) (J → β) :=
    (DecisionTree.seqFin fun k : Fin (Fintype.card J) =>
      t.mapQueries fun p => (e.symm k, p)).map fun ys j => ys (e j)
  have hT_comp : ComputesRel T (uncurryRel (tensorPower R J)) := by
    intro x ⟨ys, hys⟩ j
    have heval : T.eval x j = t.eval (Function.curry x j) := by
      simp only [T, DecisionTree.eval_map, DecisionTree.eval_seqFin, DecisionTree.eval_mapQueries,
        e.symm_apply_apply]
      rfl
    rw [heval]
    exact ht_comp (Function.curry x j) ⟨ys j, hys j⟩
  have hT_depth : T.depth ≤ Fintype.card J * t.depth := by
    rw [show T.depth = (DecisionTree.seqFin fun k : Fin (Fintype.card J) =>
        t.mapQueries fun p => (e.symm k, p)).depth from DecisionTree.depth_map _ _]
    exact DecisionTree.depth_seqFin_le _ fun _ => (DecisionTree.depth_mapQueries _ _).le
  exact (detRelComplexity_le_depth hT_comp).trans (ht_depth ▸ hT_depth)

/-- If `R` has nonempty domain, totalizing `R` before taking its `J`-fold tensor power cannot
increase deterministic complexity. -/
theorem detRelComplexity_tensorPower_totalize_le [Finite J] [Finite ι] [Nonempty β]
    (R : (ι → Bool) → β → Prop) (hdom : ∃ x y, R x y) :
    detRelComplexity (uncurryRel (tensorPower (totalizeRel R) J)) ≤
      detRelComplexity (uncurryRel (tensorPower R J)) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨t, ht_comp, ht_depth⟩ := exists_computesRel_depth_eq (uncurryRel (tensorPower R J))
  let S : J → Finset (ι → Bool) :=
    fun _ => (Finset.univ : Finset (ι → Bool)).filter fun x => ∃ y, R x y
  have hS : ∀ j, (S j).Nonempty := by
    intro j
    obtain ⟨x₀, y₀, hx₀⟩ := hdom
    exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y₀, hx₀⟩⟩
  obtain ⟨hdepth, hspec⟩ := pruneToProductDom_spec t S hS
  have ht'_comp :
      ComputesRel (pruneToProductDom t S) (uncurryRel (tensorPower (totalizeRel R) J)) := by
    intro z _ j
    obtain ⟨x', hx'S, hx'eq, heval⟩ := hspec (Function.curry z)
    have heval' : (pruneToProductDom t S).eval z = t.eval (Function.uncurry x') := by
      simpa using heval
    rw [heval']
    by_cases hzj : ∃ y', R (Function.curry z j) y'
    · left
      have hmem : Function.curry z j ∈ S j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzj⟩
      rw [← hx'eq j hmem]
      have hdom' : ∃ ys, uncurryRel (tensorPower R J) (Function.uncurry x') ys := by
        refine ⟨fun i => Classical.choose (Finset.mem_filter.mp (hx'S i)).2, fun i => ?_⟩
        exact Classical.choose_spec (Finset.mem_filter.mp (hx'S i)).2
      exact ht_comp (Function.uncurry x') hdom' j
    · exact Or.inr hzj
  exact (detRelComplexity_le_depth ht'_comp).trans (hdepth.trans ht_depth.le)

/-- **Deterministic Direct Sum for Tensor Powers of Relations**: for every relation `R` on
`(ι → Bool) × β` and finite block index type `J`, `D(R^{⊗ J}) = |J| · D(R)`. -/
theorem deterministic_direct_sum_tensor [Fintype J] [Finite ι] [Nonempty β]
    (R : (ι → Bool) → β → Prop) :
    detRelComplexity (uncurryRel (tensorPower R J)) = Fintype.card J * detRelComplexity R := by
  classical
  apply le_antisymm (detRelComplexity_tensorPower_le R)
  by_cases hdom : ∃ x y, R x y
  · have h1 := detRelComplexity_tensorPower_totalize_le (J := J) R hdom
    have h2 := deterministic_direct_sum (tensorPower (totalizeRel R) J)
      (isCoordIndependent_tensorPower_totalizeRel R J)
    have h3 : ∀ j : J,
        detRelComplexity (uncurryRel (relProj (tensorPower (totalizeRel R) J) j)) =
          detRelComplexity R := by
      intro j
      rw [detRelComplexity_relProj_eq_blockProj (isCoordIndependent_tensorPower_totalizeRel R J) j,
        ← detRelComplexity_totalizeRel R]
      congr 1
      funext xj y
      refine propext ⟨?_, ?_⟩
      · rintro ⟨ys, rfl, hys⟩
        simpa [blockProj, relProj, tensorPower] using hys j
      · intro hxj
        have hne : ∀ i : J, ∃ y', totalizeRel R (if i = j then xj else fun _ => false) y' := by
          intro i
          by_cases h : ∃ y', R (if i = j then xj else fun _ => false) y'
          · obtain ⟨y', hy'⟩ := h
            exact ⟨y', Or.inl hy'⟩
          · exact ⟨Classical.arbitrary β, Or.inr h⟩
        choose ys hys using hne
        refine ⟨Function.update ys j y, Function.update_self j y ys, fun i => ?_⟩
        by_cases hi : i = j
        · subst hi; simpa using hxj
        · simpa [hi] using hys i
    simp_rw [h3, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
    omega
  · have h0 : detRelComplexity R = 0 := by
      apply Nat.le_zero.mp
      apply detRelComplexity_le_depth (t := .leaf (Classical.arbitrary β))
      intro x ⟨y, hy⟩
      exact absurd ⟨x, y, hy⟩ hdom
    rw [h0, mul_zero]
    exact Nat.zero_le _

/-- **Deterministic Direct Sum for Total Functions**: computing `|J|` independent copies of a
function `f` requires exactly `|J| · D(f)` queries. -/
theorem deterministic_direct_sum_fun [Fintype J] [Finite ι] [Nonempty β]
    (f : (ι → Bool) → β) :
    DecisionTree.complexity (fun x : J × ι → Bool => fun j => f (fun p => x (j, p))) =
      Fintype.card J * DecisionTree.complexity f := by
  have hrel : uncurryRel (tensorPower (fun x y => y = f x) J) =
      fun x ys => ys = fun j => f (fun p => x (j, p)) := by
    funext x ys
    exact propext ⟨fun h => funext fun j => h j, fun h j => congrFun h j⟩
  rw [← detRelComplexity_eq_complexity, ← detRelComplexity_eq_complexity, ← hrel]
  exact deterministic_direct_sum_tensor (J := J) (fun x y => y = f x)

end DeterministicDirectSum

/-! ## Simultaneous Markov Inequality and Randomized Direct Sum -/

section RandomizedDirectSum

variable {Ω J ι β : Type*}

/-- **Simultaneous Markov's inequality** for two nonnegative functions `A, B` under any finitely
supported probability distribution `P : StdSimplex ℝ Ω`. -/
theorem simultaneous_markov (P : StdSimplex ℝ Ω)
    {A B : Ω → ℝ} (hA : ∀ ω, 0 ≤ A ω) (hB : ∀ ω, 0 ≤ B ω)
    {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hEA : (P.weights.sum fun ω w => w * A ω) ≤ a)
    (hEB : (P.weights.sum fun ω w => w * B ω) ≤ b) :
    ∃ ω ∈ P.weights.support, A ω ≤ a / δ ∧ B ω ≤ b / (1 - δ) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hzero_of_sum_le : ∀ {F : Ω → ℝ}, (∀ ω, 0 ≤ F ω) →
      (P.weights.sum fun ω w => w * F ω) ≤ 0 → ∀ ω ∈ P.weights.support, F ω = 0 := by
    intro F hF hsum ω hω
    have hnonneg : ∀ ω' ∈ P.weights.support, 0 ≤ P.weights ω' * F ω' :=
      fun ω' _ => mul_nonneg (P.weights_nonneg ω') (hF ω')
    have hsum0 : (∑ ω' ∈ P.weights.support, P.weights ω' * F ω') = 0 :=
      le_antisymm hsum (Finset.sum_nonneg hnonneg)
    have hterm : P.weights ω * F ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 ω hω
    exact (mul_eq_zero.mp hterm).resolve_left (Finsupp.mem_support_iff.mp hω)
  by_cases ha0 : a = 0
  · subst ha0
    obtain ⟨ω, hω, hBω⟩ := StdSimplex.exists_mem_support_le_sum_mul P B
    refine ⟨ω, hω, by simp [hzero_of_sum_le hA hEA ω hω], ?_⟩
    have hb_div : b ≤ b / (1 - δ) := by
      rw [le_div_iff₀ h1δ]
      nlinarith
    exact hBω.trans (hEB.trans hb_div)
  · by_cases hb0 : b = 0
    · subst hb0
      obtain ⟨ω, hω, hAω⟩ := StdSimplex.exists_mem_support_le_sum_mul P A
      refine ⟨ω, hω, ?_, by simp [hzero_of_sum_le hB hEB ω hω]⟩
      have ha_div : a ≤ a / δ := by
        rw [le_div_iff₀ hδ0]
        nlinarith
      exact hAω.trans (hEA.trans ha_div)
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      let g : Ω → ℝ := fun ω => (δ / a) * A ω + ((1 - δ) / b) * B ω
      obtain ⟨ω, hω, hgω⟩ := StdSimplex.exists_mem_support_le_sum_mul P g
      have hEg_le : (P.weights.sum fun ω' w => w * g ω') ≤ 1 := by
        have heq : (P.weights.sum fun ω' w => w * g ω') =
            (δ / a) * (P.weights.sum fun ω' w => w * A ω') +
              ((1 - δ) / b) * (P.weights.sum fun ω' w => w * B ω') := by
          simp only [Finsupp.sum, g]
          calc ∑ ω' ∈ P.weights.support, P.weights ω' * ((δ / a) * A ω' + ((1 - δ) / b) * B ω')
            _ = ∑ ω' ∈ P.weights.support,
                  ((δ / a) * (P.weights ω' * A ω') + ((1 - δ) / b) * (P.weights ω' * B ω')) := by
                refine Finset.sum_congr rfl fun ω' _ => ?_
                ring
            _ = (∑ ω' ∈ P.weights.support, (δ / a) * (P.weights ω' * A ω')) +
                  (∑ ω' ∈ P.weights.support, ((1 - δ) / b) * (P.weights ω' * B ω')) :=
                Finset.sum_add_distrib
            _ = (δ / a) * (∑ ω' ∈ P.weights.support, P.weights ω' * A ω') +
                  ((1 - δ) / b) * (∑ ω' ∈ P.weights.support, P.weights ω' * B ω') := by
                rw [← Finset.mul_sum, ← Finset.mul_sum]
        rw [heq]
        have h1 : (δ / a) * (P.weights.sum fun ω' w => w * A ω') ≤ (δ / a) * a :=
          mul_le_mul_of_nonneg_left hEA (by positivity)
        have h2 : ((1 - δ) / b) * (P.weights.sum fun ω' w => w * B ω') ≤ ((1 - δ) / b) * b :=
          mul_le_mul_of_nonneg_left hEB (by positivity)
        rw [div_mul_cancel₀ δ ha0] at h1
        rw [div_mul_cancel₀ (1 - δ) hb0] at h2
        linarith
      have hle1 : (δ / a) * A ω + ((1 - δ) / b) * B ω ≤ 1 := hgω.trans hEg_le
      have hterm1_nonneg : 0 ≤ (δ / a) * A ω := mul_nonneg (by positivity) (hA ω)
      have hterm2_nonneg : 0 ≤ ((1 - δ) / b) * B ω := mul_nonneg (by positivity) (hB ω)
      refine ⟨ω, hω, ?_, ?_⟩
      · have h1 : (δ / a) * A ω ≤ 1 := by linarith
        rw [le_div_iff₀' hδ0]
        have := (mul_le_mul_iff_right₀ ha_pos).mpr h1
        have hcancel : a * ((δ / a) * A ω) = δ * A ω := by field_simp
        linarith
      · have h2 : ((1 - δ) / b) * B ω ≤ 1 := by linarith
        rw [le_div_iff₀' h1δ]
        have := (mul_le_mul_iff_right₀ hb_pos).mpr h2
        have hcancel : b * (((1 - δ) / b) * B ω) = (1 - δ) * B ω := by field_simp
        linarith

/-- The sum of per-block query counts over all blocks `j : J` equals the total query count
`t.cost x`. -/
theorem sum_blockCost_eq_cost [Fintype J] [DecidableEq J]
    (t : DecisionTree (J × ι) β) (x : J × ι → Bool) :
    ∑ j : J, t.weightedCost (fun p => if p.1 = j then 1 else 0) x = t.cost x := by
  induction t with
  | leaf b =>
    simp
  | node ip t₀ t₁ ih₀ ih₁ =>
    rcases ip with ⟨i, p⟩
    simp only [DecisionTree.weightedCost_node, DecisionTree.cost_node, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    cases x (i, p) <;> simp [ih₀, ih₁]

/-- Pigeonhole over blocks `J`: some block `j : J` has expected query count under `νk` at most
`t.depth / |J|`. -/
theorem exists_coord_expected_cost_le [Fintype J] [DecidableEq J] [Nonempty J]
    (t : DecisionTree (J × ι) β) (νk : StdSimplex ℝ (J × ι → Bool)) :
    ∃ j : J,
      (νk.weights.sum fun x w =>
        w * (t.weightedCost (fun p => if p.1 = j then 1 else 0) x : ℝ)) ≤
      (t.depth : ℝ) / (Fintype.card J : ℝ) := by
  have hJ_pos : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ j : J, (νk.weights.sum fun x w =>
        w * (t.weightedCost (fun p => if p.1 = j then 1 else 0) x : ℝ)) ≤ (t.depth : ℝ) := by
    simp only [Finsupp.sum]
    rw [Finset.sum_comm]
    calc ∑ x ∈ νk.weights.support, ∑ j : J,
            νk.weights x * (t.weightedCost (fun p => if p.1 = j then 1 else 0) x : ℝ)
      _ = ∑ x ∈ νk.weights.support, νk.weights x *
            ∑ j : J, (t.weightedCost (fun p => if p.1 = j then 1 else 0) x : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum]
      _ = ∑ x ∈ νk.weights.support, νk.weights x * (t.cost x : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Nat.cast_sum, sum_blockCost_eq_cost]
      _ ≤ ∑ x ∈ νk.weights.support, νk.weights x * (t.depth : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (t.cost_le_depth x))
            (νk.weights_nonneg x)
      _ = (∑ x ∈ νk.weights.support, νk.weights x) * (t.depth : ℝ) := by rw [Finset.sum_mul]
      _ = (t.depth : ℝ) := by
          have htot : (∑ x ∈ νk.weights.support, νk.weights x) = 1 := by
            simpa [Finsupp.sum] using νk.total
          rw [htot, one_mul]
  by_contra h
  push Not at h
  have hlt : ∑ _j : J, (t.depth : ℝ) / (Fintype.card J : ℝ) <
      ∑ j : J, (νk.weights.sum fun x w =>
        w * (t.weightedCost (fun p => if p.1 = j then 1 else 0) x : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hJ_pos.ne'] at hlt
  linarith

/-- The `J`-fold product distribution `ν^{⊗ J}` on `J × ι → Bool` as a `StdSimplex`. -/
noncomputable def prodInputSimplex [Fintype J] [Fintype ι]
    (ν : StdSimplex ℝ (ι → Bool)) : StdSimplex ℝ (J × ι → Bool) :=
  letI := Classical.decEq J
  letI := Classical.decEq ι
  { weights := Finsupp.equivFunOnFinite.symm fun x => ∏ j : J, ν.weights (Function.curry x j)
    nonneg := fun x => by
      change 0 ≤ ∏ j : J, ν.weights (Function.curry x j)
      exact Finset.prod_nonneg fun j _ => ν.weights_nonneg _
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      let e : (J × ι → Bool) ≃ (J → ι → Bool) := Equiv.curry J ι Bool
      have hfun : (fun x : J × ι → Bool =>
            (Finsupp.equivFunOnFinite.symm
              (fun x => ∏ j : J, ν.weights (Function.curry x j))) x) =
          (fun x : J × ι → Bool => ∏ j : J, ν.weights (Function.curry x j)) := rfl
      rw [hfun, Fintype.sum_equiv e
        (fun x => ∏ j : J, ν.weights (Function.curry x j))
        (fun y => ∏ j : J, ν.weights (y j)) (fun _ => rfl)]
      rw [← Fintype.prod_sum (fun (_ : J) (yj : ι → Bool) => ν.weights yj)]
      have hsum : ∑ yj : ι → Bool, ν.weights yj = 1 := by simp
      simp [hsum] }

/-- **Randomized Direct Sum Theorem for Relations**: for every relation `R : (ι → Bool) → β → Prop`,
nonempty finite block index type `J`, `ε : ℝ≥0`, and `0 < δ < 1`,
`δ^2 · |J| · R_{ε / (1 - δ) + δ}(R) ≤ R_ε(R^{⊗ J})`. -/
theorem randomized_direct_sum [Fintype J] [Nonempty J]
    [Finite ι] [Nonempty β]
    (R : (ι → Bool) → β → Prop)
    {ε : ℝ≥0} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ^ 2 * (Fintype.card J : ℝ) *
      (randRelComplexity
        ⟨(ε : ℝ) / (1 - δ) + δ, by
          have := sub_pos.mpr hδ1
          positivity⟩ R : ℝ) ≤
      (randRelComplexity ε (uncurryRel (tensorPower R J)) : ℝ) := by
  classical
  have := Fintype.ofFinite ι
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  let ε' : ℝ≥0 := ⟨(ε : ℝ) / (1 - δ) + δ, by positivity⟩
  by_cases hdom : ∃ x y, R x y
  · have hJ_pos : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hdJ_pos : 0 < δ ^ 2 * (Fintype.card J : ℝ) := by positivity
    set c : ℕ := randRelComplexity ε (uncurryRel (tensorPower R J))
    set bound : ℕ := Nat.floor ((c : ℝ) / (δ ^ 2 * (Fintype.card J : ℝ)))
    obtain ⟨μ, hμ_comp, hμ_depth⟩ :=
      exists_computesRandRel_depth_eq ε (uncurryRel (tensorPower R J))
    have hμ_le_c : μ.depth ≤ c := le_of_eq hμ_depth
    suffices h_bound : randRelComplexity ε' R ≤ bound by
      have h1 : (randRelComplexity ε' R : ℝ) ≤ (bound : ℝ) := Nat.cast_le.mpr h_bound
      have h2 : (bound : ℝ) ≤ (c : ℝ) / (δ ^ 2 * (Fintype.card J : ℝ)) :=
        Nat.floor_le (div_nonneg (Nat.cast_nonneg c) hdJ_pos.le)
      exact (le_div_iff₀' hdJ_pos).mp (h1.trans h2)
    rw [randRelComplexity_le_iff_forall_distRelComplexity_le]
    intro ν₀
    obtain ⟨ν, hν_supp, hν_le⟩ := exists_dom_support_distRelComplexity_ge ε' R hdom ν₀
    refine hν_le.trans ?_
    let νk : StdSimplex ℝ (J × ι → Bool) := prodInputSimplex ν
    obtain ⟨t₀, ht₀_supp, ht₀_err⟩ :=
      StdSimplex.exists_errorProb_le
        (fun (t : DecisionTree (J × ι) (J → β)) x =>
          totalizeRel (uncurryRel (tensorPower R J)) x (t.eval x))
        μ νk hμ_comp
    have ht₀_depth : t₀.depth ≤ c := (RandomizedDecisionTree.depth_le_depth ht₀_supp).trans hμ_le_c
    obtain ⟨j, hj_cost⟩ := exists_coord_expected_cost_le t₀ νk
    have hj_cost' :
        (νk.weights.sum fun x w =>
          w * (t₀.weightedCost (fun p => if p.1 = j then 1 else 0) x : ℝ)) ≤
        (c : ℝ) / (Fintype.card J : ℝ) :=
      hj_cost.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht₀_depth) hJ_pos.le)
    let P : StdSimplex ℝ ({i : J // i ≠ j} → ι → Bool) :=
      { weights := Finsupp.equivFunOnFinite.symm fun xrest =>
          ∏ i : {i : J // i ≠ j}, ν.weights (xrest i)
        nonneg := fun xrest => by
          change 0 ≤ ∏ i : {i : J // i ≠ j}, ν.weights (xrest i)
          exact Finset.prod_nonneg fun i _ => ν.weights_nonneg _
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          have hfun : (fun xrest : {i : J // i ≠ j} → ι → Bool =>
                (Finsupp.equivFunOnFinite.symm
                  (fun xrest => ∏ i : {i : J // i ≠ j}, ν.weights (xrest i))) xrest) =
              (fun xrest => ∏ i : {i : J // i ≠ j}, ν.weights (xrest i)) := rfl
          rw [hfun, ← Fintype.prod_sum
            (fun (_ : {i : J // i ≠ j}) (xi : ι → Bool) => ν.weights xi)]
          have hsum : ∑ xi : ι → Bool, ν.weights xi = 1 := by simp
          simp [hsum] }
    let combine (xrest : {i : J // i ≠ j} → ι → Bool) (xj : ι → Bool) : J × ι → Bool :=
      Function.uncurry fun i => if h : i = j then xj else xrest ⟨i, h⟩
    let e : ({i : J // i ≠ j} → ι → Bool) × (ι → Bool) ≃ (J × ι → Bool) :=
      { toFun := fun p => combine p.1 p.2
        invFun := fun x => (fun i => Function.curry x i.1, Function.curry x j)
        left_inv := fun p => by
          ext i q
          · simp [combine, i.2]
          · simp [combine]
        right_inv := fun x => by
          ext ⟨i, q⟩
          by_cases h : i = j
          · subst h; simp [combine]
          · simp [combine, h] }
    have h_prob_combine : ∀ xrest xj,
        νk.weights (combine xrest xj) = P.weights xrest * ν.weights xj := by
      intro xrest xj
      have hleft : νk.weights (combine xrest xj) =
          ∏ i : J, ν.weights (Function.curry (combine xrest xj) i) := by
        simp [νk, prodInputSimplex]
      have hright : P.weights xrest = ∏ i : {i : J // i ≠ j}, ν.weights (xrest i) := rfl
      rw [hleft, hright]
      have hcurry : ∀ i : J,
          Function.curry (combine xrest xj) i = if h : i = j then xj else xrest ⟨i, h⟩ := by
        intro i; rfl
      simp_rw [hcurry]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => ν.weights (if h : i = j then xj else xrest ⟨i, h⟩)) (Finset.mem_univ j)]
      simp only [↓reduceDIte]
      rw [mul_comm _ (ν.weights xj)]
      congr 1
      refine Finset.prod_bij
        (fun i hi => (⟨i, (Finset.mem_erase.mp hi).1⟩ : {i : J // i ≠ j}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun i _ => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩)
        (fun i hi => by
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [hij])
    let A : ({i : J // i ≠ j} → ι → Bool) → ℝ := fun xrest =>
      ∑ xj : ι → Bool, ν.weights xj *
        (t₀.weightedCost (fun p => if p.1 = j then 1 else 0) (combine xrest xj) : ℝ)
    let B : ({i : J // i ≠ j} → ι → Bool) → ℝ := fun xrest =>
      ∑ xj : ι → Bool, ν.weights xj *
        (if totalizeRel (uncurryRel (tensorPower R J)) (combine xrest xj)
            (t₀.eval (combine xrest xj)) then 0 else 1)
    have hA_nonneg : ∀ xrest, 0 ≤ A xrest := fun xrest =>
      Finset.sum_nonneg fun xj _ => mul_nonneg (ν.weights_nonneg xj) (Nat.cast_nonneg _)
    have hB_nonneg : ∀ xrest, 0 ≤ B xrest := fun xrest =>
      Finset.sum_nonneg fun xj _ => mul_nonneg (ν.weights_nonneg xj) (by split_ifs <;> norm_num)
    have hEA : (P.weights.sum fun xrest w => w * A xrest) ≤ (c : ℝ) / (Fintype.card J : ℝ) := by
      refine le_trans (le_of_eq ?_) hj_cost'
      rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
        Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
      rw [← Fintype.sum_equiv e
        (fun p => P.weights p.1 * (ν.weights p.2 *
          (t₀.weightedCost (fun q => if q.1 = j then 1 else 0) (combine p.1 p.2) : ℝ)))
        (fun x => νk.weights x *
          (t₀.weightedCost (fun q => if q.1 = j then 1 else 0) x : ℝ))
        (fun p => by simp only [e, Equiv.coe_fn_mk, h_prob_combine, mul_assoc])]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xrest _ => ?_
      rw [Finset.mul_sum]
    have hEB : (P.weights.sum fun xrest w => w * B xrest) ≤ ε := by
      refine le_trans (le_of_eq ?_) ht₀_err
      rw [StdSimplex.errorProb_eq_sum,
        Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
        Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
      rw [← Fintype.sum_equiv e
        (fun p => P.weights p.1 * (ν.weights p.2 *
          (if totalizeRel (uncurryRel (tensorPower R J)) (combine p.1 p.2)
              (t₀.eval (combine p.1 p.2)) then 0 else 1)))
        (fun x => νk.weights x *
          (if totalizeRel (uncurryRel (tensorPower R J)) x (t₀.eval x) then 0 else 1))
        (fun p => by simp only [e, Equiv.coe_fn_mk, h_prob_combine, mul_assoc])]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xrest _ => ?_
      rw [Finset.mul_sum]
    obtain ⟨xrest, hxrest_supp, hxrest_A, hxrest_B⟩ :=
      simultaneous_markov P hA_nonneg hB_nonneg
        (div_nonneg (Nat.cast_nonneg c) hJ_pos.le) ε.coe_nonneg hδ0 hδ1 hEA hEB
    have hxrest_dom : ∀ i : {i : J // i ≠ j}, ∃ y, R (xrest i) y := by
      intro i
      apply hν_supp
      rw [Finsupp.mem_support_iff]
      intro h0
      rw [Finsupp.mem_support_iff] at hxrest_supp
      apply hxrest_supp
      change (∏ i' : {i : J // i ≠ j}, ν.weights (xrest i')) = 0
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    let t₂ := restrictBlock t₀ j xrest
    have ht₂_cost : t₂.distributionalCost ν ≤ (c : ℝ) / (δ * (Fintype.card J : ℝ)) := by
      have h_eq : t₂.distributionalCost ν = A xrest := by
        rw [DecisionTree.distributionalCost_eq_sum,
          Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
        refine Finset.sum_congr rfl fun xj _ => ?_
        rw [cost_restrictBlock]
      rw [h_eq]
      refine hxrest_A.trans (le_of_eq ?_)
      field_simp
    have ht₂_err :
        ν.errorProb (fun xj => totalizeRel R xj (t₂.eval xj)) ≤ (ε : ℝ) / (1 - δ) := by
      refine le_trans ?_ hxrest_B
      rw [StdSimplex.errorProb_eq_sum, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
      refine Finset.sum_le_sum fun xj _ => ?_
      by_cases h1 : totalizeRel R xj (t₂.eval xj)
      · simp only [h1, ↓reduceIte, mul_zero]
        exact mul_nonneg (ν.weights_nonneg xj) (by split_ifs <;> norm_num)
      · have h2 : ¬ totalizeRel (uncurryRel (tensorPower R J)) (combine xrest xj)
            (t₀.eval (combine xrest xj)) := by
          intro htot
          rcases htot with hrel | hndom
          · apply h1
            left
            rw [eval_restrictBlock]
            have hrelj := hrel j
            simpa [combine] using hrelj
          · apply hndom
            have hxj_dom : ∃ y, R xj y := by
              by_contra hnx
              exact h1 (Or.inr hnx)
            choose yrest hyrest using hxrest_dom
            obtain ⟨yj, hyj⟩ := hxj_dom
            refine ⟨fun i => if h : i = j then yj else yrest ⟨i, h⟩, fun i => ?_⟩
            by_cases hi : i = j
            · subst hi; simpa [combine] using hyj
            · simpa [combine, hi] using hyrest ⟨i, hi⟩
        simp [h1, h2]
    let t₃ := truncate (Classical.arbitrary β) t₂ bound
    have ht₃_depth : t₃.depth ≤ bound := depth_truncate_le _ t₂ bound
    have ht₃_err :
        ν.errorProb (fun xj => totalizeRel R xj (t₃.eval xj)) ≤ (ε' : ℝ) := by
      refine (distError_truncate_le (Classical.arbitrary β) t₂ ν R bound).trans ?_
      change ν.errorProb (fun xj => totalizeRel R xj (t₂.eval xj)) +
          t₂.distributionalCost ν / ((bound : ℝ) + 1) ≤ (ε : ℝ) / (1 - δ) + δ
      refine add_le_add ht₂_err ?_
      have hbound_pos : (0 : ℝ) < (bound : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hbound_pos]
      refine ht₂_cost.trans ?_
      have hlt : (c : ℝ) / (δ ^ 2 * (Fintype.card J : ℝ)) < (bound : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h_eq : (c : ℝ) / (δ * (Fintype.card J : ℝ)) =
          δ * ((c : ℝ) / (δ ^ 2 * (Fintype.card J : ℝ))) := by
        field_simp
      rw [h_eq]
      exact mul_le_mul_of_nonneg_left hlt.le hδ0.le
    exact (RandomizedCost.simplexDistributionalComplexity_le_cost
      (C := DecisionTree.randomizedCost ι β) ht₃_err).trans ht₃_depth
  · have h_zero : randRelComplexity ε' R = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [randRelComplexity_le_iff_forall_distRelComplexity_le]
      intro ν
      have herr : ν.errorProb
          (fun x => totalizeRel R x ((DecisionTree.leaf (Classical.arbitrary β)).eval x)) ≤ ε' := by
        have h0 : ν.errorProb
            (fun x => totalizeRel R x ((DecisionTree.leaf (Classical.arbitrary β)).eval x)) = 0 :=
          StdSimplex.errorProb_eq_zero_iff.mpr fun x _ =>
            Or.inr fun ⟨y, hy⟩ => hdom ⟨x, y, hy⟩
        rw [h0]
        exact ε'.coe_nonneg
      exact RandomizedCost.simplexDistributionalComplexity_le_cost
        (C := DecisionTree.randomizedCost ι β) (m := DecisionTree.leaf (Classical.arbitrary β)) herr
    rw [h_zero]
    simp

/-- **Randomized Direct Sum Theorem for Total Functions**: for every function `f : (ι → Bool) → β`,
nonempty finite block index type `J`, `ε : ℝ≥0`, and `0 < δ < 1`,
`δ^2 · |J| · R_{ε / (1 - δ) + δ}(f) ≤ R_ε(f^{⊗ J})`. -/
theorem randomized_direct_sum_fun [Fintype J] [Nonempty J]
    [Finite ι] [Nonempty β]
    (f : (ι → Bool) → β)
    {ε : ℝ≥0} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ^ 2 * (Fintype.card J : ℝ) *
      (Cslib.QueryComplexity.randomizedComplexity
        ⟨(ε : ℝ) / (1 - δ) + δ, by
          have := sub_pos.mpr hδ1
          positivity⟩ f : ℝ) ≤
      (Cslib.QueryComplexity.randomizedComplexity ε
        (fun x : J × ι → Bool => fun j => f (fun p => x (j, p))) : ℝ) := by
  have hrel : uncurryRel (tensorPower (fun x y => y = f x) J) =
      fun x ys => ys = fun j => f (fun p => x (j, p)) := by
    funext x ys
    exact propext ⟨fun h => funext fun j => h j, fun h j => congrFun h j⟩
  have h1 :
      Cslib.QueryComplexity.randomizedComplexity
          ⟨(ε : ℝ) / (1 - δ) + δ, by have := sub_pos.mpr hδ1; positivity⟩ f =
        randRelComplexity
          ⟨(ε : ℝ) / (1 - δ) + δ, by have := sub_pos.mpr hδ1; positivity⟩
          (fun x y => y = f x) :=
    (randRelComplexity_eq_randomizedComplexity _ f).symm
  have h2 :
      Cslib.QueryComplexity.randomizedComplexity ε
          (fun x : J × ι → Bool => fun j => f (fun p => x (j, p))) =
        randRelComplexity ε (uncurryRel (tensorPower (fun x y => y = f x) J)) := by
    rw [hrel]
    exact (randRelComplexity_eq_randomizedComplexity ε
      (fun x : J × ι → Bool => fun j => f (fun p => x (j, p)))).symm
  rw [h1, h2]
  exact randomized_direct_sum (J := J) (fun x y => y = f x) hδ0 hδ1

end RandomizedDirectSum

/-! ## Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- The 1-bit identity function has deterministic decision tree complexity `1`. -/
theorem complexity_idBit :
    DecisionTree.complexity (fun x : Fin 1 → Bool => x 0) = 1 := by
  refine le_antisymm ?_ ?_
  · refine DecisionTree.complexity_le_depth (t := .node 0 (.leaf false) (.leaf true)) ?_
    intro x
    cases h : x 0 <;> simp [h]
  · by_contra h
    have h0 : DecisionTree.complexity (fun x : Fin 1 → Bool => x 0) = 0 := by omega
    have hconst := DecisionTree.complexity_eq_zero_iff.mp h0
    have := hconst (fun _ => false) (fun _ => true)
    simp at this

/-- Two independent copies of the 1-bit identity function have deterministic decision tree
complexity `2` (instantiating `deterministic_direct_sum_fun`). -/
theorem complexity_idBit_two :
    DecisionTree.complexity (fun x : Fin 2 × Fin 1 → Bool => fun j => x (j, 0)) = 2 := by
  rw [deterministic_direct_sum_fun (J := Fin 2) (fun x : Fin 1 → Bool => x 0),
    complexity_idBit, Fintype.card_fin]

/-- The 1-bit identity function has `1 / 4`-error randomized decision tree complexity `1`. -/
theorem randomizedComplexity_idBit_quarter :
    Cslib.QueryComplexity.randomizedComplexity (⟨1 / 4, by norm_num⟩ : ℝ≥0)
      (fun x : Fin 1 → Bool => x 0) = 1 := by
  refine le_antisymm ?_ ?_
  · exact (DecisionTree.randomizedComplexity_le_complexity _).trans_eq complexity_idBit
  · by_contra h
    have h0 : Cslib.QueryComplexity.randomizedComplexity (⟨1 / 4, by norm_num⟩ : ℝ≥0)
        (fun x : Fin 1 → Bool => x 0) = 0 := by omega
    obtain ⟨μ, hμ_comp, hμ_depth⟩ :=
      Cslib.QueryComplexity.exists_computes_depth_eq_randomizedComplexity
        (ε := (⟨1 / 4, by norm_num⟩ : ℝ≥0)) (fun x : Fin 1 → Bool => x 0)
    rw [h0] at hμ_depth
    let x₀ : Fin 1 → Bool := fun _ => false
    let x₁ : Fin 1 → Bool := fun _ => true
    have herr₀ : μ.errorProb (fun x : Fin 1 → Bool => x 0) x₀ ≤ 1 / 4 := hμ_comp x₀
    have herr₁ : μ.errorProb (fun x : Fin 1 → Bool => x 0) x₁ ≤ 1 / 4 := hμ_comp x₁
    have hsum_ge : (1 : ℝ) ≤ μ.errorProb (fun x : Fin 1 → Bool => x 0) x₀ +
        μ.errorProb (fun x : Fin 1 → Bool => x 0) x₁ := by
      rw [RandomizedDecisionTree.errorProb_eq_sum, RandomizedDecisionTree.errorProb_eq_sum]
      simp only [Finsupp.sum]
      rw [← Finset.sum_add_distrib]
      have htot : (∑ t ∈ μ.weights.support, μ.weights t) = 1 := by
        simpa [Finsupp.sum] using μ.total
      rw [← htot]
      refine Finset.sum_le_sum fun t ht => ?_
      have htd : t.depth ≤ 0 := (RandomizedDecisionTree.depth_le_depth ht).trans hμ_depth.le
      cases t with
      | leaf b =>
        cases b
        · have hfalse : x₀ 0 = false := rfl
          have htrue : x₁ 0 = true := rfl
          simp [hfalse, htrue, htot]
        · have hfalse : x₀ 0 = false := rfl
          have htrue : x₁ 0 = true := rfl
          simp [hfalse, htrue, htot]
      | node _ _ _ =>
        simp [DecisionTree.depth_node] at htd
    linarith

/-- Concrete non-vacuity witness for `randomized_direct_sum_fun`: on the 1-bit identity function
with `J = Fin 2`, `ε = 0`, and `δ = 1 / 4`, the lower bound is strictly positive (`1 / 8 > 0`). -/
theorem randomized_direct_sum_idBit_witness :
    (0 : ℝ) < (1 / 4 : ℝ) ^ 2 * (Fintype.card (Fin 2) : ℝ) *
        (Cslib.QueryComplexity.randomizedComplexity
          ⟨((0 : ℝ≥0) : ℝ) / (1 - (1 / 4 : ℝ)) + (1 / 4 : ℝ), by norm_num⟩
          (fun x : Fin 1 → Bool => x 0) : ℝ) ∧
      (1 / 4 : ℝ) ^ 2 * (Fintype.card (Fin 2) : ℝ) *
        (Cslib.QueryComplexity.randomizedComplexity
          ⟨((0 : ℝ≥0) : ℝ) / (1 - (1 / 4 : ℝ)) + (1 / 4 : ℝ), by norm_num⟩
          (fun x : Fin 1 → Bool => x 0) : ℝ) ≤
        (Cslib.QueryComplexity.randomizedComplexity 0
          (fun x : Fin 2 × Fin 1 → Bool => fun j => x (j, 0)) : ℝ) := by
  refine ⟨?_, randomized_direct_sum_fun (J := Fin 2) (fun x : Fin 1 → Bool => x 0)
    (ε := 0) (δ := 1 / 4) (by norm_num) (by norm_num)⟩
  have hε : (⟨((0 : ℝ≥0) : ℝ) / (1 - (1 / 4 : ℝ)) + (1 / 4 : ℝ), by norm_num⟩ : ℝ≥0) =
      ⟨1 / 4, by norm_num⟩ := by
    ext
    norm_num
  rw [hε, randomizedComplexity_idBit_quarter, Fintype.card_fin]
  norm_num

end Witnesses

end CslibFrontier.QueryComplexity
