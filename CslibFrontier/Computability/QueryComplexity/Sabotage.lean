module

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Composition
public import CslibFrontier.Computability.DecisionTree.Cost
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sabotage Query Complexity of Boolean Functions

This module defines bounded-error and expected sabotage query complexity (`RS_ε` and `RS_E`) for
total Boolean functions over finite coordinate sets and establishes their fundamental properties:
characterization via sensitive coordinates, exponential one-sided error reduction, sensitivity
lower bounds, randomized query upper bounds, and constant-factor equivalence between worst-case
bounded-error and zero-error expected sabotage complexity.

## Main definitions

* `CslibFrontier.QueryComplexity.Distinguishes`: whether a deterministic decision tree queries a
  coordinate on which two inputs differ.
* `CslibFrontier.QueryComplexity.sabotageComplexity`: bounded-error sabotage query complexity
  `RS_ε(g)` of a total Boolean function `g`.
* `CslibFrontier.QueryComplexity.expectedSabotageComplexity`: zero-error expected sabotage query
  complexity `RS_E(g)`.

## Main results

* `CslibFrontier.QueryComplexity.sabotageComplexity_le_iff_exists_sensitive_hit`: equivalence
  between distinguishing all opposing input pairs and querying every sensitive coordinate with high
  probability.
* `CslibFrontier.QueryComplexity.sabotageComplexity_error_reduction`: one-sided error reduction
  `RS_ε(g) ≤ 2 · RS_{ε'}(g) · log(1 / ε) / log(1 / ε')`.
* `CslibFrontier.QueryComplexity.one_sub_mul_sensitivity_le_sabotageComplexity`: sensitivity lower
  bound `(1 - ε) · s(g) ≤ RS_ε(g)`.
* `CslibFrontier.QueryComplexity.sabotageComplexityDefault_le_three_mul_randomizedComplexity`:
  upper bound `RS(g) ≤ 3 · R(g)`.
* `CslibFrontier.QueryComplexity.sabotageComplexity_le_div_expectedSabotageComplexity` and
  `CslibFrontier.QueryComplexity.one_sub_mul_expectedSabotageComplexity_le_sabotageComplexity`:
  equivalence `(1 - ε) · RS_E(g) ≤ RS_ε(g) ≤ RS_E(g) / ε`.
-/

public section

open scoped NNReal BigOperators
open Cslib Convexity Finset

namespace CslibFrontier.QueryComplexity

/-- Coordinate `i` is sensitive for `g` at `x` if flipping `x i` changes `g x`. -/
@[expose] def IsSensitive {ι : Type*} [DecidableEq ι] (g : (ι → Bool) → Bool)
    (x : ι → Bool) (i : ι) : Prop :=
  g (Function.update x i (!x i)) ≠ g x

instance instDecidableIsSensitive {ι : Type*} [DecidableEq ι] (g : (ι → Bool) → Bool)
    (x : ι → Bool) : DecidablePred (IsSensitive g x) :=
  fun i ↦ inferInstanceAs (Decidable (g (Function.update x i (!x i)) ≠ g x))

/-- Set of coordinates sensitive for `g` at `x`. -/
@[expose] def sensitiveCoords {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → Bool)
    (x : ι → Bool) : Finset ι :=
  Finset.univ.filter (IsSensitive g x)

/-- Pointwise sensitivity of `g` at `x`. -/
@[expose] def sensitivityAt {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → Bool)
    (x : ι → Bool) : ℕ :=
  (sensitiveCoords g x).card

/-- Maximum sensitivity of `g`. -/
@[expose] def sensitivity {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt g)

/-- Truncate a decision tree at depth `k`, replacing subtrees at depth `k` with `default`. -/
@[expose] def truncate {ι β : Type*} (default : β) : ℕ → DecisionTree ι β → DecisionTree ι β
  | _, .leaf b => .leaf b
  | 0, .node _ _ _ => .leaf default
  | k + 1, .node i t₀ t₁ => .node i (truncate default k t₀) (truncate default k t₁)

/-- Depth of a truncated tree is at most `k`. -/
theorem depth_truncate_le {ι β : Type*} (default : β) (k : ℕ) (t : DecisionTree ι β) :
    (truncate default k t).depth ≤ k := by
  induction k generalizing t with
  | zero => cases t <;> simp [truncate]
  | succ k ih =>
    cases t with
    | leaf _ => simp [truncate]
    | node _ t₀ t₁ =>
      simp only [truncate, DecisionTree.depth_node]
      have h₀ := ih t₀
      have h₁ := ih t₁
      omega

/-- Relabelling leaves preserves the set of queried coordinates. -/
theorem queries_map {ι β γ : Type*} [DecidableEq ι] (f : β → γ) (t : DecisionTree ι β)
    (x : ι → Bool) : (t.map f).queries x = t.queries x := by
  induction t with
  | leaf => rfl
  | node j t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.map, DecisionTree.queries_node]
    cases x j <;> simp [ih₀, ih₁]

/-- A deterministic decision tree `t` distinguishes `x` and `y` if, when run on `x`, it queries
some coordinate `i` with `x i ≠ y i`. -/
@[expose] def Distinguishes {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) (x y : ι → Bool) : Prop :=
  ∃ i ∈ t.queries x, x i ≠ y i

instance instDecidableDistinguishes {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) (x y : ι → Bool) : Decidable (Distinguishes t x y) :=
  inferInstanceAs (Decidable (∃ i ∈ t.queries x, x i ≠ y i))

/-- Distinguishing a pair `(x, y)` is symmetric in `x` and `y`. -/
theorem distinguishes_comm {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) (x y : ι → Bool) :
    Distinguishes t x y ↔ Distinguishes t y x := by
  have hdir (a b : ι → Bool) : Distinguishes t a b → Distinguishes t b a := by
    intro h
    by_contra hnot
    simp only [Distinguishes, not_exists, not_and, not_not] at hnot
    have hq : t.queries a = t.queries b :=
      t.queries_eq_of_forall_mem_queries fun i hi ↦ (hnot i hi).symm
    obtain ⟨i, hi, hne⟩ := h
    exact hne (hnot i (hq ▸ hi)).symm
  exact ⟨hdir x y, hdir y x⟩

/-- Probability that a tree drawn from `μ` fails to distinguish `x` and `y`. -/
@[expose] noncomputable def sabotageFailProb {ι β : Type*} [DecidableEq ι]
    (μ : RandomizedDecisionTree ι β) (x y : ι → Bool) : ℝ :=
  StdSimplex.errorProb (fun t : DecisionTree ι β ↦ Distinguishes t x y) μ

/-- Explicit weighted-sum expansion of `sabotageFailProb`. -/
theorem sabotageFailProb_eq_sum {ι β : Type*} [DecidableEq ι]
    (μ : RandomizedDecisionTree ι β) (x y : ι → Bool) :
    sabotageFailProb μ x y =
      μ.weights.sum fun t w ↦ w * if Distinguishes t x y then 0 else 1 :=
  StdSimplex.errorProb_eq_sum _ μ

/-- `sabotageFailProb` is symmetric in `x` and `y`. -/
theorem sabotageFailProb_comm {ι β : Type*} [DecidableEq ι]
    (μ : RandomizedDecisionTree ι β) (x y : ι → Bool) :
    sabotageFailProb μ x y = sabotageFailProb μ y x := by
  simp only [sabotageFailProb_eq_sum, distinguishes_comm]

/-- A randomized decision tree `μ` solves the sabotage problem for `g` with error `ε` if every pair
`(x, y) ∈ g⁻¹(0) × g⁻¹(1)` is distinguished with probability at least `1 - ε`. -/
@[expose] def SabotageComputes {ι β : Type*} [DecidableEq ι]
    (μ : RandomizedDecisionTree ι β) (ε : ℝ) (g : (ι → Bool) → Bool) : Prop :=
  ∀ x y, g x = false → g y = true → sabotageFailProb μ x y ≤ ε

/-- Monotonicity of `SabotageComputes` in the error parameter. -/
theorem SabotageComputes.mono {ι β : Type*} [DecidableEq ι]
    {μ : RandomizedDecisionTree ι β} {ε ε' : ℝ} {g : (ι → Bool) → Bool}
    (h : SabotageComputes μ ε g) (hε : ε ≤ ε') : SabotageComputes μ ε' g :=
  fun x y hx hy ↦ (h x y hx hy).trans hε

/-- Bounded-error sabotage query complexity `RS_ε(g)`. -/
@[expose] noncomputable def sabotageComplexity {ι : Type*} [DecidableEq ι]
    (ε : ℝ≥0) (g : (ι → Bool) → Bool) : ℕ :=
  sInf {d | ∃ μ : RandomizedDecisionTree ι Unit, SabotageComputes μ ε g ∧ μ.depth ≤ d}

/-- Default sabotage query complexity `RS(g) := RS_{1/3}(g)`. -/
@[expose] noncomputable def sabotageComplexityDefault {ι : Type*} [DecidableEq ι]
    (g : (ι → Bool) → Bool) : ℕ :=
  sabotageComplexity (1 / 3) g

/-- Any tree solving sabotage with error `ε` gives an upper bound on `sabotageComplexity ε g`. -/
theorem sabotageComplexity_le_depth {ι : Type*} [DecidableEq ι]
    {ε : ℝ≥0} {g : (ι → Bool) → Bool} {μ : RandomizedDecisionTree ι Unit}
    (h : SabotageComputes μ ε g) : sabotageComplexity ε g ≤ μ.depth :=
  Nat.sInf_le ⟨μ, h, le_rfl⟩

/-- `RS_ε(g)` is attained by some randomized decision tree. -/
theorem exists_sabotageComputes_depth_eq {ι : Type*} [Finite ι] [DecidableEq ι]
    (ε : ℝ≥0) (g : (ι → Bool) → Bool) :
    ∃ μ : RandomizedDecisionTree ι Unit,
      SabotageComputes μ ε g ∧ μ.depth = sabotageComplexity ε g := by
  let _ := Fintype.ofFinite ι
  obtain ⟨t, ht, -⟩ := DecisionTree.exists_computes g
  have hex : ∃ μ : RandomizedDecisionTree ι Unit, SabotageComputes μ ε g := by
    refine ⟨StdSimplex.single (t.map fun _ ↦ ()), fun x y hx hy ↦ ?_⟩
    have hdist : Distinguishes (t.map fun _ ↦ ()) x y := by
      by_contra hnot
      simp only [Distinguishes, queries_map, not_exists, not_and, not_not] at hnot
      have hev := t.eval_eq_of_forall_mem_queries fun i hi ↦ (hnot i hi).symm
      rw [ht y, ht x, hx, hy] at hev
      exact Bool.noConfusion hev
    rw [sabotageFailProb,
      StdSimplex.errorProb_single_of_pos (Acc := fun s : DecisionTree ι Unit ↦ Distinguishes s x y)
        hdist]
    exact ε.coe_nonneg
  exact Nat.exists_eq_sInf_of_exists RandomizedDecisionTree.depth hex

/-- Characterization of `sabotageComplexity ε g ≤ r`. -/
theorem sabotageComplexity_le_iff {ι : Type*} [Finite ι] [DecidableEq ι]
    {ε : ℝ≥0} {g : (ι → Bool) → Bool} {r : ℕ} :
    sabotageComplexity ε g ≤ r ↔
      ∃ μ : RandomizedDecisionTree ι Unit, SabotageComputes μ ε g ∧ μ.depth ≤ r :=
  Nat.sInf_le_iff_of_exists (exists_sabotageComputes_depth_eq ε g)

/-- `sabotageComplexity` is antitone in the error tolerance `ε`. -/
theorem sabotageComplexity_antitone {ι : Type*} [Finite ι] [DecidableEq ι]
    {ε ε' : ℝ≥0} (hε : ε ≤ ε') (g : (ι → Bool) → Bool) :
    sabotageComplexity ε' g ≤ sabotageComplexity ε g := by
  obtain ⟨μ, hμ, hd⟩ := exists_sabotageComputes_depth_eq ε g
  exact (sabotageComplexity_le_depth (hμ.mono (by exact_mod_cast hε))).trans_eq hd

/-- Number of queries a deterministic tree `t` makes on `x` up to and including the first
coordinate where `x` and `y` differ, or `t.cost x` if no such coordinate is queried. -/
@[expose] def sabotageCost {ι β : Type*} :
    DecisionTree ι β → (ι → Bool) → (ι → Bool) → ℕ
  | .leaf _, _, _ => 0
  | .node i t₀ t₁, x, y =>
      if x i ≠ y i then 1
      else cond (x i) (sabotageCost t₁ x y) (sabotageCost t₀ x y) + 1

/-- `sabotageCost` is symmetric in `x` and `y`. -/
theorem sabotageCost_comm {ι β : Type*} (t : DecisionTree ι β) (x y : ι → Bool) :
    sabotageCost t x y = sabotageCost t y x := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [sabotageCost]
    by_cases h : x i = y i
    · have h1 : ¬ x i ≠ y i := not_not.mpr h
      have h2 : ¬ y i ≠ x i := not_not.mpr h.symm
      rw [ite_eq_right h1, ite_eq_right h2, h, ih₀, ih₁]
    · rw [ite_eq_left h, ite_eq_left (Ne.symm h)]

/-- `sabotageCost` is bounded above by the ordinary execution cost `t.cost x`. -/
theorem sabotageCost_le_cost {ι β : Type*} (t : DecisionTree ι β) (x y : ι → Bool) :
    sabotageCost t x y ≤ t.cost x := by
  induction t with
  | leaf => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [sabotageCost, DecisionTree.cost_node]
    split_ifs
    · omega
    · cases x i <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- Expected sabotage cost of a randomized decision tree `μ` on pair `(x, y)`. -/
@[expose] noncomputable def expectedSabotageCost {ι β : Type*}
    (μ : RandomizedDecisionTree ι β) (x y : ι → Bool) : ℝ :=
  μ.weights.sum fun t w ↦ w * (sabotageCost t x y : ℝ)

/-- Expected sabotage cost is nonnegative. -/
theorem expectedSabotageCost_nonneg {ι β : Type*}
    (μ : RandomizedDecisionTree ι β) (x y : ι → Bool) : 0 ≤ expectedSabotageCost μ x y :=
  Finset.sum_nonneg fun t _ ↦ mul_nonneg (μ.weights_nonneg t) (Nat.cast_nonneg _)

/-- Zero-error expected sabotage complexity `RS_E(g)`: infimum over zero-error randomized decision
trees `μ` for `g` of `max_{x ∈ g⁻¹(0), y ∈ g⁻¹(1)} expectedSabotageCost μ x y`. -/
@[expose] noncomputable def expectedSabotageComplexity {ι : Type*}
    (g : (ι → Bool) → Bool) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∃ μ : RandomizedDecisionTree ι Bool,
    μ.Computes 0 g ∧ ∀ x y, g x = false → g y = true → expectedSabotageCost μ x y ≤ c}

private theorem expectedSabotageComplexity_nonempty {ι : Type*} [Finite ι]
    (g : (ι → Bool) → Bool) :
    {c | 0 ≤ c ∧ ∃ μ : RandomizedDecisionTree ι Bool,
      μ.Computes 0 g ∧
        ∀ x y, g x = false → g y = true → expectedSabotageCost μ x y ≤ c}.Nonempty := by
  obtain ⟨t, ht, -⟩ := DecisionTree.exists_computes_depth_eq_complexity g
  refine ⟨t.depth, Nat.cast_nonneg _, StdSimplex.single t,
    RandomizedDecisionTree.computes_single ht le_rfl, ?_⟩
  intro x y _ _
  rw [expectedSabotageCost, StdSimplex.weights_single, Finsupp.sum_single_index (zero_mul _),
    one_mul]
  exact_mod_cast (sabotageCost_le_cost t x y).trans (t.cost_le_depth x)

/-- Upper bound witness for `expectedSabotageComplexity`. -/
theorem expectedSabotageComplexity_le {ι : Type*} {g : (ι → Bool) → Bool}
    {μ : RandomizedDecisionTree ι Bool} {c : ℝ} (hc0 : 0 ≤ c) (hμ : μ.Computes 0 g)
    (hc : ∀ x y, g x = false → g y = true → expectedSabotageCost μ x y ≤ c) :
    expectedSabotageComplexity g ≤ c :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hc0, μ, hμ, hc⟩

/-- Lower bound witness for `expectedSabotageComplexity`. -/
theorem le_expectedSabotageComplexity {ι : Type*} [Finite ι] {g : (ι → Bool) → Bool} {c : ℝ}
    (h : ∀ (μ : RandomizedDecisionTree ι Bool) (d : ℝ), 0 ≤ d → μ.Computes 0 g →
      (∀ x y, g x = false → g y = true → expectedSabotageCost μ x y ≤ d) → c ≤ d) :
    c ≤ expectedSabotageComplexity g :=
  le_csInf (expectedSabotageComplexity_nonempty g) fun _ ⟨hd0, μ, hμ, hd⟩ ↦ h μ _ hd0 hμ hd

/-- Independent product of two finitely supported distributions on `α` and `β`. -/
@[expose] noncomputable def simplexProd {α β : Type*}
    (μ : StdSimplex ℝ α) (ν : StdSimplex ℝ β) : StdSimplex ℝ (α × β) where
  weights :=
    let _ := Classical.decEq α
    let _ := Classical.decEq β
    Finsupp.onFinset (μ.weights.support ×ˢ ν.weights.support)
      (fun p ↦ μ.weights p.1 * ν.weights p.2)
      (fun p hp ↦ by
        simp only [Finset.mem_product, Finsupp.mem_support_iff, ne_eq]
        exact ⟨fun h ↦ hp (by simp [h]), fun h ↦ hp (by simp [h])⟩)
  nonneg p := mul_nonneg (μ.weights_nonneg p.1) (ν.weights_nonneg p.2)
  total := by
    classical
    rw [Finsupp.sum_of_support_subset _ (Finsupp.support_onFinset_subset) _ (fun _ _ ↦ rfl)]
    simp only [Finsupp.onFinset_apply, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    have hμ : ∑ a ∈ μ.weights.support, μ.weights a = 1 := μ.total
    have hν : ∑ b ∈ ν.weights.support, ν.weights b = 1 := ν.total
    rw [hμ, hν, mul_one]

private theorem weights_simplexProd {α β : Type*} (μ : StdSimplex ℝ α) (ν : StdSimplex ℝ β)
    (p : α × β) : (simplexProd μ ν).weights p = μ.weights p.1 * ν.weights p.2 :=
  rfl

private theorem mem_support_simplexProd {α β : Type*} {μ : StdSimplex ℝ α} {ν : StdSimplex ℝ β}
    {p : α × β} (hp : p ∈ (simplexProd μ ν).weights.support) :
    p.1 ∈ μ.weights.support ∧ p.2 ∈ ν.weights.support := by
  rw [Finsupp.mem_support_iff, weights_simplexProd, mul_ne_zero_iff] at hp
  exact ⟨Finsupp.mem_support_iff.mpr hp.1, Finsupp.mem_support_iff.mpr hp.2⟩

private theorem sum_simplexProd {α β : Type*} (μ : StdSimplex ℝ α) (ν : StdSimplex ℝ β)
    (f : α × β → ℝ) :
    ((simplexProd μ ν).weights.sum fun p w ↦ w * f p) =
      μ.weights.sum fun a wa ↦ ν.weights.sum fun b wb ↦ wa * wb * f (a, b) := by
  classical
  have hsub : (simplexProd μ ν).weights.support ⊆ μ.weights.support ×ˢ ν.weights.support := by
    intro p hp
    exact Finset.mem_product.mpr (mem_support_simplexProd hp)
  rw [Finsupp.sum_of_support_subset _ hsub (fun p w ↦ w * f p) (fun p _ ↦ zero_mul (f p)),
    Finset.sum_product]
  simp only [weights_simplexProd, Finsupp.sum]

/-- `k` independent draws from a finitely supported distribution `μ : StdSimplex ℝ α`. -/
@[expose] noncomputable def simplexIID {α : Type*} (μ : StdSimplex ℝ α) :
    (k : ℕ) → StdSimplex ℝ (Fin k → α)
  | 0 => StdSimplex.single Fin.elim0
  | k + 1 => (simplexProd μ (simplexIID μ k)).map fun p ↦ Fin.cons p.1 p.2

private theorem mem_support_simplexIID {α : Type*} {μ : StdSimplex ℝ α} :
    ∀ {k : ℕ} {v : Fin k → α}, v ∈ (simplexIID μ k).weights.support →
      ∀ j, v j ∈ μ.weights.support
  | 0, _, _, j => j.elim0
  | k + 1, v, hv, j => by
    obtain ⟨⟨a, r⟩, har, rfl⟩ := StdSimplex.exists_of_mem_support_map hv
    obtain ⟨ha, hr⟩ := mem_support_simplexProd har
    exact Fin.cases ha (fun j' ↦ mem_support_simplexIID hr j') j

private theorem sum_simplexIID_prod {α : Type*} (μ : StdSimplex ℝ α) (f : α → ℝ) :
    ∀ k : ℕ, ((simplexIID μ k).weights.sum fun v w ↦ w * ∏ j : Fin k, f (v j)) =
      (μ.weights.sum fun a w ↦ w * f a) ^ k
  | 0 => by
    simp only [simplexIID, StdSimplex.weights_single, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one, pow_zero]
    exact Finsupp.sum_single_index rfl
  | k + 1 => by
    rw [simplexIID, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      sum_simplexProd]
    have hstep (a : α) (wa : ℝ) :
        ((simplexIID μ k).weights.sum fun r wr ↦
          wa * wr * ∏ j : Fin (k + 1), f ((Fin.cons a r : Fin (k + 1) → α) j)) =
        (wa * f a) * ((simplexIID μ k).weights.sum fun r wr ↦ wr * ∏ j : Fin k, f (r j)) := by
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    simp_rw [hstep, sum_simplexIID_prod μ f k]
    rw [Finsupp.sum, ← Finset.sum_mul, pow_succ']
    rfl

private theorem queries_bind {ι β γ : Type*} [DecidableEq ι] (t : DecisionTree ι β)
    (k : β → DecisionTree ι γ) (x : ι → Bool) :
    (t.bind k).queries x = t.queries x ∪ (k (t.eval x)).queries x := by
  induction t with
  | leaf b => simp [DecisionTree.bind, DecisionTree.queries, DecisionTree.eval]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.node_bind, DecisionTree.queries_node, DecisionTree.eval_node]
    cases hx : x i
    · simp only [Bool.cond_false, ih₀, Finset.insert_union]
    · simp only [Bool.cond_true, ih₁, Finset.insert_union]

private theorem queries_seqFin {ι β : Type*} [DecidableEq ι] :
    ∀ {k : ℕ} (ts : Fin k → DecisionTree ι β) (x : ι → Bool),
      (DecisionTree.seqFin ts).queries x = Finset.univ.biUnion fun j ↦ (ts j).queries x
  | 0, _, _ => by simp [DecisionTree.seqFin]
  | k + 1, ts, x => by
    simp only [DecisionTree.seqFin, queries_bind, DecisionTree.queries_leaf, Finset.union_empty,
      queries_seqFin (fun j ↦ ts j.succ) x]
    ext i
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨j, hj⟩)
      · exact ⟨0, h⟩
      · exact ⟨j.succ, hj⟩
    · rintro ⟨j, hj⟩
      refine Fin.cases ?_ ?_ j hj
      · exact fun h0 ↦ Or.inl h0
      · exact fun j' h' ↦ Or.inr ⟨j', h'⟩

/-- Independent sequential repetition of an unlabelled randomized decision tree `k` times. -/
@[expose] noncomputable def repeatSeq {ι : Type*} (μ : RandomizedDecisionTree ι Unit) (k : ℕ) :
    RandomizedDecisionTree ι Unit :=
  (simplexIID μ k).map fun ts ↦ (DecisionTree.seqFin ts).map fun _ ↦ ()

/-- Depth of `repeatSeq μ k` is at most `k * μ.depth`. -/
theorem depth_repeatSeq_le {ι : Type*} (μ : RandomizedDecisionTree ι Unit) (k : ℕ) :
    (repeatSeq μ k).depth ≤ k * μ.depth := by
  refine RandomizedDecisionTree.depth_le_iff.mpr fun t ht ↦ ?_
  obtain ⟨ts, hts, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
  rw [DecisionTree.depth_map]
  refine DecisionTree.depth_seqFin_le ts fun j ↦ ?_
  exact RandomizedDecisionTree.depth_le_depth (mem_support_simplexIID hts j)

/-- Sabotage failure probability decays exponentially under independent sequential repetition. -/
theorem sabotageFailProb_repeatSeq {ι : Type*} [DecidableEq ι]
    (μ : RandomizedDecisionTree ι Unit) (k : ℕ) (x y : ι → Bool) :
    sabotageFailProb (repeatSeq μ k) x y = sabotageFailProb μ x y ^ k := by
  rw [sabotageFailProb_eq_sum, repeatSeq, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  have hprod (ts : Fin k → DecisionTree ι Unit) :
      (if Distinguishes ((DecisionTree.seqFin ts).map fun _ ↦ ()) x y then (0 : ℝ) else 1) =
        ∏ j : Fin k, if Distinguishes (ts j) x y then (0 : ℝ) else 1 := by
    have hiff : Distinguishes ((DecisionTree.seqFin ts).map fun _ ↦ ()) x y ↔
        ∃ j : Fin k, Distinguishes (ts j) x y := by
      simp only [Distinguishes, queries_map, queries_seqFin, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨i, ⟨j, hj⟩, hne⟩ ↦ ⟨j, i, hj, hne⟩, fun ⟨j, i, hj, hne⟩ ↦ ⟨i, ⟨j, hj⟩, hne⟩⟩
    by_cases h : ∃ j : Fin k, Distinguishes (ts j) x y
    · obtain ⟨j, hj⟩ := h
      rw [ite_eq_left (hiff.mpr ⟨j, hj⟩),
        Finset.prod_eq_zero (f := fun j' : Fin k ↦ if Distinguishes (ts j') x y then (0 : ℝ) else 1)
          (Finset.mem_univ j) (ite_eq_left hj)]
    · push Not at h
      rw [ite_eq_right (mt hiff.mp (by push Not; exact h)),
        Finset.prod_eq_one fun j _ ↦ ite_eq_right (h j)]
  simp_rw [hprod]
  rw [sum_simplexIID_prod μ (fun t : DecisionTree ι Unit ↦
      if Distinguishes t x y then (0 : ℝ) else 1) k,
    sabotageFailProb_eq_sum]

private theorem distinguishes_update_iff {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β)
    (x : ι → Bool) (i : ι) :
    Distinguishes t x (Function.update x i (!x i)) ↔ i ∈ t.queries x := by
  constructor
  · rintro ⟨j, hj, hne⟩
    by_cases hji : j = i
    · exact hji ▸ hj
    · exfalso; exact hne (Function.update_of_ne hji _ _).symm
  · intro hi
    exact ⟨i, hi, by rw [Function.update_self]; cases x i <;> simp⟩

private theorem exists_sensitive_bridge {ι : Type*} [Finite ι] [DecidableEq ι]
    {g : (ι → Bool) → Bool} {w y : ι → Bool} (hw : g w = false) (hy : g y = true) :
    ∃ (u : ι → Bool) (m : ι),
      (∀ i, w i = y i → u i = w i) ∧ w m ≠ y m ∧ IsSensitive g u m := by
  let _ := Fintype.ofFinite ι
  suffices ∀ (k : ℕ) (S : Finset ι) (w : ι → Bool), S.card = k →
      (∀ i ∈ S, w i ≠ y i) → (∀ i ∉ S, w i = y i) → g w = false →
      ∃ (u : ι → Bool) (m : ι),
        (∀ i ∉ S, u i = w i) ∧ m ∈ S ∧ IsSensitive g u m by
    set S : Finset ι := Finset.univ.filter fun i ↦ w i ≠ y i
    obtain ⟨u, m, hu, hmS, hsens⟩ := this S.card S w rfl
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun i hi ↦ not_ne_iff.mp fun hne ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
      hw
    exact ⟨u, m, fun i hwi ↦ hu i (by simp [S, hwi]), (Finset.mem_filter.mp hmS).2, hsens⟩
  intro k
  induction k with
  | zero =>
    intro S w hcard _ hall hw0
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    have hwy : w = y := funext fun i ↦ hall i (by simp [hS])
    rw [hwy, hy] at hw0
    exact Bool.noConfusion hw0
  | succ k ih =>
    intro S w hcard hne hall hw0
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hSne
    set w' := Function.update w a (!w a)
    by_cases hgw' : g w' = true
    · exact ⟨w, a, fun _ _ ↦ rfl, ha, by rw [IsSensitive, hw0, hgw']; decide⟩
    · have hgw'0 : g w' = false := Bool.eq_false_iff.mpr hgw'
      have hcard' : (S.erase a).card = k := by
        have := Finset.card_erase_of_mem ha
        omega
      have hne' : ∀ i ∈ S.erase a, w' i ≠ y i := by
        intro i hi
        have ⟨hia, hiS⟩ := Finset.mem_erase.mp hi
        simpa [w', Function.update_of_ne hia] using hne i hiS
      have hall' : ∀ i ∉ S.erase a, w' i = y i := by
        intro i hi
        by_cases hia : i = a
        · subst hia
          have hwa := hne i ha
          simp only [w', Function.update_self]
          cases h1 : w i <;> cases h2 : y i <;> simp_all
        · have hiS : i ∉ S := fun hS ↦ hi (Finset.mem_erase.mpr ⟨hia, hS⟩)
          simpa [w', Function.update_of_ne hia] using hall i hiS
      obtain ⟨u, m, hu, hm, hsens⟩ := ih (S.erase a) w' hcard' hne' hall' hgw'0
      refine ⟨u, m, fun i hiS ↦ ?_, Finset.erase_subset a S hm, hsens⟩
      have hia : i ≠ a := fun h ↦ hiS (h ▸ ha)
      have hi' : i ∉ S.erase a := fun h ↦ hiS (Finset.erase_subset a S h)
      rw [hu i hi']
      exact Function.update_of_ne hia _ _

/-- A randomized decision tree `μ` solves sabotage for `g` with error `ε` if and only if for every
input `x` and every sensitive coordinate `i` of `x`, `μ` misses `i` with probability at most `ε`. -/
theorem sabotageComputes_iff_forall_sensitive_miss_le {ι β : Type*} [Finite ι] [DecidableEq ι]
    (μ : RandomizedDecisionTree ι β) (ε : ℝ) (g : (ι → Bool) → Bool) :
    SabotageComputes μ ε g ↔
      ∀ x i, IsSensitive g x i →
        StdSimplex.errorProb (fun t : DecisionTree ι β ↦ i ∈ t.queries x) μ ≤ ε := by
  constructor
  · intro hμ x i hi
    have hprob :
        StdSimplex.errorProb (fun t : DecisionTree ι β ↦ i ∈ t.queries x) μ =
          sabotageFailProb μ x (Function.update x i (!x i)) := by
      rw [StdSimplex.errorProb_eq_sum, sabotageFailProb_eq_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [distinguishes_update_iff]
    rw [hprob]
    cases hgx : g x with
    | false =>
      have hgf : g (Function.update x i (!x i)) = true := by
        have : g (Function.update x i (!x i)) ≠ false := hgx ▸ hi
        exact Bool.eq_true_of_not_eq_false this
      exact hμ x (Function.update x i (!x i)) hgx hgf
    | true =>
      have hgf : g (Function.update x i (!x i)) = false := by
        have : g (Function.update x i (!x i)) ≠ true := hgx ▸ hi
        exact Bool.eq_false_iff.mpr this
      rw [sabotageFailProb_comm]
      exact hμ (Function.update x i (!x i)) x hgf hgx
  · intro hsens w y hw hy
    obtain ⟨u, m, hu, hmne, hmsens⟩ := exists_sensitive_bridge hw hy
    refine le_trans ?_ (hsens u m hmsens)
    rw [sabotageFailProb_eq_sum, StdSimplex.errorProb_eq_sum]
    refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg t)
    by_cases hdist : Distinguishes t w y
    · rw [ite_eq_left hdist]
      split_ifs <;> norm_num
    · rw [ite_eq_right hdist]
      have hnotm : m ∉ t.queries u := by
        have hq : t.queries u = t.queries w := by
          refine t.queries_eq_of_forall_mem_queries fun i hi ↦ ?_
          have hwi : w i = y i := by
            by_contra hne
            exact hdist ⟨i, hi, hne⟩
          exact hu i hwi
        rw [hq]
        intro hm
        exact hdist ⟨m, hm, hmne⟩
      rw [ite_eq_right hnotm]

/-- `RS_ε(g) ≤ r` if and only if there is a randomized decision tree of depth at most `r` querying
every sensitive coordinate of every input with probability at least `1 - ε`. -/
theorem sabotageComplexity_le_iff_exists_sensitive_hit {ι : Type*} [Finite ι] [DecidableEq ι]
    (ε : ℝ≥0) (g : (ι → Bool) → Bool) (r : ℕ) :
    sabotageComplexity ε g ≤ r ↔
      ∃ μ : RandomizedDecisionTree ι Unit, μ.depth ≤ r ∧
        ∀ x i, IsSensitive g x i →
          StdSimplex.errorProb (fun t : DecisionTree ι Unit ↦ i ∈ t.queries x) μ ≤ ε := by
  rw [sabotageComplexity_le_iff]
  refine ⟨fun ⟨μ, hμ, hd⟩ ↦ ⟨μ, hd, (sabotageComputes_iff_forall_sensitive_miss_le μ ε g).mp hμ⟩,
    fun ⟨μ, hd, hsens⟩ ↦ ⟨μ, (sabotageComputes_iff_forall_sensitive_miss_le μ ε g).mpr hsens, hd⟩⟩

/-- Exact repetition bound for sabotage complexity: `RS_{(ε')^k}(g) ≤ k · RS_{ε'}(g)`. -/
theorem sabotageComplexity_pow_le {ι : Type*} [Finite ι] [DecidableEq ι]
    (ε' : ℝ≥0) (k : ℕ) (g : (ι → Bool) → Bool) :
    sabotageComplexity (ε' ^ k) g ≤ k * sabotageComplexity ε' g := by
  obtain ⟨μ, hμ, hd⟩ := exists_sabotageComputes_depth_eq ε' g
  have hrep : SabotageComputes (repeatSeq μ k) ((ε' ^ k : ℝ≥0) : ℝ) g := by
    intro x y hx hy
    rw [sabotageFailProb_repeatSeq, NNReal.coe_pow]
    exact pow_le_pow_left₀ StdSimplex.errorProb_nonneg (hμ x y hx hy) k
  exact (sabotageComplexity_le_depth hrep).trans ((depth_repeatSeq_le μ k).trans (by rw [hd]))

/-- One-sided error reduction for sabotage query complexity: for `0 < ε < ε' < 1`,
`RS_ε(g) ≤ 2 · RS_{ε'}(g) · (log(1 / ε) / log(1 / ε'))`. -/
theorem sabotageComplexity_error_reduction {ι : Type*} [Finite ι] [DecidableEq ι]
    {ε ε' : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hεlt : (ε : ℝ) < (ε' : ℝ)) (hε'1 : (ε' : ℝ) < 1)
    (g : (ι → Bool) → Bool) :
    (sabotageComplexity ε g : ℝ) ≤
      2 * (sabotageComplexity ε' g : ℝ) * (Real.log (1 / (ε : ℝ)) / Real.log (1 / (ε' : ℝ))) := by
  have hε'0 : 0 < (ε' : ℝ) := hε0.trans hεlt
  have hlogε' : 0 < Real.log (1 / (ε' : ℝ)) :=
    Real.log_pos ((one_lt_div hε'0).mpr hε'1)
  have hlog_lt : Real.log (1 / (ε' : ℝ)) < Real.log (1 / (ε : ℝ)) :=
    Real.log_lt_log (div_pos one_pos hε'0) (one_div_lt_one_div_of_lt hε0 hεlt)
  set ratio : ℝ := Real.log (1 / (ε : ℝ)) / Real.log (1 / (ε' : ℝ))
  have hratio_gt_one : 1 < ratio := (one_lt_div hlogε').mpr hlog_lt
  set k : ℕ := Nat.ceil ratio
  have hk_ge : ratio ≤ (k : ℝ) := Nat.le_ceil ratio
  have hk_le : (k : ℝ) ≤ 2 * ratio := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ ratio)
    linarith
  have hpow_le : ((ε' : ℝ) ^ k) ≤ (ε : ℝ) := by
    have hlog_neg : Real.log (ε' : ℝ) = -Real.log (1 / (ε' : ℝ)) := by
      rw [one_div, Real.log_inv, neg_neg]
    have hlog_neg_ε : Real.log (ε : ℝ) = -Real.log (1 / (ε : ℝ)) := by
      rw [one_div, Real.log_inv, neg_neg]
    have h1 : Real.log ((ε' : ℝ) ^ k) ≤ Real.log (ε : ℝ) := by
      rw [Real.log_pow, hlog_neg, hlog_neg_ε]
      have hmul : Real.log (1 / (ε : ℝ)) ≤ (k : ℝ) * Real.log (1 / (ε' : ℝ)) :=
        (div_le_iff₀ hlogε').mp hk_ge
      linarith
    exact (Real.log_le_log_iff (pow_pos hε'0 k) hε0).mp h1
  have hpow_nn : (ε' ^ k : ℝ≥0) ≤ ε := by
    rw [← NNReal.coe_le_coe, NNReal.coe_pow]
    exact hpow_le
  have hstep : sabotageComplexity ε g ≤ k * sabotageComplexity ε' g :=
    (sabotageComplexity_antitone hpow_nn g).trans (sabotageComplexity_pow_le ε' k g)
  calc (sabotageComplexity ε g : ℝ)
      ≤ (k : ℝ) * (sabotageComplexity ε' g : ℝ) := by exact_mod_cast hstep
    _ ≤ (2 * ratio) * (sabotageComplexity ε' g : ℝ) :=
        mul_le_mul_of_nonneg_right hk_le (Nat.cast_nonneg _)
    _ = 2 * (sabotageComplexity ε' g : ℝ) * ratio := by ring

/-- Sensitivity lower bound for sabotage query complexity: `(1 - ε) · s(g) ≤ RS_ε(g)`. -/
theorem one_sub_mul_sensitivity_le_sabotageComplexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ≥0) (g : (ι → Bool) → Bool) :
    (1 - (ε : ℝ)) * (sensitivity g : ℝ) ≤ (sabotageComplexity ε g : ℝ) := by
  obtain ⟨μ, hμ, hd⟩ := exists_sabotageComputes_depth_eq ε g
  have hsens := (sabotageComputes_iff_forall_sensitive_miss_le μ ε g).mp hμ
  obtain ⟨x, -, hx⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (sensitivityAt g)
  rw [sensitivity, hx, sensitivityAt]
  set S := sensitiveCoords g x
  have hhit (i : ι) (hi : i ∈ S) :
      1 - (ε : ℝ) ≤ μ.weights.sum fun t w ↦ w * if i ∈ t.queries x then 1 else 0 := by
    have hmiss := hsens x i (by simpa [S, sensitiveCoords] using hi)
    rw [StdSimplex.errorProb_eq_sum] at hmiss
    have hsum :
        (μ.weights.sum fun t w ↦ w * if i ∈ t.queries x then (1 : ℝ) else 0) +
          (μ.weights.sum fun t w ↦ w * if i ∈ t.queries x then (0 : ℝ) else 1) = 1 := by
      simp only [Finsupp.sum, ← Finset.sum_add_distrib]
      have hpt (t : DecisionTree ι Unit) :
          μ.weights t * (if i ∈ t.queries x then (1 : ℝ) else 0) +
            μ.weights t * (if i ∈ t.queries x then (0 : ℝ) else 1) = μ.weights t := by
        split_ifs <;> ring
      simp_rw [hpt]
      exact μ.total
    linarith
  have htotal :
      (1 - (ε : ℝ)) * (S.card : ℝ) ≤
        μ.weights.sum fun t w ↦ w * ((t.queries x).card : ℝ) := by
    calc (1 - (ε : ℝ)) * (S.card : ℝ)
        = ∑ _i ∈ S, (1 - (ε : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ S, μ.weights.sum fun t w ↦ w * if i ∈ t.queries x then (1 : ℝ) else 0 :=
          Finset.sum_le_sum hhit
      _ = μ.weights.sum fun t w ↦ w * ((S.filter fun i ↦ i ∈ t.queries x).card : ℝ) := by
          simp only [Finsupp.sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      _ ≤ μ.weights.sum fun t w ↦ w * ((t.queries x).card : ℝ) := by
          refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg t)
          exact_mod_cast Finset.card_le_card (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  refine htotal.trans ?_
  rw [← hd]
  exact StdSimplex.sum_mul_le_of_forall_le fun t ht ↦ by
    exact_mod_cast (t.card_queries_le_depth x).trans (RandomizedDecisionTree.depth_le_depth ht)

/-- Concrete sensitivity lower bound: `2 · s(g) ≤ 3 · RS(g)`. -/
theorem two_mul_sensitivity_le_three_mul_sabotageComplexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) :
    2 * sensitivity g ≤ 3 * sabotageComplexityDefault g := by
  have h := one_sub_mul_sensitivity_le_sabotageComplexity (1 / 3 : ℝ≥0) g
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  rw [sabotageComplexityDefault]
  exact_mod_cast (by linarith :
    (2 * sensitivity g : ℝ) ≤ 3 * (sabotageComplexity (1 / 3) g : ℝ))

/-- Any bounded-error randomized decision tree for `g` solves sabotage with doubled error. -/
theorem sabotageComplexity_two_mul_le_randomizedComplexity {ι : Type*} [Finite ι] [DecidableEq ι]
    (ε : ℝ≥0) (g : (ι → Bool) → Bool) :
    sabotageComplexity (2 * ε) g ≤ Cslib.QueryComplexity.randomizedComplexity ε g := by
  obtain ⟨μ, hμ, hd⟩ :=
    Cslib.QueryComplexity.exists_computes_depth_eq_randomizedComplexity (ε := ε) g
  set μ' : RandomizedDecisionTree ι Unit := μ.map fun t ↦ t.map fun _ ↦ ()
  have hdepth : μ'.depth ≤ μ.depth := by
    refine RandomizedDecisionTree.depth_le_iff.mpr fun t ht ↦ ?_
    obtain ⟨s, hs, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    rw [DecisionTree.depth_map]
    exact RandomizedDecisionTree.depth_le_depth hs
  have hsab : SabotageComputes μ' ((2 * ε : ℝ≥0) : ℝ) g := by
    intro x y hx hy
    rw [sabotageFailProb_eq_sum, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    have hpt (t : DecisionTree ι Bool) :
        (if Distinguishes (t.map fun _ ↦ ()) x y then (0 : ℝ) else 1) ≤
          (if t.eval x = g x then 0 else 1) + (if t.eval y = g y then 0 else 1) := by
      by_cases hdist : Distinguishes (t.map fun _ ↦ ()) x y
      · rw [ite_eq_left hdist]
        split_ifs <;> norm_num
      · rw [ite_eq_right hdist]
        have heq : t.eval y = t.eval x := by
          refine t.eval_eq_of_forall_mem_queries fun i hi ↦ ?_
          by_contra hne
          exact hdist ⟨i, by rw [queries_map]; exact hi, Ne.symm hne⟩
        rw [heq, hx, hy]
        cases t.eval x <;> norm_num
    have hsum :
        (μ.weights.sum fun t w ↦
            w * if Distinguishes (t.map fun _ ↦ ()) x y then (0 : ℝ) else 1) ≤
          μ.errorProb g x + μ.errorProb g y := by
      rw [RandomizedDecisionTree.errorProb_eq_sum, RandomizedDecisionTree.errorProb_eq_sum]
      simp only [Finsupp.sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hpt t) (μ.weights_nonneg t)
    have hεx := hμ x
    have hεy := hμ y
    have h2 : ((2 * ε : ℝ≥0) : ℝ) = (ε : ℝ) + (ε : ℝ) := by push_cast; ring
    linarith
  exact (sabotageComplexity_le_depth hsab).trans (hdepth.trans hd.le)

/-- Sabotage query complexity is at most `3` times randomized query complexity: `RS(g) ≤ 3 · R(g)`.
-/
theorem sabotageComplexityDefault_le_three_mul_randomizedComplexity {ι : Type*} [Finite ι]
    [DecidableEq ι] (g : (ι → Bool) → Bool) :
    sabotageComplexityDefault g ≤ 3 * Cslib.QueryComplexity.randomizedComplexity (1 / 3) g := by
  have hle : ((2 / 3 : ℝ≥0) ^ 3) ≤ (1 / 3 : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    norm_num
  have h1 : sabotageComplexityDefault g ≤ 3 * sabotageComplexity (2 / 3) g :=
    (sabotageComplexity_antitone hle g).trans (sabotageComplexity_pow_le (2 / 3) 3 g)
  have h2 := sabotageComplexity_two_mul_le_randomizedComplexity (1 / 3 : ℝ≥0) g
  have h23 : (2 * (1 / 3 : ℝ≥0)) = (2 / 3 : ℝ≥0) := by
    rw [← NNReal.coe_inj]; norm_num
  rw [h23] at h2
  omega

private theorem distinguishes_truncate_of_sabotageCost_le {ι β : Type*} [DecidableEq ι]
    (default : β) :
    ∀ {k : ℕ} {t : DecisionTree ι β} {x y : ι → Bool},
      Distinguishes t x y → sabotageCost t x y ≤ k →
        Distinguishes (truncate default k t) x y
  | 0, .leaf _, _, _, hdist, _ => by
      simp [Distinguishes, DecisionTree.queries] at hdist
  | 0, .node i t₀ t₁, x, y, _, hcost => by
      simp only [sabotageCost] at hcost
      split_ifs at hcost <;> omega
  | k + 1, .leaf _, _, _, hdist, _ => by
      simp [Distinguishes, DecisionTree.queries] at hdist
  | k + 1, .node i t₀ t₁, x, y, hdist, hcost => by
      simp only [truncate, Distinguishes, DecisionTree.queries_node, Finset.mem_insert,
        exists_eq_or_imp]
      by_cases hxi : x i ≠ y i
      · exact Or.inl hxi
      · right
        simp only [sabotageCost, ite_eq_right hxi] at hcost
        simp only [Distinguishes, DecisionTree.queries_node, Finset.mem_insert, exists_eq_or_imp,
          hxi, false_or] at hdist
        cases hx : x i
        · simp only [hx, Bool.cond_false] at hcost hdist ⊢
          exact distinguishes_truncate_of_sabotageCost_le default hdist (by omega)
        · simp only [hx, Bool.cond_true] at hcost hdist ⊢
          exact distinguishes_truncate_of_sabotageCost_le default hdist (by omega)

/-- Markov upper bound from expected sabotage complexity to bounded-error sabotage complexity:
for `ε > 0`, `RS_ε(g) ≤ RS_E(g) / ε`. -/
theorem sabotageComplexity_le_div_expectedSabotageComplexity {ι : Type*} [Finite ι] [DecidableEq ι]
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (g : (ι → Bool) → Bool) :
    (sabotageComplexity ε g : ℝ) ≤ expectedSabotageComplexity g / (ε : ℝ) := by
  refine (le_div_iff₀ hε).mpr (le_expectedSabotageComplexity fun μ c hc0 hμ hc ↦ ?_)
  set k : ℕ := Nat.floor (c / (ε : ℝ))
  have hk_gt : c / (ε : ℝ) < (k + 1 : ℕ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (c / (ε : ℝ))
  have hk_le : (k : ℝ) ≤ c / (ε : ℝ) := Nat.floor_le (div_nonneg hc0 hε.le)
  set μ' : RandomizedDecisionTree ι Unit :=
    μ.map fun t ↦ (truncate false k t).map fun _ ↦ ()
  have hdepth : μ'.depth ≤ k := by
    refine RandomizedDecisionTree.depth_le_iff.mpr fun s hs ↦ ?_
    obtain ⟨t, -, rfl⟩ := StdSimplex.exists_of_mem_support_map hs
    rw [DecisionTree.depth_map]
    exact depth_truncate_le false k t
  have hsab : SabotageComputes μ' (ε : ℝ) g := by
    intro x y hx hy
    have hmarkov : ((k + 1 : ℕ) : ℝ) * sabotageFailProb μ' x y ≤ expectedSabotageCost μ x y := by
      rw [sabotageFailProb_eq_sum, expectedSabotageCost, StdSimplex.weights_map,
        Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hcomp : t.Computes g := RandomizedDecisionTree.computes_zero_iff.mp hμ t ht
      have hdist_t : Distinguishes t x y := by
        by_contra hnot
        simp only [Distinguishes, not_exists, not_and, not_not] at hnot
        have hev := t.eval_eq_of_forall_mem_queries fun i hi ↦ (hnot i hi).symm
        rw [hcomp y, hcomp x, hx, hy] at hev
        exact Bool.noConfusion hev
      by_cases hd' : Distinguishes ((truncate false k t).map fun _ ↦ ()) x y
      · rw [ite_eq_left hd', mul_zero, mul_zero]
        exact mul_nonneg (μ.weights_nonneg t) (Nat.cast_nonneg _)
      · rw [ite_eq_right hd', mul_one]
        have hgt : k + 1 ≤ sabotageCost t x y := by
          by_contra hle
          push Not at hle
          have := distinguishes_truncate_of_sabotageCost_le false (k := k) hdist_t (by omega)
          apply hd'
          simpa only [Distinguishes, queries_map] using this
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ (sabotageCost t x y : ℝ) := by exact_mod_cast hgt
        nlinarith [μ.weights_nonneg t]
    have hbound := hmarkov.trans (hc x y hx hy)
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hclt : c < ((k + 1 : ℕ) : ℝ) * (ε : ℝ) := (div_lt_iff₀ hε).mp hk_gt
    nlinarith
  have hle_k : (sabotageComplexity ε g : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (sabotageComplexity_le_depth hsab).trans hdepth
  exact (le_div_iff₀ hε).mp (hle_k.trans hk_le)

private theorem sabotageCost_bind_const {ι β γ : Type*} [DecidableEq ι] (t₁ : DecisionTree ι β)
    (t₂ : DecisionTree ι γ) (x y : ι → Bool) :
    sabotageCost (t₁.bind fun _ ↦ t₂) x y =
      sabotageCost t₁ x y + if Distinguishes t₁ x y then 0 else sabotageCost t₂ x y := by
  induction t₁ with
  | leaf b =>
    simp [DecisionTree.bind, sabotageCost, Distinguishes, DecisionTree.queries]
  | node i l r ihl ihr =>
    by_cases hxi : x i ≠ y i
    · simp [DecisionTree.node_bind, sabotageCost, Distinguishes, DecisionTree.queries_node, hxi]
    · have hxi' : x i = y i := not_ne_iff.mp hxi
      have hdist : Distinguishes (.node i l r) x y ↔ Distinguishes (cond (x i) r l) x y := by
        cases hx : x i <;> simp [Distinguishes, DecisionTree.queries_node, hxi'.symm, hx]
      simp only [DecisionTree.node_bind, sabotageCost, hxi, ↓reduceIte, hdist]
      cases x i
      · simp only [Bool.cond_false, ihl]; omega
      · simp only [Bool.cond_true, ihr]; omega

private noncomputable def repeatSeqThen {ι : Type*} (μ : RandomizedDecisionTree ι Unit)
    (t_end : DecisionTree ι Bool) : ℕ → RandomizedDecisionTree ι Bool
  | 0 => StdSimplex.single t_end
  | k + 1 => (simplexProd μ (repeatSeqThen μ t_end k)).map fun p ↦ p.1.bind fun _ ↦ p.2

private theorem computes_zero_repeatSeqThen {ι : Type*} (μ : RandomizedDecisionTree ι Unit)
    {t_end : DecisionTree ι Bool} {g : (ι → Bool) → Bool} (ht : t_end.Computes g) :
    ∀ k : ℕ, (repeatSeqThen μ t_end k).Computes 0 g
  | 0 => RandomizedDecisionTree.computes_single ht le_rfl
  | k + 1 => by
    refine RandomizedDecisionTree.computes_zero_iff.mpr fun t hmem ↦ ?_
    obtain ⟨⟨t₁, t₂⟩, hprod, rfl⟩ := StdSimplex.exists_of_mem_support_map hmem
    have ht₂ :=
      RandomizedDecisionTree.computes_zero_iff.mp (computes_zero_repeatSeqThen μ ht k) t₂
        (mem_support_simplexProd hprod).2
    intro x
    rw [DecisionTree.eval_bind]
    exact ht₂ x

private theorem expectedSabotageCost_repeatSeqThen_succ {ι : Type*} [DecidableEq ι]
    (μ : RandomizedDecisionTree ι Unit) (t_end : DecisionTree ι Bool) (k : ℕ)
    (x y : ι → Bool) :
    expectedSabotageCost (repeatSeqThen μ t_end (k + 1)) x y =
      expectedSabotageCost μ x y +
        sabotageFailProb μ x y * expectedSabotageCost (repeatSeqThen μ t_end k) x y := by
  rw [expectedSabotageCost, repeatSeqThen, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    sum_simplexProd]
  have hinner (t₁ : DecisionTree ι Unit) (w₁ : ℝ) :
      ((repeatSeqThen μ t_end k).weights.sum fun t₂ w₂ ↦
        w₁ * w₂ * (sabotageCost (t₁.bind fun _ ↦ t₂) x y : ℝ)) =
      w₁ * (sabotageCost t₁ x y : ℝ) +
        (w₁ * if Distinguishes t₁ x y then (0 : ℝ) else 1) *
          expectedSabotageCost (repeatSeqThen μ t_end k) x y := by
    have hpt (t₂ : DecisionTree ι Bool) (w₂ : ℝ) :
        w₁ * w₂ * (sabotageCost (t₁.bind fun _ ↦ t₂) x y : ℝ) =
          w₂ * (w₁ * (sabotageCost t₁ x y : ℝ)) +
            (w₁ * if Distinguishes t₁ x y then (0 : ℝ) else 1) *
              (w₂ * (sabotageCost t₂ x y : ℝ)) := by
      rw [sabotageCost_bind_const, Nat.cast_add]
      by_cases hdist : Distinguishes t₁ x y
      · simp [hdist]; ring
      · simp [hdist]; ring
    simp only [Finsupp.sum, hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have htot : ∑ t₂ ∈ (repeatSeqThen μ t_end k).weights.support,
        (repeatSeqThen μ t_end k).weights t₂ = 1 := (repeatSeqThen μ t_end k).total
    rw [htot, one_mul]
    rfl
  simp_rw [hinner]
  rw [Finsupp.sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    expectedSabotageCost, sabotageFailProb_eq_sum]
  rfl

private theorem expectedSabotageCost_repeatSeqThen_le {ι : Type*} [DecidableEq ι]
    (μ : RandomizedDecisionTree ι Unit) (t_end : DecisionTree ι Bool) (x y : ι → Bool)
    {c e : ℝ} (hc : expectedSabotageCost μ x y ≤ c) (he : sabotageFailProb μ x y ≤ e)
    (he0 : 0 ≤ e) (he1 : e < 1) :
    ∀ k : ℕ, expectedSabotageCost (repeatSeqThen μ t_end k) x y ≤
      c / (1 - e) + e ^ k * (t_end.depth : ℝ)
  | 0 => by
    rw [repeatSeqThen, expectedSabotageCost, StdSimplex.weights_single,
      Finsupp.sum_single_index (zero_mul _), one_mul, pow_zero, one_mul]
    have hc0 : 0 ≤ c := (expectedSabotageCost_nonneg μ x y).trans hc
    have hdiv : 0 ≤ c / (1 - e) := div_nonneg hc0 (sub_nonneg.mpr he1.le)
    have hle : (sabotageCost t_end x y : ℝ) ≤ (t_end.depth : ℝ) := by
      exact_mod_cast (sabotageCost_le_cost t_end x y).trans (t_end.cost_le_depth x)
    linarith
  | k + 1 => by
    rw [expectedSabotageCost_repeatSeqThen_succ]
    have ih := expectedSabotageCost_repeatSeqThen_le μ t_end x y hc he he0 he1 k
    have hnn := expectedSabotageCost_nonneg (repeatSeqThen μ t_end k) x y
    have hstep :
        expectedSabotageCost μ x y +
          sabotageFailProb μ x y * expectedSabotageCost (repeatSeqThen μ t_end k) x y ≤
          c + e * (c / (1 - e) + e ^ k * (t_end.depth : ℝ)) := by
      have h1 : sabotageFailProb μ x y * expectedSabotageCost (repeatSeqThen μ t_end k) x y ≤
          e * expectedSabotageCost (repeatSeqThen μ t_end k) x y :=
        mul_le_mul_of_nonneg_right he hnn
      have h2 : e * expectedSabotageCost (repeatSeqThen μ t_end k) x y ≤
          e * (c / (1 - e) + e ^ k * (t_end.depth : ℝ)) :=
        mul_le_mul_of_nonneg_left ih he0
      linarith
    refine hstep.trans_eq ?_
    have h1e : 1 - e ≠ 0 := (sub_pos.mpr he1).ne'
    rw [pow_succ']
    field_simp [h1e]
    ring

/-- Converse bound between expected and bounded-error sabotage complexity:
for `ε < 1`, `(1 - ε) · RS_E(g) ≤ RS_ε(g)`. -/
theorem one_sub_mul_expectedSabotageComplexity_le_sabotageComplexity {ι : Type*} [Finite ι]
    [DecidableEq ι] {ε : ℝ≥0} (hε1 : (ε : ℝ) < 1) (g : (ι → Bool) → Bool) :
    (1 - (ε : ℝ)) * expectedSabotageComplexity g ≤ (sabotageComplexity ε g : ℝ) := by
  obtain ⟨μ, hμ, hd⟩ := exists_sabotageComputes_depth_eq ε g
  obtain ⟨t_end, ht_end, -⟩ := DecisionTree.exists_computes_depth_eq_complexity g
  have h1e : 0 < 1 - (ε : ℝ) := sub_pos.mpr hε1
  have hle_all (k : ℕ) :
      expectedSabotageComplexity g ≤
        (sabotageComplexity ε g : ℝ) / (1 - (ε : ℝ)) + (ε : ℝ) ^ k * (t_end.depth : ℝ) := by
    refine expectedSabotageComplexity_le
      (add_nonneg (div_nonneg (Nat.cast_nonneg _) h1e.le)
        (mul_nonneg (pow_nonneg ε.coe_nonneg k) (Nat.cast_nonneg _)))
      (computes_zero_repeatSeqThen μ ht_end k) ?_
    intro x y hx hy
    have hcost : expectedSabotageCost μ x y ≤ (sabotageComplexity ε g : ℝ) := by
      rw [← hd]
      exact StdSimplex.sum_mul_le_of_forall_le fun t ht ↦ by
        exact_mod_cast (sabotageCost_le_cost t x y).trans
          ((t.cost_le_depth x).trans (RandomizedDecisionTree.depth_le_depth ht))
    exact expectedSabotageCost_repeatSeqThen_le μ t_end x y hcost (hμ x y hx hy)
      ε.coe_nonneg hε1 k
  have hle_div : expectedSabotageComplexity g ≤ (sabotageComplexity ε g : ℝ) / (1 - (ε : ℝ)) := by
    by_contra hgt
    push Not at hgt
    set gap := expectedSabotageComplexity g - (sabotageComplexity ε g : ℝ) / (1 - (ε : ℝ))
    have hgap : 0 < gap := sub_pos.mpr hgt
    have htend : Filter.Tendsto (fun k : ℕ ↦ (ε : ℝ) ^ k * (t_end.depth : ℝ))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ε.coe_nonneg hε1).mul_const
        (t_end.depth : ℝ)
    have hev := (Metric.tendsto_atTop.mp htend) gap hgap
    obtain ⟨k, hk⟩ := hev
    have hdist := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (pow_nonneg ε.coe_nonneg k) (Nat.cast_nonneg _))] at hdist
    have := hle_all k
    linarith
  linarith [(le_div_iff₀ h1e).mp hle_div]

/-- Concrete equivalence for `ε = 1 / 3`: `2 · RS_E(g) ≤ 3 · RS(g)`. -/
theorem two_mul_expectedSabotageComplexity_le_three_mul_sabotageComplexity {ι : Type*} [Finite ι]
    [DecidableEq ι] (g : (ι → Bool) → Bool) :
    2 * expectedSabotageComplexity g ≤ 3 * (sabotageComplexityDefault g : ℝ) := by
  have h := one_sub_mul_expectedSabotageComplexity_le_sabotageComplexity
    (ε := (1 / 3 : ℝ≥0)) (by norm_num) g
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  rw [sabotageComplexityDefault]
  linarith

end CslibFrontier.QueryComplexity
