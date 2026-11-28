/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sherali-Adams LP Hierarchy for MAX k-CSP_q

Formalizes finite local probability distributions over `S → ZMod q`, `MAX k-CSP_q(f)` instances,
the Basic LP and level-`t` Sherali-Adams LP relaxations, the relaxation hierarchy inequality
`OPT ≤ SA_{t₂} ≤ SA_{t₁} ≤ BLP`, hypergraph-to-incidence-graph local sparsity transfer, and
consistent conditional tree propagation of local hyperedge distributions.

## Main definitions

* `CslibFrontier.LocalDist`, `CslibFrontier.LocalDist.marginal`,
  `CslibFrontier.LocalDist.prodDisjoint`: local distributions on finite variable subsets,
  marginals, and disjoint independent products.
* `CslibFrontier.CSPConstraint`, `CslibFrontier.CSPInstance`, `CslibFrontier.satFraction`,
  `CslibFrontier.optVal`: `MAX k-CSP_q` instances and integral optimum value.
* `CslibFrontier.BasicLPSolution`, `CslibFrontier.basicLPVal`, `CslibFrontier.basicLPOpt`:
  Basic LP relaxation and optimal value.
* `CslibFrontier.SheraliAdamsSolution`, `CslibFrontier.saVal`, `CslibFrontier.saOpt`:
  level-`t` Sherali-Adams hierarchy and optimal value.
* `CslibFrontier.UniformHypergraph`, `CslibFrontier.UniformHypergraph.IsLocallySparse`,
  `CslibFrontier.UniformHypergraph.incidenceGraph`: `k`-uniform hypergraphs, local sparsity,
  and bipartite incidence graphs.
* `CslibFrontier.HyperedgeTree`, `CslibFrontier.treePropagateDist`: inductive hyperedge trees
  and conditionally glued joint distributions.

## Main results

* `CslibFrontier.optVal_le_saOpt`, `CslibFrontier.saOpt_antitone`,
  `CslibFrontier.saOpt_le_basicLPOpt`: relaxation chain `OPT ≤ SA_{t₂} ≤ SA_{t₁} ≤ BLP`.
* `CslibFrontier.sparsity_variable_constraint`: transfer of `(τ, η)`-local sparsity from a
  `k`-uniform hypergraph to its bipartite variable-constraint incidence graph.
* `CslibFrontier.tree_propagation`, `CslibFrontier.tree_propagation_subtree`: marginal
  consistency of conditional tree propagation across all hyperedges and subtrees.
-/

public section

namespace CslibFrontier

open Finset
open scoped BigOperators

/-! ### Local Probability Distributions and Marginals -/

section LocalDistributions

/-- Restriction of a local assignment `α : S → ZMod q` along `hTS : T ⊆ S`. -/
def restrictAssign {V : Type*} {T S : Finset V} (hTS : T ⊆ S) {q : ℕ}
    (α : S → ZMod q) : T → ZMod q :=
  fun x ↦ α ⟨x.1, hTS x.2⟩

/-- Pointwise evaluation formula for `restrictAssign`. -/
theorem restrictAssign_apply {V : Type*} {T S : Finset V} (hTS : T ⊆ S) {q : ℕ}
    (α : S → ZMod q) (x : T) :
    restrictAssign hTS α x = α ⟨x.1, hTS x.2⟩ := by
  simp [restrictAssign]

/-- A probability distribution over assignments `S → ZMod q` on a finite variable subset `S`. -/
@[ext]
structure LocalDist {V : Type*} [DecidableEq V] (S : Finset V) (q : ℕ) [NeZero q] where
  /-- Probability mass function on `S → ZMod q`. -/
  pmf : (S → ZMod q) → ℝ
  /-- Every probability weight is nonnegative. -/
  nonneg : ∀ α, 0 ≤ pmf α
  /-- Total probability mass equals `1`. -/
  sum_eq_one : ∑ α : S → ZMod q, pmf α = 1

/-- Marginalization of a distribution `μ` on `S` to a subset `T ⊆ S`. -/
noncomputable def LocalDist.marginal {V : Type*} [DecidableEq V] {T S : Finset V}
    {q : ℕ} [NeZero q] (hTS : T ⊆ S) (μ : LocalDist S q) : LocalDist T q where
  pmf β := by
    classical
    exact ∑ α : S → ZMod q, if restrictAssign hTS α = β then μ.pmf α else 0
  nonneg β := by
    classical
    refine Finset.sum_nonneg fun α _ ↦ ?_
    split_ifs
    · exact μ.nonneg α
    · exact le_rfl
  sum_eq_one := by
    classical
    rw [Finset.sum_comm]
    have hinner : ∀ α : S → ZMod q,
        (∑ β : T → ZMod q, if restrictAssign hTS α = β then μ.pmf α else 0) = μ.pmf α :=
      fun α ↦ by simp
    simp only [hinner, μ.sum_eq_one]

/-- PMF evaluation formula for `LocalDist.marginal`. -/
theorem LocalDist.marginal_pmf {V : Type*} [DecidableEq V] {T S : Finset V}
    {q : ℕ} [NeZero q] (hTS : T ⊆ S) (μ : LocalDist S q) (β : T → ZMod q) :
    (μ.marginal hTS).pmf β =
      by classical
      exact ∑ α : S → ZMod q, if restrictAssign hTS α = β then μ.pmf α else 0 := by
  simp [LocalDist.marginal]

/-- Marginalizing onto the same set is the identity. -/
theorem LocalDist.marginal_self {V : Type*} [DecidableEq V] {S : Finset V} {q : ℕ} [NeZero q]
    (μ : LocalDist S q) :
    μ.marginal (Finset.Subset.refl S) = μ := by
  classical
  have hres : ∀ γ : S → ZMod q, restrictAssign (Finset.Subset.refl S) γ = γ :=
    fun _ ↦ funext fun _ ↦ rfl
  ext β
  simp only [LocalDist.marginal, hres]
  rw [Finset.sum_eq_single β]
  · simp
  · intro α _ hα
    simp [hα]
  · simp

/-- Transitivity of marginalization: `(μ|_{T})|_R = μ|_R` for `R ⊆ T ⊆ S`. -/
theorem LocalDist.marginal_trans {V : Type*} [DecidableEq V] {R T S : Finset V} {q : ℕ} [NeZero q]
    (hRT : R ⊆ T) (hTS : T ⊆ S) (μ : LocalDist S q) :
    (μ.marginal hTS).marginal hRT = μ.marginal (hRT.trans hTS) := by
  classical
  ext δ
  simp only [LocalDist.marginal]
  have hpush : ∀ γ : T → ZMod q,
      (if restrictAssign hRT γ = δ then
        ∑ α : S → ZMod q, if restrictAssign hTS α = γ then μ.pmf α else 0
       else 0) =
      ∑ α : S → ZMod q,
        if restrictAssign hRT γ = δ then (if restrictAssign hTS α = γ then μ.pmf α else 0)
        else 0 := fun γ ↦ by
    split_ifs <;> simp
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single (restrictAssign hTS α)]
  · simp only [↓reduceIte]
    have heq : restrictAssign hRT (restrictAssign hTS α) = restrictAssign (hRT.trans hTS) α := rfl
    rw [heq]
  · intro γ _ hγ
    simp [Ne.symm hγ]
  · simp

/-- Point-mass (deterministic) distribution induced by a global assignment `σ : V → ZMod q`. -/
noncomputable def LocalDist.pointMass {V : Type*} [DecidableEq V] (S : Finset V)
    {q : ℕ} [NeZero q] (σ : V → ZMod q) : LocalDist S q where
  pmf α := by
    classical
    exact if α = (fun x : S ↦ σ x.1) then 1 else 0
  nonneg α := by classical split_ifs <;> norm_num
  sum_eq_one := by classical simp

/-- Point-mass distributions marginalize to point-mass distributions. -/
theorem LocalDist.pointMass_marginal {V : Type*} [DecidableEq V] {T S : Finset V}
    {q : ℕ} [NeZero q] (hTS : T ⊆ S) (σ : V → ZMod q) :
    (LocalDist.pointMass S σ).marginal hTS = LocalDist.pointMass T σ := by
  classical
  ext β
  simp only [LocalDist.marginal, LocalDist.pointMass]
  rw [Finset.sum_eq_single (fun x : S ↦ σ x.1)]
  · simp only [↓reduceIte]
    have hres : restrictAssign hTS (fun x : S ↦ σ x.1) = (fun x : T ↦ σ x.1) := rfl
    rw [hres]
    by_cases h : (fun x : T ↦ σ x.1) = β
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro α _ hα
    simp [hα]
  · simp

/-- A point with zero marginal mass has zero mass in `μ`. -/
theorem LocalDist.pmf_eq_zero_of_marginal_eq_zero {V : Type*} [DecidableEq V] {T S : Finset V}
    {q : ℕ} [NeZero q] (hTS : T ⊆ S) (μ : LocalDist S q) {α : S → ZMod q}
    (h0 : (μ.marginal hTS).pmf (restrictAssign hTS α) = 0) :
    μ.pmf α = 0 := by
  classical
  have hle : μ.pmf α ≤ (μ.marginal hTS).pmf (restrictAssign hTS α) := by
    simp only [LocalDist.marginal]
    have hmem : α ∈ (Finset.univ : Finset (S → ZMod q)) := Finset.mem_univ α
    have hsingle := Finset.single_le_sum
      (f := fun α' : S → ZMod q ↦ if restrictAssign hTS α' = restrictAssign hTS α then μ.pmf α'
        else 0)
      (fun α' _ ↦ by
        split_ifs
        · exact μ.nonneg α'
        · exact le_rfl) hmem
    simpa using hsingle
  linarith [μ.nonneg α]

/-- Independent product distribution `μ₀ × μ₁` on disjoint sets `U₀` and `U₁`. -/
noncomputable def LocalDist.prodDisjoint {V : Type*} [DecidableEq V] {U₀ U₁ : Finset V}
    {q : ℕ} [NeZero q] (hdisj : Disjoint U₀ U₁)
    (μ₀ : LocalDist U₀ q) (μ₁ : LocalDist U₁ q) : LocalDist (U₀ ∪ U₁) q where
  pmf α := μ₀.pmf (restrictAssign Finset.subset_union_left α) *
    μ₁.pmf (restrictAssign Finset.subset_union_right α)
  nonneg α := mul_nonneg (μ₀.nonneg _) (μ₁.nonneg _)
  sum_eq_one := by
    let e : (↥(U₀ ∪ U₁) → ZMod q) ≃ (U₀ → ZMod q) × (U₁ → ZMod q) :=
      { toFun := fun α ↦ (restrictAssign Finset.subset_union_left α,
          restrictAssign Finset.subset_union_right α)
        invFun := fun p x ↦ if hx : x.1 ∈ U₀ then p.1 ⟨x.1, hx⟩
          else p.2 ⟨x.1, (Finset.mem_union.1 x.2).resolve_left hx⟩
        left_inv := fun α ↦ by
          funext x
          by_cases hx : x.1 ∈ U₀
          · simp [hx, restrictAssign]
          · simp [hx, restrictAssign]
        right_inv := fun ⟨α₀, α₁⟩ ↦ by
          ext x
          · simp [x.2, restrictAssign]
          · have hx : x.1 ∉ U₀ := Finset.disjoint_right.1 hdisj x.2
            simp [hx, restrictAssign] }
    refine (Fintype.sum_equiv e _ (fun p ↦ μ₀.pmf p.1 * μ₁.pmf p.2) (fun _ ↦ rfl)).trans ?_
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, μ₁.sum_eq_one, mul_one, μ₀.sum_eq_one]

/-- Marginalizing a disjoint product `μ₀ × μ₁` to `T ⊆ U₀ ∪ U₁` gives the product of marginals
`(μ₀|_{T ∩ U₀}) × (μ₁|_{T ∩ U₁})`. -/
theorem LocalDist.prodDisjoint_marginal {V : Type*} [DecidableEq V] {U₀ U₁ T : Finset V}
    {q : ℕ} [NeZero q] (hdisj : Disjoint U₀ U₁) (hT : T ⊆ U₀ ∪ U₁)
    (μ₀ : LocalDist U₀ q) (μ₁ : LocalDist U₁ q) (β : T → ZMod q) :
    ((μ₀.prodDisjoint hdisj μ₁).marginal hT).pmf β =
      (μ₀.marginal Finset.inter_subset_right).pmf
        (fun x : ↥(T ∩ U₀) ↦ β ⟨x.1, (Finset.mem_inter.1 x.2).1⟩) *
      (μ₁.marginal Finset.inter_subset_right).pmf
        (fun x : ↥(T ∩ U₁) ↦ β ⟨x.1, (Finset.mem_inter.1 x.2).1⟩) := by
  classical
  let e : (↥(U₀ ∪ U₁) → ZMod q) ≃ (U₀ → ZMod q) × (U₁ → ZMod q) :=
    { toFun := fun α ↦ (restrictAssign Finset.subset_union_left α,
        restrictAssign Finset.subset_union_right α)
      invFun := fun p x ↦ if hx : x.1 ∈ U₀ then p.1 ⟨x.1, hx⟩
        else p.2 ⟨x.1, (Finset.mem_union.1 x.2).resolve_left hx⟩
      left_inv := fun α ↦ by
        funext x
        by_cases hx : x.1 ∈ U₀ <;> simp [hx, restrictAssign]
      right_inv := fun ⟨α₀, α₁⟩ ↦ by
        ext x
        · simp [x.2, restrictAssign]
        · have hx : x.1 ∉ U₀ := Finset.disjoint_right.1 hdisj x.2
          simp [hx, restrictAssign] }
  let β₀ : ↥(T ∩ U₀) → ZMod q := fun x ↦ β ⟨x.1, (Finset.mem_inter.1 x.2).1⟩
  let β₁ : ↥(T ∩ U₁) → ZMod q := fun x ↦ β ⟨x.1, (Finset.mem_inter.1 x.2).1⟩
  have hiff : ∀ α : ↥(U₀ ∪ U₁) → ZMod q,
      restrictAssign hT α = β ↔
        restrictAssign Finset.inter_subset_right (e α).1 = β₀ ∧
        restrictAssign Finset.inter_subset_right (e α).2 = β₁ := by
    intro α
    constructor
    · intro h
      refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩
      · simpa [e, restrictAssign, β₀] using congrFun h ⟨x.1, (Finset.mem_inter.1 x.2).1⟩
      · simpa [e, restrictAssign, β₁] using congrFun h ⟨x.1, (Finset.mem_inter.1 x.2).1⟩
    · rintro ⟨h0, h1⟩
      funext x
      rcases Finset.mem_union.1 (hT x.2) with hx0 | hx1
      · simpa [e, restrictAssign, β₀] using congrFun h0 ⟨x.1, Finset.mem_inter.2 ⟨x.2, hx0⟩⟩
      · simpa [e, restrictAssign, β₁] using congrFun h1 ⟨x.1, Finset.mem_inter.2 ⟨x.2, hx1⟩⟩
  simp only [LocalDist.marginal, LocalDist.prodDisjoint]
  refine (Fintype.sum_equiv e _
    (fun p ↦ (if restrictAssign Finset.inter_subset_right p.1 = β₀ then μ₀.pmf p.1 else 0) *
      (if restrictAssign Finset.inter_subset_right p.2 = β₁ then μ₁.pmf p.2 else 0))
    (fun α ↦ by
      simp only [hiff α]
      split_ifs <;> simp_all [e])).trans ?_
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rfl

end LocalDistributions

/-! ### MAX k-CSP_q, Basic LP, and Level-t Sherali-Adams Hierarchy -/

section CSPAndHierarchies

/-- A single `k`-ary constraint with `k` distinct variables and modular shift `offset`. -/
structure CSPConstraint (V : Type*) (k q : ℕ) [NeZero q] where
  /-- Ordered tuple of `k` variables appearing in the constraint. -/
  vars : Fin k → V
  /-- The `k` variables in a constraint are distinct. -/
  vars_injective : Function.Injective vars
  /-- Shift vector `b_C ∈ (ZMod q)^k` added before evaluating the predicate. -/
  offset : Fin k → ZMod q

/-- The finite variable scope `S_C ⊆ V` of a constraint `c`. -/
def CSPConstraint.scope {V : Type*} [DecidableEq V] {k q : ℕ} [NeZero q]
    (c : CSPConstraint V k q) : Finset V :=
  Finset.univ.image c.vars

/-- Membership characterization for `CSPConstraint.scope`. -/
theorem CSPConstraint.mem_scope_iff {V : Type*} [DecidableEq V] {k q : ℕ} [NeZero q]
    (c : CSPConstraint V k q) (v : V) :
    v ∈ c.scope ↔ ∃ j : Fin k, c.vars j = v := by
  simp [CSPConstraint.scope]

/-- Every constraint variable belongs to its scope. -/
theorem CSPConstraint.vars_mem_scope {V : Type*} [DecidableEq V] {k q : ℕ} [NeZero q]
    (c : CSPConstraint V k q) (j : Fin k) :
    c.vars j ∈ c.scope :=
  (c.mem_scope_iff _).2 ⟨j, rfl⟩

/-- Every constraint scope has exact cardinality `k`. -/
theorem CSPConstraint.card_scope {V : Type*} [DecidableEq V] {k q : ℕ} [NeZero q]
    (c : CSPConstraint V k q) :
    #c.scope = k := by
  rw [CSPConstraint.scope, Finset.card_image_of_injective _ c.vars_injective, Finset.card_fin]

/-- A `MAX k-CSP_q(f)` instance over variable type `V`. -/
structure CSPInstance (V : Type*) (k q : ℕ) [NeZero q] where
  /-- Fixed `k`-ary Boolean predicate `f : (ZMod q)^k → Bool`. -/
  pred : (Fin k → ZMod q) → Bool
  /-- Number of constraints `m`. -/
  numConstraints : ℕ
  /-- The indexed family of `m` constraints. -/
  constraints : Fin numConstraints → CSPConstraint V k q

/-- Fraction of constraints satisfied by a global assignment `σ : V → ZMod q`. -/
noncomputable def satFraction {V : Type*} {k q : ℕ} [NeZero q]
    (inst : CSPInstance V k q) (σ : V → ZMod q) : ℝ :=
  if inst.numConstraints = 0 then 0
  else (∑ c : Fin inst.numConstraints,
    if inst.pred (fun j ↦ σ ((inst.constraints c).vars j) + (inst.constraints c).offset j) then
      (1 : ℝ) else 0) / (inst.numConstraints : ℝ)

/-- Integral optimum `OPT(Φ) = sup_σ satFraction Φ σ`. -/
noncomputable def optVal {V : Type*} {k q : ℕ} [NeZero q]
    (inst : CSPInstance V k q) : ℝ :=
  sSup { r : ℝ | ∃ σ : V → ZMod q, r = satFraction inst σ }

/-- Evaluation formula for `satFraction`. -/
theorem satFraction_eq {V : Type*} {k q : ℕ} [NeZero q]
    (inst : CSPInstance V k q) (σ : V → ZMod q) :
    satFraction inst σ =
      if inst.numConstraints = 0 then 0
      else (∑ c : Fin inst.numConstraints,
        if inst.pred (fun j ↦ σ ((inst.constraints c).vars j) + (inst.constraints c).offset j) then
          (1 : ℝ) else 0) / (inst.numConstraints : ℝ) := by
  simp [satFraction]

/-- Every global assignment achieves satisfaction fraction at most `optVal inst`. -/
theorem satFraction_le_optVal {V : Type*} {k q : ℕ} [NeZero q]
    (inst : CSPInstance V k q) (σ : V → ZMod q) :
    satFraction inst σ ≤ optVal inst := by
  have hbdd : BddAbove { r : ℝ | ∃ τ : V → ZMod q, r = satFraction inst τ } := by
    refine ⟨1, ?_⟩
    rintro _ ⟨τ, rfl⟩
    unfold satFraction
    split_ifs with hm
    · norm_num
    · rw [div_le_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hm))]
      calc ∑ c : Fin inst.numConstraints,
            (if inst.pred (fun j ↦ τ ((inst.constraints c).vars j) +
              (inst.constraints c).offset j) then (1 : ℝ) else 0)
          ≤ ∑ _c : Fin inst.numConstraints, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = (inst.numConstraints : ℝ) := by simp
  exact le_csSup hbdd ⟨σ, rfl⟩

/-- Expected predicate satisfaction under a local distribution `μ` on `c.scope`. -/
noncomputable def constraintExpectedSat {V : Type*} [DecidableEq V] {k q : ℕ} [NeZero q]
    (pred : (Fin k → ZMod q) → Bool) (c : CSPConstraint V k q) (μ : LocalDist c.scope q) : ℝ :=
  ∑ α : c.scope → ZMod q,
    μ.pmf α * (if pred (fun j ↦ α ⟨c.vars j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ +
      c.offset j) then 1 else 0)

/-- Evaluation formula for `constraintExpectedSat`. -/
theorem constraintExpectedSat_eq {V : Type*} [DecidableEq V] {k q : ℕ} [NeZero q]
    (pred : (Fin k → ZMod q) → Bool) (c : CSPConstraint V k q) (μ : LocalDist c.scope q) :
    constraintExpectedSat pred c μ =
      ∑ α : c.scope → ZMod q,
        μ.pmf α * (if pred (fun j ↦ α ⟨c.vars j, c.vars_mem_scope j⟩ + c.offset j) then
          1 else 0) := by
  simp [constraintExpectedSat]

/-- A feasible Basic LP solution for a `MAX k-CSP_q` instance. -/
structure BasicLPSolution {V : Type*} [DecidableEq V] {k q : ℕ} [NeZero q]
    (inst : CSPInstance V k q) where
  /-- Singleton variable distributions `μ_v` on `{v}`. -/
  varDist : ∀ v : V, LocalDist {v} q
  /-- Constraint-scope distributions `μ_{S_C}` on `S_C`. -/
  constraintDist : ∀ c : Fin inst.numConstraints, LocalDist (inst.constraints c).scope q
  /-- Pairwise consistency `μ_{S_C | {v}} = μ_v` for every `v ∈ S_C`. -/
  consistent : ∀ (c : Fin inst.numConstraints) (v : V)
    (hv : v ∈ (inst.constraints c).scope),
    (constraintDist c).marginal (Finset.singleton_subset_iff.2 hv) = varDist v

/-- Objective value of a Basic LP solution. -/
noncomputable def basicLPVal {V : Type*} [DecidableEq V] {k q : ℕ} [NeZero q]
    (inst : CSPInstance V k q) (sol : BasicLPSolution inst) : ℝ :=
  if inst.numConstraints = 0 then 0
  else (∑ c : Fin inst.numConstraints,
    constraintExpectedSat inst.pred (inst.constraints c) (sol.constraintDist c)) /
      (inst.numConstraints : ℝ)

/-- Evaluation formula for `basicLPVal`. -/
theorem basicLPVal_eq {V : Type*} [DecidableEq V] {k q : ℕ} [NeZero q]
    (inst : CSPInstance V k q) (sol : BasicLPSolution inst) :
    basicLPVal inst sol =
      if inst.numConstraints = 0 then 0
      else (∑ c : Fin inst.numConstraints,
        constraintExpectedSat inst.pred (inst.constraints c) (sol.constraintDist c)) /
          (inst.numConstraints : ℝ) := by
  simp [basicLPVal]

/-- Optimal value `BLP(Φ)` of the Basic LP relaxation. -/
noncomputable def basicLPOpt {V : Type*} [DecidableEq V] {k q : ℕ} [NeZero q]
    (inst : CSPInstance V k q) : ℝ :=
  sSup { r : ℝ | ∃ sol : BasicLPSolution inst, r = basicLPVal inst sol }

/-- A feasible level-`t` Sherali-Adams LP solution: a family of local distributions
`{μ_S}_{|S| ≤ t}` satisfying marginal consistency on all subsets. -/
structure SheraliAdamsSolution (V : Type*) [DecidableEq V] (q t : ℕ) [NeZero q] where
  /-- Local distribution on every variable subset `S` of size at most `t`. -/
  dist : ∀ (S : Finset V), #S ≤ t → LocalDist S q
  /-- Marginal consistency `μ_{S | T} = μ_T` for all `T ⊆ S` with `|S| ≤ t`. -/
  consistent : ∀ (T S : Finset V) (hS : #S ≤ t) (hTS : T ⊆ S),
    (dist S hS).marginal hTS = dist T ((Finset.card_le_card hTS).trans hS)

/-- Objective value of a level-`t` Sherali-Adams solution (for `k ≤ t`). -/
noncomputable def saVal {V : Type*} [DecidableEq V] {k q t : ℕ} [NeZero q] (hkt : k ≤ t)
    (inst : CSPInstance V k q) (sol : SheraliAdamsSolution V q t) : ℝ :=
  if inst.numConstraints = 0 then 0
  else (∑ c : Fin inst.numConstraints,
    constraintExpectedSat inst.pred (inst.constraints c)
      (sol.dist (inst.constraints c).scope
        (by rw [(inst.constraints c).card_scope]; exact hkt))) /
      (inst.numConstraints : ℝ)

/-- Evaluation formula for `saVal`. -/
theorem saVal_eq {V : Type*} [DecidableEq V] {k q t : ℕ} [NeZero q] (hkt : k ≤ t)
    (inst : CSPInstance V k q) (sol : SheraliAdamsSolution V q t) :
    saVal hkt inst sol =
      if inst.numConstraints = 0 then 0
      else (∑ c : Fin inst.numConstraints,
        constraintExpectedSat inst.pred (inst.constraints c)
          (sol.dist (inst.constraints c).scope
            (by rw [(inst.constraints c).card_scope]; exact hkt))) /
          (inst.numConstraints : ℝ) := by
  simp [saVal]

/-- Optimal value `SA_t(Φ)` of the level-`t` Sherali-Adams relaxation. -/
noncomputable def saOpt {V : Type*} [DecidableEq V] {k q t : ℕ} [NeZero q] (hkt : k ≤ t)
    (inst : CSPInstance V k q) : ℝ :=
  sSup { r : ℝ | ∃ sol : SheraliAdamsSolution V q t, r = saVal hkt inst sol }

/-- Every local expected satisfaction lies in `[0, 1]`. -/
theorem constraintExpectedSat_le_one {V : Type*} [DecidableEq V] {k q : ℕ} [NeZero q]
    (pred : (Fin k → ZMod q) → Bool) (c : CSPConstraint V k q) (μ : LocalDist c.scope q) :
    constraintExpectedSat pred c μ ≤ 1 := by
  rw [constraintExpectedSat]
  conv_rhs => rw [← μ.sum_eq_one]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  split_ifs
  · linarith [μ.nonneg α]
  · linarith [μ.nonneg α]

/-- Integral assignments lift to level-`t` Sherali-Adams solutions preserving exact value. -/
noncomputable def SheraliAdamsSolution.ofAssignment {V : Type*} [DecidableEq V] (q t : ℕ)
    [NeZero q] (σ : V → ZMod q) : SheraliAdamsSolution V q t where
  dist S _ := LocalDist.pointMass S σ
  consistent _ _ _ hTS := LocalDist.pointMass_marginal hTS σ

/-- Every level-`t` Sherali-Adams solution restricts to a Basic LP solution when `k ≤ t`. -/
noncomputable def SheraliAdamsSolution.toBasicLP {V : Type*} [DecidableEq V]
    {k q t : ℕ} [NeZero q] (hkt : k ≤ t) (ht1 : 1 ≤ t) (inst : CSPInstance V k q)
    (sol : SheraliAdamsSolution V q t) : BasicLPSolution inst where
  varDist v := sol.dist {v} (by simpa using ht1)
  constraintDist c :=
    sol.dist (inst.constraints c).scope (by rw [(inst.constraints c).card_scope]; exact hkt)
  consistent c v hv := sol.consistent {v} (inst.constraints c).scope
    (by rw [(inst.constraints c).card_scope]; exact hkt) (Finset.singleton_subset_iff.2 hv)

/-- Soundness of the Sherali-Adams relaxation: `OPT(Φ) ≤ SA_t(Φ)` for `k ≤ t`. -/
theorem optVal_le_saOpt {V : Type*} [DecidableEq V] {k q t : ℕ} [NeZero q] (hkt : k ≤ t)
    (inst : CSPInstance V k q) :
    optVal inst ≤ saOpt hkt inst := by
  have hne : { r : ℝ | ∃ σ : V → ZMod q, r = satFraction inst σ }.Nonempty :=
    ⟨satFraction inst (fun _ ↦ 0), fun _ ↦ 0, rfl⟩
  have hbdd : BddAbove { r : ℝ | ∃ sol : SheraliAdamsSolution V q t, r = saVal hkt inst sol } := by
    refine ⟨1, ?_⟩
    rintro _ ⟨sol, rfl⟩
    unfold saVal
    split_ifs with hm
    · norm_num
    · rw [div_le_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hm))]
      calc ∑ c : Fin inst.numConstraints,
            constraintExpectedSat inst.pred (inst.constraints c)
              (sol.dist (inst.constraints c).scope
                (by rw [(inst.constraints c).card_scope]; exact hkt))
          ≤ ∑ _c : Fin inst.numConstraints, (1 : ℝ) :=
            Finset.sum_le_sum fun c _ ↦ constraintExpectedSat_le_one _ _ _
        _ = (inst.numConstraints : ℝ) := by simp
  refine csSup_le hne ?_
  rintro _ ⟨σ, rfl⟩
  refine le_csSup hbdd ⟨SheraliAdamsSolution.ofAssignment q t σ, ?_⟩
  unfold satFraction saVal
  split_ifs with hm
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    classical
    simp only [constraintExpectedSat, SheraliAdamsSolution.ofAssignment, LocalDist.pointMass]
    rw [Finset.sum_eq_single (fun x : (inst.constraints c).scope ↦ σ x.1)]
    · simp
    · intro α _ hα
      simp [hα]
    · simp

/-- Monotonicity of the Sherali-Adams hierarchy: `SA_{t₂}(Φ) ≤ SA_{t₁}(Φ)` for `k ≤ t₁ ≤ t₂`. -/
theorem saOpt_antitone {V : Type*} [DecidableEq V] {k q t₁ t₂ : ℕ} [NeZero q]
    (hkt₁ : k ≤ t₁) (ht : t₁ ≤ t₂) (inst : CSPInstance V k q) :
    saOpt (hkt₁.trans ht) inst ≤ saOpt hkt₁ inst := by
  have hne :
      { r : ℝ | ∃ sol : SheraliAdamsSolution V q t₂,
        r = saVal (hkt₁.trans ht) inst sol }.Nonempty :=
    ⟨saVal (hkt₁.trans ht) inst (SheraliAdamsSolution.ofAssignment q t₂ (fun _ ↦ 0)),
      SheraliAdamsSolution.ofAssignment q t₂ (fun _ ↦ 0), rfl⟩
  have hbdd :
      BddAbove { r : ℝ | ∃ sol : SheraliAdamsSolution V q t₁, r = saVal hkt₁ inst sol } := by
    refine ⟨1, ?_⟩
    rintro _ ⟨sol, rfl⟩
    unfold saVal
    split_ifs with hm
    · norm_num
    · rw [div_le_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hm))]
      calc ∑ c : Fin inst.numConstraints,
            constraintExpectedSat inst.pred (inst.constraints c)
              (sol.dist (inst.constraints c).scope
                (by rw [(inst.constraints c).card_scope]; exact hkt₁))
          ≤ ∑ _c : Fin inst.numConstraints, (1 : ℝ) :=
            Finset.sum_le_sum fun c _ ↦ constraintExpectedSat_le_one _ _ _
        _ = (inst.numConstraints : ℝ) := by simp
  refine csSup_le hne ?_
  rintro _ ⟨sol, rfl⟩
  let sol₁ : SheraliAdamsSolution V q t₁ :=
    { dist := fun S hS ↦ sol.dist S (hS.trans ht)
      consistent := fun T S hS hTS ↦ sol.consistent T S (hS.trans ht) hTS }
  exact le_csSup hbdd ⟨sol₁, rfl⟩

/-- Every level-`t` Sherali-Adams relaxation is at least as tight as the Basic LP (`SA_t ≤ BLP`). -/
theorem saOpt_le_basicLPOpt {V : Type*} [DecidableEq V] {k q t : ℕ} [NeZero q]
    (hkt : k ≤ t) (ht1 : 1 ≤ t) (inst : CSPInstance V k q) :
    saOpt hkt inst ≤ basicLPOpt inst := by
  have hne :
      { r : ℝ | ∃ sol : SheraliAdamsSolution V q t, r = saVal hkt inst sol }.Nonempty :=
    ⟨saVal hkt inst (SheraliAdamsSolution.ofAssignment q t (fun _ ↦ 0)),
      SheraliAdamsSolution.ofAssignment q t (fun _ ↦ 0), rfl⟩
  have hbdd : BddAbove { r : ℝ | ∃ sol : BasicLPSolution inst, r = basicLPVal inst sol } := by
    refine ⟨1, ?_⟩
    rintro _ ⟨sol, rfl⟩
    unfold basicLPVal
    split_ifs with hm
    · norm_num
    · rw [div_le_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hm))]
      calc ∑ c : Fin inst.numConstraints,
            constraintExpectedSat inst.pred (inst.constraints c) (sol.constraintDist c)
          ≤ ∑ _c : Fin inst.numConstraints, (1 : ℝ) :=
            Finset.sum_le_sum fun c _ ↦ constraintExpectedSat_le_one _ _ _
        _ = (inst.numConstraints : ℝ) := by simp
  refine csSup_le hne ?_
  rintro _ ⟨sol, rfl⟩
  exact le_csSup hbdd ⟨sol.toBasicLP hkt ht1 inst, rfl⟩

end CSPAndHierarchies

/-! ### Hypergraph-to-Incidence-Graph Sparsity Transfer -/

section IncidenceSparsity

/-- A `k`-uniform hypergraph `H = (V, E)` with vertex sets `verts e ⊆ V` of size `k`. -/
structure UniformHypergraph (V E : Type*) (k : ℕ) where
  /-- The set of `k` vertices contained in each hyperedge `e`. -/
  verts : E → Finset V
  /-- Every hyperedge has cardinality `k`. -/
  card_verts : ∀ e : E, #(verts e) = k

/-- `(τ, η)`-local sparsity of a `k`-uniform hypergraph: every vertex subset `S` with
`|S| ≤ τ |V|` spans at most `|S| / (k - 1 - η)` hyperedges. -/
def UniformHypergraph.IsLocallySparse {V E : Type*} [Fintype V] [Fintype E] {k : ℕ}
    (H : UniformHypergraph V E k) (τ η : ℝ) : Prop :=
  by classical
  exact ∀ S : Finset V, (#S : ℝ) ≤ τ * (Fintype.card V : ℝ) →
    (#(Finset.univ.filter fun e : E ↦ H.verts e ⊆ S) : ℝ) ≤ (#S : ℝ) / ((k : ℝ) - 1 - η)

/-- The bipartite variable-hyperedge incidence graph `G_H` on `V ⊕ E`. -/
def UniformHypergraph.incidenceGraph {V E : Type*} {k : ℕ}
    (H : UniformHypergraph V E k) : SimpleGraph (V ⊕ E) where
  Adj x y := match x, y with
    | Sum.inl v, Sum.inr e => v ∈ H.verts e
    | Sum.inr e, Sum.inl v => v ∈ H.verts e
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- If a `k`-uniform hypergraph `H` on `N` vertices with `m = γ N` hyperedges is `(τ, η)`-sparse
(`0 ≤ η < k - 1`, `0 ≤ γ`, `1 ≤ k`), then for every induced subgraph `(V', E')` of its incidence
graph with `|V'| + |E'| ≤ (τ / (k (1 + γ))) (N + m)`, the number of incidence edges `|ℰ'|`
satisfies `|ℰ'| ≤ (|V'| + |E'|) / (1 - η / (1 + η))`. -/
theorem sparsity_variable_constraint {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) (H : UniformHypergraph V E k)
    {τ η γ : ℝ} (hη0 : 0 ≤ η) (hηk : η < (k : ℝ) - 1) (hγ : 0 ≤ γ)
    (hm : (Fintype.card E : ℝ) = γ * (Fintype.card V : ℝ))
    (hsparse : H.IsLocallySparse τ η)
    (V' : Finset V) (E' : Finset E)
    (hsize : (#V' : ℝ) + (#E' : ℝ) ≤
      (τ / ((k : ℝ) * (1 + γ))) * ((Fintype.card V : ℝ) + (Fintype.card E : ℝ))) :
    (#((V' ×ˢ E').filter fun p ↦ p.1 ∈ H.verts p.2) : ℝ) ≤
      ((#V' : ℝ) + (#E' : ℝ)) / (1 - η / (1 + η)) := by
  classical
  let S : Finset V := E'.biUnion H.verts
  let V'' : Finset V := V' ∩ S
  have hS_le_kE : (#S : ℝ) ≤ (k : ℝ) * (#E' : ℝ) := by
    have hnat : #S ≤ k * #E' := by
      calc #S ≤ ∑ e ∈ E', #(H.verts e) := Finset.card_biUnion_le
        _ = ∑ _e ∈ E', k := Finset.sum_congr rfl fun e _ ↦ H.card_verts e
        _ = #E' * k := by simp
        _ = k * #E' := mul_comm _ _
    exact_mod_cast hnat
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1γ_pos : 0 < 1 + γ := by linarith
  have hS_le_τN : (#S : ℝ) ≤ τ * (Fintype.card V : ℝ) := by
    have hE_le : (#E' : ℝ) ≤ (τ / ((k : ℝ) * (1 + γ))) * ((1 + γ) * (Fintype.card V : ℝ)) := by
      have hNV : (Fintype.card V : ℝ) + (Fintype.card E : ℝ) =
          (1 + γ) * (Fintype.card V : ℝ) := by rw [hm]; ring
      rw [hNV] at hsize
      linarith [Nat.cast_nonneg (α := ℝ) #V']
    have hmul : (k : ℝ) * ((τ / ((k : ℝ) * (1 + γ))) * ((1 + γ) * (Fintype.card V : ℝ))) =
        τ * (Fintype.card V : ℝ) := by field_simp
    calc (#S : ℝ) ≤ (k : ℝ) * (#E' : ℝ) := hS_le_kE
      _ ≤ (k : ℝ) * ((τ / ((k : ℝ) * (1 + γ))) * ((1 + γ) * (Fintype.card V : ℝ))) :=
          mul_le_mul_of_nonneg_left hE_le hk_pos.le
      _ = τ * (Fintype.card V : ℝ) := hmul
  have hE'_sub : E' ⊆ Finset.univ.filter fun e : E ↦ H.verts e ⊆ S := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.subset_biUnion_of_mem H.verts he
  have hsp : (#(Finset.univ.filter fun e : E ↦ H.verts e ⊆ S) : ℝ) ≤
      (#S : ℝ) / ((k : ℝ) - 1 - η) := by
    convert hsparse S hS_le_τN
  have hE'_le_sp : (#E' : ℝ) ≤ (#S : ℝ) / ((k : ℝ) - 1 - η) :=
    (Nat.cast_le.2 (Finset.card_le_card hE'_sub)).trans hsp
  have hdenom_pos : 0 < (k : ℝ) - 1 - η := by linarith
  have hS_ge : ((k : ℝ) - 1 - η) * (#E' : ℝ) ≤ (#S : ℝ) := by
    rwa [le_div_iff₀ hdenom_pos, mul_comm] at hE'_le_sp
  have hinc_eq : #((V' ×ˢ E').filter fun p ↦ p.1 ∈ H.verts p.2) =
      ∑ e ∈ E', #(H.verts e ∩ V'') := by
    have hswap : #((V' ×ˢ E').filter fun p ↦ p.1 ∈ H.verts p.2) =
        ∑ e ∈ E', #(V'.filter fun v ↦ v ∈ H.verts e) := by
      have hcard_sigma : #((V' ×ˢ E').filter fun p ↦ p.1 ∈ H.verts p.2) =
          #(E'.sigma fun e ↦ V'.filter fun v ↦ v ∈ H.verts e) := by
        refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp
          simp [hp.1.1, hp.1.2, hp.2]
        · intro p₁ _ p₂ _ h
          exact Prod.ext (congrArg Sigma.snd h) (congrArg Sigma.fst h)
        · intro s hs
          simp only [Finset.mem_sigma, Finset.mem_filter] at hs
          exact ⟨(s.2, s.1), by simp [hs.1, hs.2.1, hs.2.2], rfl⟩
      rw [hcard_sigma, Finset.card_sigma]
    rw [hswap]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_inter, V'', S, Finset.mem_biUnion]
    exact ⟨fun ⟨hv, hve⟩ ↦ ⟨hve, hv, e, he, hve⟩, fun ⟨hve, hv, _⟩ ↦ ⟨hv, hve⟩⟩
  have hSV'' : (#S : ℝ) - (#V'' : ℝ) ≤
      (k : ℝ) * (#E' : ℝ) - (#((V' ×ˢ E').filter fun p ↦ p.1 ∈ H.verts p.2) : ℝ) := by
    have hV''_sub : V'' ⊆ S := Finset.inter_subset_right
    have hdiff_sub : S \ V'' ⊆ E'.biUnion fun e ↦ H.verts e \ V'' := by
      intro v hv
      simp only [Finset.mem_sdiff, S, Finset.mem_biUnion] at hv ⊢
      obtain ⟨⟨e, he, hve⟩, hnv⟩ := hv
      exact ⟨e, he, hve, hnv⟩
    have hnat1 : #(S \ V'') ≤ ∑ e ∈ E', #(H.verts e \ V'') :=
      (Finset.card_le_card hdiff_sub).trans Finset.card_biUnion_le
    have hnat2 : ∀ e ∈ E', #(H.verts e \ V'') + #(H.verts e ∩ V'') = k := fun e _ ↦ by
      rw [Finset.card_sdiff_add_card_inter, H.card_verts e]
    have hsum_eq : (∑ e ∈ E', #(H.verts e \ V'')) + (∑ e ∈ E', #(H.verts e ∩ V'')) = k * #E' := by
      rw [← Finset.sum_add_distrib]
      calc ∑ e ∈ E', (#(H.verts e \ V'') + #(H.verts e ∩ V''))
          = ∑ _e ∈ E', k := Finset.sum_congr rfl hnat2
        _ = #E' * k := by simp
        _ = k * #E' := mul_comm _ _
    have hcard_sdiff : #(S \ V'') + #V'' = #S := Finset.card_sdiff_add_card_eq_card hV''_sub
    have hcomb : #S + ∑ e ∈ E', #(H.verts e ∩ V'') ≤ #V'' + k * #E' := by omega
    rw [hinc_eq]
    have hcombR : (#S : ℝ) + (∑ e ∈ E', (#(H.verts e ∩ V'') : ℝ)) ≤
        (#V'' : ℝ) + (k : ℝ) * (#E' : ℝ) := by exact_mod_cast hcomb
    rw [Nat.cast_sum]
    linarith
  have hV''_le : (#V'' : ℝ) ≤ (#V' : ℝ) :=
    Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_left)
  have h1η : 1 - η / (1 + η) = 1 / (1 + η) := by
    have hpos : (0 : ℝ) < 1 + η := by linarith
    field_simp
    ring
  rw [h1η, div_div_eq_mul_div, div_one]
  have hstep : (#((V' ×ˢ E').filter fun p ↦ p.1 ∈ H.verts p.2) : ℝ) ≤
      (1 + η) * (#E' : ℝ) + (#V'' : ℝ) := by linarith
  have hV'_nonneg : (0 : ℝ) ≤ (#V' : ℝ) := Nat.cast_nonneg _
  nlinarith

end IncidenceSparsity

/-! ### Tree Propagation of Local Distributions -/

section TreePropagation

variable {V E : Type*} [DecidableEq V] {q : ℕ} [NeZero q]

/-- Conditional gluing of `μ₀` on `U₀` and `μ₁` on `U₁` along a single shared vertex `u`
(`U₀ ∩ U₁ = {u}`) where both distributions induce the same singleton marginal `μu`. -/
noncomputable def extendAlongSingleton {U₀ U₁ : Finset V} {u : V}
    (hinter : U₀ ∩ U₁ = {u})
    (μ₀ : LocalDist U₀ q) (μ₁ : LocalDist U₁ q) (μu : LocalDist {u} q)
    (h₀ : μ₀.marginal (Finset.singleton_subset_iff.2
      (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self u)).1) = μu)
    (h₁ : μ₁.marginal (Finset.singleton_subset_iff.2
      (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self u)).2) = μu) :
    LocalDist (U₀ ∪ U₁) q where
  pmf α :=
    let hu0 : {u} ⊆ U₀ := Finset.singleton_subset_iff.2
      (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self u)).1
    let hu : {u} ⊆ U₀ ∪ U₁ := hu0.trans Finset.subset_union_left
    let pu := μu.pmf (restrictAssign hu α)
    if pu = 0 then 0
    else μ₀.pmf (restrictAssign Finset.subset_union_left α) *
      μ₁.pmf (restrictAssign Finset.subset_union_right α) / pu
  nonneg α := by
    dsimp only
    split_ifs with h
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (μ₀.nonneg _) (μ₁.nonneg _)) (μu.nonneg _)
  sum_eq_one := by
    classical
    have hu0 : u ∈ U₀ := (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self u)).1
    have hu1 : u ∈ U₁ := (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self u)).2
    have hdisj : Disjoint U₀ (U₁.erase u) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have hx1' := Finset.mem_erase.1 hx1
      have hmem : x ∈ U₀ ∩ U₁ := Finset.mem_inter.2 ⟨hx0, hx1'.2⟩
      rw [hinter, Finset.mem_singleton] at hmem
      exact hx1'.1 hmem
    let e : (↥(U₀ ∪ U₁) → ZMod q) ≃ (U₀ → ZMod q) × (↥(U₁.erase u) → ZMod q) :=
      { toFun := fun α ↦ (restrictAssign Finset.subset_union_left α,
          fun x ↦ α ⟨x.1, Finset.mem_union_right _ (Finset.mem_of_mem_erase x.2)⟩)
        invFun := fun p x ↦ if hx : x.1 ∈ U₀ then p.1 ⟨x.1, hx⟩
          else p.2 ⟨x.1, Finset.mem_erase.2 ⟨fun hxu ↦ hx (hxu ▸ hu0),
            (Finset.mem_union.1 x.2).resolve_left hx⟩⟩
        left_inv := fun α ↦ by
          funext x
          by_cases hx : x.1 ∈ U₀ <;> simp [hx, restrictAssign]
        right_inv := fun ⟨α₀, α₁'⟩ ↦ by
          ext x
          · simp [x.2, restrictAssign]
          · have hx : x.1 ∉ U₀ := Finset.disjoint_right.1 hdisj x.2
            simp [hx] }
    have hfiber : ∀ α₀ : U₀ → ZMod q,
        ∑ α₁' : ↥(U₁.erase u) → ZMod q,
          μ₁.pmf (restrictAssign Finset.subset_union_right (e.symm (α₀, α₁'))) =
          μu.pmf (restrictAssign (Finset.singleton_subset_iff.2 hu0) α₀) := by
      intro α₀
      rw [← h₁]
      simp only [LocalDist.marginal]
      let φ : (↥(U₁.erase u) → ZMod q) → (U₁ → ZMod q) :=
        fun α₁' ↦ restrictAssign Finset.subset_union_right (e.symm (α₀, α₁'))
      have hφ_mem : ∀ α₁',
          restrictAssign (Finset.singleton_subset_iff.2 hu1) (φ α₁') =
            restrictAssign (Finset.singleton_subset_iff.2 hu0) α₀ := by
        intro α₁'
        funext x
        have hx : x = ⟨u, Finset.mem_singleton_self u⟩ :=
          Subtype.ext (Finset.mem_singleton.1 x.2)
        subst hx
        simp [φ, e, restrictAssign, hu0]
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij
        (fun β₁ _ ↦ fun x : ↥(U₁.erase u) ↦ β₁ ⟨x.1, Finset.mem_of_mem_erase x.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro β₁ hβ₁ β₂ hβ₂ heq
        have h1' := (Finset.mem_filter.1 hβ₁).2
        have h2' := (Finset.mem_filter.1 hβ₂).2
        funext x
        by_cases hxu : x.1 = u
        · have hx1 : β₁ x = α₀ ⟨u, hu0⟩ := by
            have h := congrFun h1' ⟨u, Finset.mem_singleton_self u⟩
            simp only [restrictAssign] at h
            rw [show x = ⟨u, hu1⟩ from Subtype.ext hxu, h]
          have hx2 : β₂ x = α₀ ⟨u, hu0⟩ := by
            have h := congrFun h2' ⟨u, Finset.mem_singleton_self u⟩
            simp only [restrictAssign] at h
            rw [show x = ⟨u, hu1⟩ from Subtype.ext hxu, h]
          exact hx1.trans hx2.symm
        · exact congrFun heq ⟨x.1, Finset.mem_erase.2 ⟨hxu, x.2⟩⟩
      · intro α₁' _
        refine ⟨φ α₁', Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ_mem α₁'⟩, ?_⟩
        funext x
        have hnx : x.1 ∉ U₀ := Finset.disjoint_right.1 hdisj x.2
        simp [φ, e, restrictAssign, hnx]
      · intro β₁ hβ₁
        have h1' := (Finset.mem_filter.1 hβ₁).2
        congr 1
        funext x
        by_cases hx0 : x.1 ∈ U₀
        · have hxu : x.1 = u := by
            have hmem : x.1 ∈ U₀ ∩ U₁ := Finset.mem_inter.2 ⟨hx0, x.2⟩
            rw [hinter, Finset.mem_singleton] at hmem
            exact hmem
          have hx1 := congrFun h1' ⟨u, Finset.mem_singleton_self u⟩
          simp only [restrictAssign] at hx1
          have heval : (e.symm (α₀, fun y : ↥(U₁.erase u) ↦ β₁ ⟨y.1, Finset.mem_of_mem_erase y.2⟩))
              ⟨x.1, Finset.subset_union_right x.2⟩ = α₀ ⟨x.1, hx0⟩ := by
            simp [e, hx0]
          change β₁ x = (e.symm (α₀, fun y : ↥(U₁.erase u) ↦ β₁ ⟨y.1, Finset.mem_of_mem_erase y.2⟩))
              ⟨x.1, Finset.subset_union_right x.2⟩
          rw [heval, show (⟨x.1, hx0⟩ : U₀) = ⟨u, hu0⟩ from Subtype.ext hxu, ← hx1,
            show x = ⟨u, hu1⟩ from Subtype.ext hxu]
        · simp [e, restrictAssign, hx0]
    refine (Fintype.sum_equiv e _
      (fun p ↦
        let pu := μu.pmf (restrictAssign (Finset.singleton_subset_iff.2 hu0) p.1)
        if pu = 0 then 0
        else μ₀.pmf p.1 * μ₁.pmf (restrictAssign Finset.subset_union_right (e.symm p)) / pu)
      (fun α ↦ by
        have h1 : restrictAssign Finset.subset_union_left α = (e α).1 := rfl
        have h2 : restrictAssign Finset.subset_union_right (e.symm (e α)) =
            restrictAssign Finset.subset_union_right α := by rw [e.symm_apply_apply]
        have h3 :
            restrictAssign ((Finset.singleton_subset_iff.2 hu0).trans Finset.subset_union_left) α =
              restrictAssign (Finset.singleton_subset_iff.2 hu0) (e α).1 := rfl
        simp only [h1, h2, h3])).trans ?_
    rw [Fintype.sum_prod_type]
    have hinner : ∀ α₀ : U₀ → ZMod q,
        (∑ α₁' : ↥(U₁.erase u) → ZMod q,
          let pu := μu.pmf (restrictAssign (Finset.singleton_subset_iff.2 hu0) α₀)
          if pu = 0 then 0
          else μ₀.pmf α₀ * μ₁.pmf (restrictAssign Finset.subset_union_right (e.symm (α₀, α₁'))) /
            pu) = μ₀.pmf α₀ := by
      intro α₀
      dsimp only
      by_cases hpu : μu.pmf (restrictAssign (Finset.singleton_subset_iff.2 hu0) α₀) = 0
      · simp only [hpu, ↓reduceIte, Finset.sum_const_zero]
        have h0' : (μ₀.marginal (Finset.singleton_subset_iff.2 hu0)).pmf
            (restrictAssign (Finset.singleton_subset_iff.2 hu0) α₀) = 0 := by
          rw [h₀]; exact hpu
        exact (μ₀.pmf_eq_zero_of_marginal_eq_zero _ h0').symm
      · simp only [hpu, ↓reduceIte]
        have hpull : (∑ α₁' : ↥(U₁.erase u) → ZMod q,
            μ₀.pmf α₀ * μ₁.pmf (restrictAssign Finset.subset_union_right (e.symm (α₀, α₁'))) /
              μu.pmf (restrictAssign (Finset.singleton_subset_iff.2 hu0) α₀)) =
            (μ₀.pmf α₀ / μu.pmf (restrictAssign (Finset.singleton_subset_iff.2 hu0) α₀)) *
              ∑ α₁' : ↥(U₁.erase u) → ZMod q,
                μ₁.pmf (restrictAssign Finset.subset_union_right (e.symm (α₀, α₁'))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpull, hfiber α₀, div_mul_cancel₀ _ hpu]
    simp_rw [hinner]
    exact μ₀.sum_eq_one

/-- `extendAlongSingleton` preserves the left marginal `μ₀`. -/
theorem extendAlongSingleton_marginal_left {U₀ U₁ : Finset V} {u : V}
    (hinter : U₀ ∩ U₁ = {u})
    (μ₀ : LocalDist U₀ q) (μ₁ : LocalDist U₁ q) (μu : LocalDist {u} q)
    (h₀ : μ₀.marginal (Finset.singleton_subset_iff.2
      (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self u)).1) = μu)
    (h₁ : μ₁.marginal (Finset.singleton_subset_iff.2
      (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self u)).2) = μu) :
    (extendAlongSingleton hinter μ₀ μ₁ μu h₀ h₁).marginal Finset.subset_union_left = μ₀ := by
  classical
  have hu0 : u ∈ U₀ := (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self u)).1
  have hu1 : u ∈ U₁ := (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self u)).2
  have hdisj : Disjoint U₀ (U₁.erase u) := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    have hx1' := Finset.mem_erase.1 hx1
    have hmem : x ∈ U₀ ∩ U₁ := Finset.mem_inter.2 ⟨hx0, hx1'.2⟩
    rw [hinter, Finset.mem_singleton] at hmem
    exact hx1'.1 hmem
  let e : (↥(U₀ ∪ U₁) → ZMod q) ≃ (U₀ → ZMod q) × (↥(U₁.erase u) → ZMod q) :=
    { toFun := fun α ↦ (restrictAssign Finset.subset_union_left α,
        fun x ↦ α ⟨x.1, Finset.mem_union_right _ (Finset.mem_of_mem_erase x.2)⟩)
      invFun := fun p x ↦ if hx : x.1 ∈ U₀ then p.1 ⟨x.1, hx⟩
        else p.2 ⟨x.1, Finset.mem_erase.2 ⟨fun hxu ↦ hx (hxu ▸ hu0),
          (Finset.mem_union.1 x.2).resolve_left hx⟩⟩
      left_inv := fun α ↦ by
        funext x; by_cases hx : x.1 ∈ U₀ <;> simp [hx, restrictAssign]
      right_inv := fun ⟨α₀, α₁'⟩ ↦ by
        ext x
        · simp [x.2, restrictAssign]
        · have hx : x.1 ∉ U₀ := Finset.disjoint_right.1 hdisj x.2
          simp [hx] }
  ext α₀
  simp only [LocalDist.marginal, extendAlongSingleton]
  refine (Fintype.sum_equiv e _
    (fun p ↦ if p.1 = α₀ then
      let pu := μu.pmf (restrictAssign (Finset.singleton_subset_iff.2 hu0) p.1)
      if pu = 0 then 0
      else μ₀.pmf p.1 * μ₁.pmf (restrictAssign Finset.subset_union_right (e.symm p)) / pu
    else 0)
    (fun α ↦ by
      have h1 : restrictAssign Finset.subset_union_left α = (e α).1 := rfl
      have h2 : restrictAssign Finset.subset_union_right (e.symm (e α)) =
          restrictAssign Finset.subset_union_right α := by rw [e.symm_apply_apply]
      have h3 : restrictAssign ((Finset.singleton_subset_iff.2 hu0).trans Finset.subset_union_left)
          α = restrictAssign (Finset.singleton_subset_iff.2 hu0) (e α).1 := rfl
      simp only [h1, h2, h3])).trans ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single α₀]
  · simp only [↓reduceIte]
    by_cases hpu : μu.pmf (restrictAssign (Finset.singleton_subset_iff.2 hu0) α₀) = 0
    · simp only [hpu, ↓reduceIte, Finset.sum_const_zero]
      have h0' : (μ₀.marginal (Finset.singleton_subset_iff.2 hu0)).pmf
          (restrictAssign (Finset.singleton_subset_iff.2 hu0) α₀) = 0 := by rw [h₀]; exact hpu
      exact (μ₀.pmf_eq_zero_of_marginal_eq_zero _ h0').symm
    · simp only [hpu, ↓reduceIte]
      have hpull : (∑ α₁' : ↥(U₁.erase u) → ZMod q,
          μ₀.pmf α₀ * μ₁.pmf (restrictAssign Finset.subset_union_right (e.symm (α₀, α₁'))) /
            μu.pmf (restrictAssign (Finset.singleton_subset_iff.2 hu0) α₀)) =
          (μ₀.pmf α₀ / μu.pmf (restrictAssign (Finset.singleton_subset_iff.2 hu0) α₀)) *
            ∑ α₁' : ↥(U₁.erase u) → ZMod q,
              μ₁.pmf (restrictAssign Finset.subset_union_right (e.symm (α₀, α₁'))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hfiber : ∑ α₁' : ↥(U₁.erase u) → ZMod q,
          μ₁.pmf (restrictAssign Finset.subset_union_right (e.symm (α₀, α₁'))) =
          μu.pmf (restrictAssign (Finset.singleton_subset_iff.2 hu0) α₀) := by
        rw [← h₁]
        simp only [LocalDist.marginal]
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_bij
          (fun β₁ _ ↦ fun x : ↥(U₁.erase u) ↦ β₁ ⟨x.1, Finset.mem_of_mem_erase x.2⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro β₁ hβ₁ β₂ hβ₂ heq
          have h1' := (Finset.mem_filter.1 hβ₁).2
          have h2' := (Finset.mem_filter.1 hβ₂).2
          funext x
          by_cases hxu : x.1 = u
          · have hx1 := congrFun h1' ⟨u, Finset.mem_singleton_self u⟩
            have hx2 := congrFun h2' ⟨u, Finset.mem_singleton_self u⟩
            simp only [restrictAssign] at hx1 hx2
            have he1 : β₁ x = β₁ ⟨u, hu1⟩ := congrArg β₁ (Subtype.ext hxu)
            have he2 : β₂ x = β₂ ⟨u, hu1⟩ := congrArg β₂ (Subtype.ext hxu)
            rw [he1, he2, hx1, hx2]
          · exact congrFun heq ⟨x.1, Finset.mem_erase.2 ⟨hxu, x.2⟩⟩
        · intro α₁' _
          refine ⟨restrictAssign Finset.subset_union_right (e.symm (α₀, α₁')),
            Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · funext x
            have hx : x = ⟨u, Finset.mem_singleton_self u⟩ :=
              Subtype.ext (Finset.mem_singleton.1 x.2)
            subst hx
            simp [e, restrictAssign, hu0]
          · funext x
            have hnx : x.1 ∉ U₀ := Finset.disjoint_right.1 hdisj x.2
            simp [e, restrictAssign, hnx]
        · intro β₁ hβ₁
          have h1' := (Finset.mem_filter.1 hβ₁).2
          congr 1
          funext x
          by_cases hx0 : x.1 ∈ U₀
          · have hxu : x.1 = u := by
              have hmem : x.1 ∈ U₀ ∩ U₁ := Finset.mem_inter.2 ⟨hx0, x.2⟩
              rw [hinter, Finset.mem_singleton] at hmem
              exact hmem
            have hx1 := congrFun h1' ⟨u, Finset.mem_singleton_self u⟩
            simp only [restrictAssign] at hx1
            have heval :
                (e.symm (α₀, fun y : ↥(U₁.erase u) ↦ β₁ ⟨y.1, Finset.mem_of_mem_erase y.2⟩))
                  ⟨x.1, Finset.subset_union_right x.2⟩ = α₀ ⟨x.1, hx0⟩ := by
              simp [e, hx0]
            change β₁ x =
              (e.symm (α₀, fun y : ↥(U₁.erase u) ↦ β₁ ⟨y.1, Finset.mem_of_mem_erase y.2⟩))
                ⟨x.1, Finset.subset_union_right x.2⟩
            rw [heval, show (⟨x.1, hx0⟩ : U₀) = ⟨u, hu0⟩ from Subtype.ext hxu, ← hx1,
              show x = ⟨u, hu1⟩ from Subtype.ext hxu]
          · simp [e, restrictAssign, hx0]
      rw [hpull, hfiber, div_mul_cancel₀ _ hpu]
  · intro β _ hβ
    simp [hβ]
  · simp

/-- `extendAlongSingleton` preserves the right marginal `μ₁`. -/
theorem extendAlongSingleton_marginal_right {U₀ U₁ : Finset V} {u : V}
    (hinter : U₀ ∩ U₁ = {u})
    (μ₀ : LocalDist U₀ q) (μ₁ : LocalDist U₁ q) (μu : LocalDist {u} q)
    (h₀ : μ₀.marginal (Finset.singleton_subset_iff.2
      (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self u)).1) = μu)
    (h₁ : μ₁.marginal (Finset.singleton_subset_iff.2
      (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self u)).2) = μu) :
    (extendAlongSingleton hinter μ₀ μ₁ μu h₀ h₁).marginal Finset.subset_union_right = μ₁ := by
  classical
  have hinter' : U₁ ∩ U₀ = {u} := by rw [Finset.inter_comm, hinter]
  let e : (↥(U₀ ∪ U₁) → ZMod q) ≃ (↥(U₁ ∪ U₀) → ZMod q) :=
    { toFun := fun α x ↦ α ⟨x.1, Finset.union_comm U₁ U₀ ▸ x.2⟩
      invFun := fun α x ↦ α ⟨x.1, Finset.union_comm U₀ U₁ ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsym : ∀ α : ↥(U₀ ∪ U₁) → ZMod q,
      (extendAlongSingleton hinter μ₀ μ₁ μu h₀ h₁).pmf α =
        (extendAlongSingleton hinter' μ₁ μ₀ μu h₁ h₀).pmf (e α) := by
    intro α
    simp only [extendAlongSingleton]
    have hpu :
        restrictAssign ((Finset.singleton_subset_iff.2
          (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self u)).1).trans
          Finset.subset_union_left) α =
        restrictAssign ((Finset.singleton_subset_iff.2
          (Finset.mem_inter.1 (hinter' ▸ Finset.mem_singleton_self u)).1).trans
          Finset.subset_union_left) (e α) := rfl
    have hL : restrictAssign Finset.subset_union_left α =
        restrictAssign Finset.subset_union_right (e α) := rfl
    have hR : restrictAssign Finset.subset_union_right α =
        restrictAssign Finset.subset_union_left (e α) := rfl
    rw [hpu, hL, hR, mul_comm (μ₀.pmf _) (μ₁.pmf _)]
  have hleft := extendAlongSingleton_marginal_left hinter' μ₁ μ₀ μu h₁ h₀
  ext β
  conv_rhs => rw [← hleft]
  simp only [LocalDist.marginal]
  refine Fintype.sum_equiv e _ _ fun α ↦ ?_
  have hr : restrictAssign Finset.subset_union_right α =
      restrictAssign Finset.subset_union_left (e α) := rfl
  rw [hr, hsym α]

/-- Inductive hyperedge tree: a single hyperedge, or a tree extended by a new hyperedge sharing
exactly one vertex `u` with the union of previous hyperedges. -/
inductive HyperedgeTree (verts : E → Finset V) : Finset V → Type _ where
  /-- Base case: a single hyperedge `e`. -/
  | single (e : E) : HyperedgeTree verts (verts e)
  /-- Inductive step: attach hyperedge `e` to a tree on `U` along the unique shared vertex `u`. -/
  | attach {U : Finset V} (T : HyperedgeTree verts U) (e : E) (u : V)
      (hinter : U ∩ verts e = {u}) : HyperedgeTree verts (U ∪ verts e)

/-- The list of hyperedges appearing in a `HyperedgeTree`. -/
def HyperedgeTree.edges {verts : E → Finset V} : {U : Finset V} → HyperedgeTree verts U → List E
  | _, .single e => [e]
  | _, .attach T e _ _ => e :: T.edges

/-- Every hyperedge in `T.edges` has its vertices contained in `U`. -/
theorem HyperedgeTree.subset_of_mem {verts : E → Finset V} {U : Finset V}
    (T : HyperedgeTree verts U) {e : E} (he : e ∈ T.edges) :
    verts e ⊆ U := by
  induction T with
  | single e₀ =>
    simp only [HyperedgeTree.edges, List.mem_singleton] at he
    subst he
    exact Finset.Subset.refl _
  | attach T e₀ u hinter ih =>
    simp only [HyperedgeTree.edges, List.mem_cons] at he
    rcases he with rfl | he'
    · exact Finset.subset_union_right
    · exact (ih he').trans Finset.subset_union_left

private noncomputable def treePropagateDistWithMarginals {verts : E → Finset V} {U : Finset V}
    (T : HyperedgeTree verts U)
    (edgeDist : ∀ e : E, LocalDist (verts e) q)
    (varDist : ∀ v : V, LocalDist {v} q)
    (hcons : ∀ (e : E) (v : V) (hv : v ∈ verts e),
      (edgeDist e).marginal (Finset.singleton_subset_iff.2 hv) = varDist v) :
    { μ : LocalDist U q //
      ∀ (v : V) (hv : v ∈ U), μ.marginal (Finset.singleton_subset_iff.2 hv) = varDist v } :=
  match T with
  | .single e => ⟨edgeDist e, fun v hv ↦ hcons e v hv⟩
  | .attach T₀ e u hinter =>
    let prev := treePropagateDistWithMarginals T₀ edgeDist varDist hcons
    have huU : u ∈ _ := (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self u)).1
    have hue : u ∈ verts e := (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self u)).2
    let μ := extendAlongSingleton hinter prev.1 (edgeDist e) (varDist u) (prev.2 u huU)
      (hcons e u hue)
    ⟨μ, fun v hv ↦ by
      rcases Finset.mem_union.1 hv with hv1 | hv2
      · have hleft := extendAlongSingleton_marginal_left hinter prev.1 (edgeDist e) (varDist u)
          (prev.2 u huU) (hcons e u hue)
        rw [← LocalDist.marginal_trans (Finset.singleton_subset_iff.2 hv1)
          Finset.subset_union_left, hleft]
        exact prev.2 v hv1
      · have hright := extendAlongSingleton_marginal_right hinter prev.1 (edgeDist e) (varDist u)
          (prev.2 u huU) (hcons e u hue)
        rw [← LocalDist.marginal_trans (Finset.singleton_subset_iff.2 hv2)
          Finset.subset_union_right, hright]
        exact hcons e v hv2⟩

/-- Propagated joint distribution over a hyperedge tree `T`. -/
noncomputable def treePropagateDist {verts : E → Finset V} {U : Finset V}
    (T : HyperedgeTree verts U)
    (edgeDist : ∀ e : E, LocalDist (verts e) q)
    (varDist : ∀ v : V, LocalDist {v} q)
    (hcons : ∀ (e : E) (v : V) (hv : v ∈ verts e),
      (edgeDist e).marginal (Finset.singleton_subset_iff.2 hv) = varDist v) :
    LocalDist U q :=
  (treePropagateDistWithMarginals T edgeDist varDist hcons).1

/-- Marginal consistency of conditional tree propagation:
1. For every hyperedge `e` in `T`, the marginal of `treePropagateDist T` onto `verts e` equals
   `edgeDist e`.
2. For any subset `S ⊆ U` and any hyperedge `e` in `T`, the marginalized distribution on `S`
   agrees with `edgeDist e` on `verts e ∩ S`. -/
theorem tree_propagation {verts : E → Finset V} {U : Finset V}
    (T : HyperedgeTree verts U)
    (edgeDist : ∀ e : E, LocalDist (verts e) q)
    (varDist : ∀ v : V, LocalDist {v} q)
    (hcons : ∀ (e : E) (v : V) (hv : v ∈ verts e),
      (edgeDist e).marginal (Finset.singleton_subset_iff.2 hv) = varDist v) :
    (∀ (e : E) (he : e ∈ T.edges),
      (treePropagateDist T edgeDist varDist hcons).marginal (T.subset_of_mem he) = edgeDist e) ∧
    (∀ (S : Finset V) (hSU : S ⊆ U) (e : E), e ∈ T.edges →
      ((treePropagateDist T edgeDist varDist hcons).marginal hSU).marginal
          Finset.inter_subset_right =
        (edgeDist e).marginal Finset.inter_subset_left) := by
  have hmain : ∀ {W : Finset V} (T' : HyperedgeTree verts W) (e : E) (he : e ∈ T'.edges),
      (treePropagateDist T' edgeDist varDist hcons).marginal (T'.subset_of_mem he) =
        edgeDist e := by
    intro W T'
    induction T' with
    | single e₀ =>
      intro e he
      simp only [HyperedgeTree.edges, List.mem_singleton] at he
      subst he
      exact (edgeDist e).marginal_self
    | attach T₁ e₁ u₁ hinter₁ ih =>
      intro e he
      simp only [HyperedgeTree.edges, List.mem_cons] at he
      rcases he with rfl | he'
      · exact extendAlongSingleton_marginal_right hinter₁
          (treePropagateDistWithMarginals T₁ edgeDist varDist hcons).1 (edgeDist e) (varDist u₁)
          ((treePropagateDistWithMarginals T₁ edgeDist varDist hcons).2 u₁
            (Finset.mem_inter.1 (hinter₁ ▸ Finset.mem_singleton_self u₁)).1)
          (hcons e u₁ (Finset.mem_inter.1 (hinter₁ ▸ Finset.mem_singleton_self u₁)).2)
      · have hleft := extendAlongSingleton_marginal_left hinter₁
          (treePropagateDistWithMarginals T₁ edgeDist varDist hcons).1 (edgeDist e₁) (varDist u₁)
          ((treePropagateDistWithMarginals T₁ edgeDist varDist hcons).2 u₁
            (Finset.mem_inter.1 (hinter₁ ▸ Finset.mem_singleton_self u₁)).1)
          (hcons e₁ u₁ (Finset.mem_inter.1 (hinter₁ ▸ Finset.mem_singleton_self u₁)).2)
        have htr :=
          (treePropagateDist (.attach T₁ e₁ u₁ hinter₁) edgeDist varDist hcons).marginal_trans
            (T₁.subset_of_mem he') Finset.subset_union_left
        rw [← htr]
        have hmarg : (treePropagateDist (.attach T₁ e₁ u₁ hinter₁) edgeDist varDist hcons).marginal
            Finset.subset_union_left = treePropagateDist T₁ edgeDist varDist hcons := hleft
        rw [hmarg]
        exact ih e he'
  refine ⟨hmain T, fun S hSU e he ↦ ?_⟩
  rw [LocalDist.marginal_trans Finset.inter_subset_right hSU, ← hmain T e he,
    LocalDist.marginal_trans Finset.inter_subset_left (T.subset_of_mem he)]

/-- Subtree consistency of `treePropagateDist` on every attachment step. -/
theorem tree_propagation_subtree {verts : E → Finset V} {U : Finset V}
    (T₀ : HyperedgeTree verts U) (e : E) (u : V) (hinter : U ∩ verts e = {u})
    (edgeDist : ∀ e' : E, LocalDist (verts e') q)
    (varDist : ∀ v : V, LocalDist {v} q)
    (hcons : ∀ (e' : E) (v : V) (hv : v ∈ verts e'),
      (edgeDist e').marginal (Finset.singleton_subset_iff.2 hv) = varDist v) :
    (treePropagateDist (.attach T₀ e u hinter) edgeDist varDist hcons).marginal
        Finset.subset_union_left =
      treePropagateDist T₀ edgeDist varDist hcons :=
  extendAlongSingleton_marginal_left hinter
    (treePropagateDistWithMarginals T₀ edgeDist varDist hcons).1 (edgeDist e) (varDist u)
    ((treePropagateDistWithMarginals T₀ edgeDist varDist hcons).2 u
      (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self u)).1)
    (hcons e u (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self u)).2)

end TreePropagation

end CslibFrontier
