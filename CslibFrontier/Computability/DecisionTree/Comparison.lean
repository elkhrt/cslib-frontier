/-
Copyright (c) 2026 Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib contributors
-/

module

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Comparison decision trees on finite linear orders

A *comparison decision tree* over a linearly ordered input domain `α` with outputs in `β`
(`ComparisonTree α β`) branches at each internal node on a threshold test `a ≤ x` for a fixed
threshold `a : α`. Unlike coordinate-query decision trees on Boolean cubes, every root-to-leaf
path carves out an order-connected interval of `α`.

For any function `f : α → β` on a nonempty finite linear order `α`, the *block count*
`numBlocks f` counts the maximal monochromatic intervals of `f` along the linear order
(`1 + numTransitions f`). The minimum depth of a comparison decision tree computing `f` is
characterized exactly by `ComparisonTree.complexity f = Nat.clog 2 (numBlocks f)`:

* **Lower bound**: the starting points of the `numBlocks f` maximal monochromatic blocks must
  land in pairwise distinct leaves of any tree computing `f`, because every leaf set is
  order-connected and `f`-monochromatic.
* **Upper bound**: recursively splitting the set of transitions at its median yields a balanced
  comparison decision tree of depth `⌈log₂ (numBlocks f)⌉`.

For Boolean functions `f : α → Bool`, the number of functions with exactly `k` blocks is
`2 * Nat.choose (Fintype.card α - 1) (k - 1)`, and when `Fintype.card α = 2 ^ n` (`n ≥ 1`),
exact pairing by alternating bit flips shows that precisely half of all Boolean functions
(`2 ^ (2 ^ n - 1)`) achieve the maximum comparison decision tree complexity `n`.

## Main definitions

* `CslibFrontier.Computability.DecisionTree.Comparison.orderIsoFin`: canonical order isomorphism
  between a finite linear order `α` and `Fin (Fintype.card α)`.
* `CslibFrontier.Computability.DecisionTree.Comparison.ComparisonTree`: threshold-query decision
  trees over a linear order.
* `CslibFrontier.Computability.DecisionTree.Comparison.ComparisonTree.complexity`: minimum depth
  of a comparison decision tree computing a function.
* `CslibFrontier.Computability.DecisionTree.Comparison.numTransitions`,
  `CslibFrontier.Computability.DecisionTree.Comparison.numBlocks`,
  `CslibFrontier.Computability.DecisionTree.Comparison.blockIdx`: transition count, maximal
  monochromatic block count, and block index along a finite linear order.

## Main results

* `CslibFrontier.Computability.DecisionTree.Comparison.complexity_eq_clog_numBlocks`:
  `ComparisonTree.complexity f = Nat.clog 2 (numBlocks f)`.
* `CslibFrontier.Computability.DecisionTree.Comparison.complexity_le_clog_card`:
  `ComparisonTree.complexity f ≤ Nat.clog 2 (Fintype.card α)`.
* `CslibFrontier.Computability.DecisionTree.Comparison.card_numBlocks_eq`: exact count of Boolean
  functions with `k` monochromatic blocks.
* `CslibFrontier.Computability.DecisionTree.Comparison.card_complexity_eq_max`: exactly half of
  all Boolean functions on a domain of size `2 ^ n` (`n ≥ 1`) have maximum complexity `n`.
-/

@[expose] public section

namespace CslibFrontier.Computability.DecisionTree.Comparison

/-! ### Canonical order isomorphism with `Fin` -/

/-- Every order automorphism of `Fin n` is the identity. -/
theorem orderIso_fin_self_eq_refl {n : ℕ} (e : Fin n ≃o Fin n) : e = OrderIso.refl (Fin n) := by
  have hle : ∀ (g : Fin n ≃o Fin n) (k : Fin n), k ≤ g k := by
    intro g ⟨k, hk⟩
    induction k with
    | zero => exact Fin.le_def.mpr (Nat.zero_le _)
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have h1 : k ≤ (g ⟨k, hk'⟩).1 := ih hk'
      have h2 : (g ⟨k, hk'⟩).1 < (g ⟨k + 1, hk⟩).1 :=
        g.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      exact Fin.le_def.mpr (show k + 1 ≤ (g ⟨k + 1, hk⟩).1 by omega)
  ext k
  have hlt : e k ≤ k := by
    have h := hle e.symm (e k)
    rw [OrderIso.symm_apply_apply] at h
    exact h
  exact congrArg Fin.val (le_antisymm hlt (hle e k))

/-- Any two order isomorphisms from a linear order `α` to `Fin n` are equal. -/
theorem orderIso_eq_of_fin {α : Type*} [LinearOrder α] {n : ℕ} (e₁ e₂ : α ≃o Fin n) :
    e₁ = e₂ := by
  have hid := orderIso_fin_self_eq_refl (e₂.symm.trans e₁)
  ext x
  have hx := congrArg (fun g : Fin n ≃o Fin n => g (e₂ x)) hid
  exact congrArg Fin.val (by simpa using hx)

/-- The canonical order isomorphism from a finite linear order `α` to `Fin (Fintype.card α)`. -/
noncomputable def orderIsoFin (α : Type*) [LinearOrder α] [Fintype α] :
    α ≃o Fin (Fintype.card α) :=
  let iso : Fin (Fintype.card α) ≃o (Finset.univ : Finset α) :=
    Finset.univ.orderIsoOfFin Finset.card_univ
  { toFun := fun x => iso.symm ⟨x, Finset.mem_univ x⟩
    invFun := fun i => (iso i).1
    left_inv := fun x => congrArg Subtype.val (iso.apply_symm_apply ⟨x, Finset.mem_univ x⟩)
    right_inv := fun i => iso.symm_apply_apply i
    map_rel_iff' := fun {a b} => by
      change iso.symm ⟨a, Finset.mem_univ a⟩ ≤ iso.symm ⟨b, Finset.mem_univ b⟩ ↔ a ≤ b
      rw [iso.symm.le_iff_le]
      rfl }

/-! ### Comparison decision trees -/

/-- A comparison decision tree over a linear order `α` with outputs in `β`: either a leaf output
or a threshold query `threshold ≤ x` branching into `lt` (when `x < threshold`) and `ge`
(when `threshold ≤ x`). -/
inductive ComparisonTree (α β : Type*) : Type _
  /-- Output `val` immediately. -/
  | leaf (val : β) : ComparisonTree α β
  /-- Test `threshold ≤ x`, continuing with `lt` if false and `ge` if true. -/
  | node (threshold : α) (lt ge : ComparisonTree α β) : ComparisonTree α β

namespace ComparisonTree

/-- Evaluate a comparison decision tree on an input `x : α`. -/
def eval {α β : Type*} [LinearOrder α] : ComparisonTree α β → α → β
  | .leaf v, _ => v
  | .node a lt ge, x => if a ≤ x then ge.eval x else lt.eval x

/-- Worst-case depth (height) of a comparison decision tree. -/
def depth {α β : Type*} : ComparisonTree α β → ℕ
  | .leaf _ => 0
  | .node _ lt ge => 1 + max lt.depth ge.depth

/-- Number of structural leaves of a comparison decision tree. -/
def leafCount {α β : Type*} : ComparisonTree α β → ℕ
  | .leaf _ => 1
  | .node _ lt ge => lt.leafCount + ge.leafCount

/-- A comparison decision tree computes `f` if its evaluation agrees with `f` everywhere. -/
def Computes {α β : Type*} [LinearOrder α] (t : ComparisonTree α β) (f : α → β) : Prop :=
  ∀ x, t.eval x = f x

/-- Comparison decision tree complexity of `f`: minimum depth of a comparison tree computing
`f`. -/
noncomputable def complexity {α β : Type*} [LinearOrder α] (f : α → β) : ℕ :=
  sInf {d : ℕ | ∃ t : ComparisonTree α β, t.Computes f ∧ t.depth ≤ d}

/-- The list of finite input sets reaching each leaf of a comparison decision tree. -/
def leafSets {α β : Type*} [LinearOrder α] [Fintype α] :
    ComparisonTree α β → List (Finset α)
  | .leaf _ => [Finset.univ]
  | .node a lt ge =>
    let left := lt.leafSets.map (· ∩ Finset.univ.filter (fun x => ¬ a ≤ x))
    let right := ge.leafSets.map (· ∩ Finset.univ.filter (fun x => a ≤ x))
    left ++ right

@[simp] theorem eval_leaf {α β : Type*} [LinearOrder α] (v : β) (x : α) :
    (ComparisonTree.leaf v : ComparisonTree α β).eval x = v :=
  rfl

@[simp] theorem eval_node {α β : Type*} [LinearOrder α] (a : α) (lt ge : ComparisonTree α β)
    (x : α) : (ComparisonTree.node a lt ge).eval x = if a ≤ x then ge.eval x else lt.eval x :=
  rfl

@[simp] theorem depth_leaf {α β : Type*} (v : β) :
    (ComparisonTree.leaf v : ComparisonTree α β).depth = 0 :=
  rfl

@[simp] theorem depth_node {α β : Type*} (a : α) (lt ge : ComparisonTree α β) :
    (ComparisonTree.node a lt ge).depth = 1 + max lt.depth ge.depth :=
  rfl

@[simp] theorem leafCount_leaf {α β : Type*} (v : β) :
    (ComparisonTree.leaf v : ComparisonTree α β).leafCount = 1 :=
  rfl

@[simp] theorem leafCount_node {α β : Type*} (a : α) (lt ge : ComparisonTree α β) :
    (ComparisonTree.node a lt ge).leafCount = lt.leafCount + ge.leafCount :=
  rfl

/-- Every comparison decision tree has at least one leaf. -/
theorem leafCount_pos {α β : Type*} (t : ComparisonTree α β) : 0 < t.leafCount := by
  induction t with
  | leaf _ => exact Nat.zero_lt_one
  | node _ _ _ ihlt _ => exact Nat.add_pos_left ihlt _

/-- A comparison decision tree of depth `d` has at most `2 ^ d` leaves. -/
theorem leafCount_le_two_pow_depth {α β : Type*} (t : ComparisonTree α β) :
    t.leafCount ≤ 2 ^ t.depth := by
  induction t with
  | leaf _ => simp
  | node _ lt ge ihlt ihge =>
    simp only [leafCount_node, depth_node]
    have h1 : lt.leafCount ≤ 2 ^ max lt.depth ge.depth :=
      ihlt.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have h2 : ge.leafCount ≤ 2 ^ max lt.depth ge.depth :=
      ihge.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    rw [Nat.pow_add, Nat.pow_one]
    omega

/-- The list of leaf input sets has length equal to the leaf count. -/
theorem leafSets_length {α β : Type*} [LinearOrder α] [Fintype α] (t : ComparisonTree α β) :
    t.leafSets.length = t.leafCount := by
  induction t with
  | leaf _ => simp [leafSets]
  | node _ _ _ ihlt ihge => simp [leafSets, ihlt, ihge]

/-- Intersecting an order-connected finite set with `{x | ¬ a ≤ x}` preserves order-connectedness.
-/
theorem ordConnected_inter_not_le {α : Type*} [LinearOrder α] [Fintype α] (S : Finset α) (a : α)
    (hS : (S : Set α).OrdConnected) :
    ((S ∩ Finset.univ.filter (fun x => ¬ a ≤ x) : Finset α) : Set α).OrdConnected := by
  rw [Finset.coe_inter]
  apply hS.inter
  convert Set.ordConnected_Iio (a := a)
  ext x
  simp [not_le]

/-- Intersecting an order-connected finite set with `{x | a ≤ x}` preserves order-connectedness. -/
theorem ordConnected_inter_le {α : Type*} [LinearOrder α] [Fintype α] (S : Finset α) (a : α)
    (hS : (S : Set α).OrdConnected) :
    ((S ∩ Finset.univ.filter (fun x => a ≤ x) : Finset α) : Set α).OrdConnected := by
  rw [Finset.coe_inter]
  apply hS.inter
  have hset : ({x : α | a ≤ x} : Set α) = Set.Ici a := rfl
  simpa [Finset.coe_filter] using hset ▸ Set.ordConnected_Ici

/-- Every leaf input set of a comparison decision tree is order-connected (an interval). -/
theorem leafSets_ordConnected {α β : Type*} [LinearOrder α] [Fintype α] (t : ComparisonTree α β) :
    ∀ S ∈ t.leafSets, (S : Set α).OrdConnected := by
  induction t with
  | leaf _ =>
    simp only [leafSets, List.mem_singleton, forall_eq, Finset.coe_univ]
    exact Set.ordConnected_univ
  | node a lt ge ihlt ihge =>
    intro S hS
    simp only [leafSets, List.mem_append, List.mem_map] at hS
    rcases hS with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
    · exact ordConnected_inter_not_le T a (ihlt T hT)
    · exact ordConnected_inter_le T a (ihge T hT)

/-- The leaf input sets cover every element of `α`. -/
theorem leafSets_cover {α β : Type*} [LinearOrder α] [Fintype α] (t : ComparisonTree α β) :
    ∀ x : α, ∃ S ∈ t.leafSets, x ∈ S := by
  intro x
  induction t with
  | leaf _ =>
    exact ⟨Finset.univ, by simp [leafSets], Finset.mem_univ x⟩
  | node a lt ge ihlt ihge =>
    by_cases hax : a ≤ x
    · obtain ⟨S, hS, hx⟩ := ihge
      refine ⟨S ∩ Finset.univ.filter (fun y => a ≤ y), ?_, ?_⟩
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨S, hS, rfl⟩))
      · exact Finset.mem_inter.mpr ⟨hx, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hax⟩⟩
    · obtain ⟨S, hS, hx⟩ := ihlt
      refine ⟨S ∩ Finset.univ.filter (fun y => ¬ a ≤ y), ?_, ?_⟩
      · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨S, hS, rfl⟩))
      · exact Finset.mem_inter.mpr ⟨hx, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hax⟩⟩

/-- The tree evaluates to a constant value on each leaf input set. -/
theorem leafSets_eval_const {α β : Type*} [LinearOrder α] [Fintype α] (t : ComparisonTree α β) :
    ∀ S ∈ t.leafSets, ∃ z : β, ∀ x ∈ S, t.eval x = z := by
  induction t with
  | leaf v =>
    intro S hS
    simp only [leafSets, List.mem_singleton] at hS
    subst hS
    exact ⟨v, fun _ _ => rfl⟩
  | node a lt ge ihlt ihge =>
    intro S hS
    simp only [leafSets, List.mem_append, List.mem_map] at hS
    rcases hS with ⟨S', hS', rfl⟩ | ⟨S', hS', rfl⟩
    · obtain ⟨z, hz⟩ := ihlt S' hS'
      refine ⟨z, fun x hx => ?_⟩
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [eval_node, hx.2, ↓reduceIte]
      exact hz x hx.1
    · obtain ⟨z, hz⟩ := ihge S' hS'
      refine ⟨z, fun x hx => ?_⟩
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [eval_node, hx.2, ↓reduceIte]
      exact hz x hx.1

/-- If `t` computes `f`, then `f` is constant on every leaf input set of `t`. -/
theorem leafSets_mono {α β : Type*} [LinearOrder α] [Fintype α] (t : ComparisonTree α β)
    (f : α → β) (ht : t.Computes f) :
    ∀ S ∈ t.leafSets, ∃ z : β, ∀ x ∈ S, f x = z := by
  intro S hS
  obtain ⟨z, hz⟩ := t.leafSets_eval_const S hS
  exact ⟨z, fun x hx => (ht x).symm.trans (hz x hx)⟩

end ComparisonTree

/-! ### Transitions, monochromatic blocks, and block indices -/

section Blocks

variable {α β : Type*} [LinearOrder α] [Fintype α]

/-- Number of adjacent value transitions `f(i) ≠ f(i + 1)` along the linear order on `α`. -/
noncomputable def numTransitions (f : α → β) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
    f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
      f ((orderIsoFin α).symm ⟨i.1 + 1, by
        have hi := i.2
        omega⟩))).card

/-- Number of maximal monochromatic intervals (blocks) of `f` along the linear order on `α`. -/
noncomputable def numBlocks (f : α → β) : ℕ :=
  1 + numTransitions f

/-- Every function on a finite linear order has at least one block. -/
theorem numBlocks_pos (f : α → β) : 0 < numBlocks f := by
  simp [numBlocks]

/-- At most `Fintype.card α - 1` transitions occur along `α`. -/
theorem numTransitions_le_card_sub_one (f : α → β) :
    numTransitions f ≤ Fintype.card α - 1 := by
  classical
  calc numTransitions f
      ≤ (Finset.univ : Finset (Fin (Fintype.card α - 1))).card := Finset.card_filter_le _ _
    _ = Fintype.card α - 1 := by simp

/-- On a nonempty finite linear order `α`, a function has at most `Fintype.card α` blocks. -/
theorem numBlocks_le_card [Nonempty α] (f : α → β) :
    numBlocks f ≤ Fintype.card α := by
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  have htr := numTransitions_le_card_sub_one f
  unfold numBlocks
  omega

/-- The transition count computed along any order isomorphism `e : α ≃o Fin N` equals
`numTransitions f`. -/
theorem numTransitions_eq_of_orderIso {N : ℕ} (e : α ≃o Fin N) (f : α → β) :
    numTransitions f =
      (open Classical in Finset.univ.filter (fun i : Fin (N - 1) =>
        f (e.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
          f (e.symm ⟨i.1 + 1, by have := i.2; omega⟩))).card := by
  have hcard : Fintype.card α = N := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fin]
  subst hcard
  have heq : orderIsoFin α = e := orderIso_eq_of_fin (orderIsoFin α) e
  rw [numTransitions, heq]

/-- The block count computed along any order isomorphism `e : α ≃o Fin N` equals `numBlocks f`. -/
theorem numBlocks_eq_of_orderIso {N : ℕ} (e : α ≃o Fin N) (f : α → β) :
    numBlocks f =
      1 + (open Classical in Finset.univ.filter (fun i : Fin (N - 1) =>
        f (e.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
          f (e.symm ⟨i.1 + 1, by have := i.2; omega⟩))).card := by
  rw [numBlocks, numTransitions_eq_of_orderIso e f]

/-- Index of the maximal monochromatic block containing `x`, equal to the number of transitions
strictly preceding `x`. -/
noncomputable def blockIdx (f : α → β) (x : α) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
    i.1 < (orderIsoFin α x).1 ∧
      f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
        f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩))).card

/-- The block index of any element is strictly less than `numBlocks f`. -/
theorem blockIdx_lt (f : α → β) (x : α) : blockIdx f x < numBlocks f := by
  classical
  simp only [numBlocks, numTransitions, blockIdx]
  have hle : (Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
      i.1 < (orderIsoFin α x).1 ∧
        f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
          f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩))).card ≤
      (Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
        f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
          f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩))).card := by
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2
  omega

/-- The block index is monotone along the linear order on `α`. -/
theorem blockIdx_mono (f : α → β) {x y : α} (hxy : x ≤ y) : blockIdx f x ≤ blockIdx f y := by
  classical
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hle : (orderIsoFin α x).1 ≤ (orderIsoFin α y).1 := (orderIsoFin α).monotone hxy
  exact ⟨lt_of_lt_of_le hi.1 hle, hi.2⟩

private lemma blockIdx_const_aux (f : α → β) (a d : ℕ) (hd : a + d < Fintype.card α)
    (hno : ∀ i : Fin (Fintype.card α - 1), a ≤ i.1 → i.1 < a + d →
      f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) =
        f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩)) :
    f ((orderIsoFin α).symm ⟨a, by omega⟩) =
      f ((orderIsoFin α).symm ⟨a + d, hd⟩) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : f ((orderIsoFin α).symm ⟨a, by omega⟩) =
        f ((orderIsoFin α).symm ⟨a + d, by omega⟩) :=
      ih (by omega) (fun i hi1 hi2 => hno i hi1 (by omega))
    have h2 : f ((orderIsoFin α).symm ⟨a + d, by omega⟩) =
        f ((orderIsoFin α).symm ⟨a + d + 1, hd⟩) :=
      hno ⟨a + d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    exact h1.trans h2

private lemma eq_of_blockIdx_eq_le (f : α → β) {x y : α} (hle : x ≤ y)
    (hxy : blockIdx f x = blockIdx f y) : f x = f y := by
  classical
  have hsub : Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
      i.1 < (orderIsoFin α x).1 ∧
        f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
          f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩)) =
      Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
        i.1 < (orderIsoFin α y).1 ∧
          f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
            f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hle' : (orderIsoFin α x).1 ≤ (orderIsoFin α y).1 := (orderIsoFin α).monotone hle
      exact ⟨lt_of_lt_of_le hi.1 hle', hi.2⟩
    · exact le_of_eq hxy.symm
  have hno : ∀ i : Fin (Fintype.card α - 1),
      (orderIsoFin α x).1 ≤ i.1 → i.1 < (orderIsoFin α y).1 →
      f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) =
        f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩) := by
    intro i hi1 hi2
    by_contra hne
    have himem : i ∈ Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
        i.1 < (orderIsoFin α y).1 ∧
          f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
            f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hi2, hne⟩
    rw [← hsub] at himem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at himem
    omega
  have hle' : (orderIsoFin α x).1 ≤ (orderIsoFin α y).1 := (orderIsoFin α).monotone hle
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle'
  have hres := blockIdx_const_aux f (orderIsoFin α x).1 d (by
    have := (orderIsoFin α y).2; omega) (fun i hi1 hi2 => hno i hi1 (by omega))
  have hx_eq : (orderIsoFin α).symm ⟨(orderIsoFin α x).1, (orderIsoFin α x).2⟩ = x :=
    (orderIsoFin α).symm_apply_apply x
  have hy_eq : (orderIsoFin α).symm ⟨(orderIsoFin α x).1 + d, by
      have := (orderIsoFin α y).2; omega⟩ = y := by
    have hfin : (⟨(orderIsoFin α x).1 + d, by
        have := (orderIsoFin α y).2; omega⟩ : Fin (Fintype.card α)) = orderIsoFin α y := by
      ext; exact hd.symm
    rw [hfin]
    exact (orderIsoFin α).symm_apply_apply y
  have hres' : f ((orderIsoFin α).symm ⟨(orderIsoFin α x).1, (orderIsoFin α x).2⟩) =
      f ((orderIsoFin α).symm ⟨(orderIsoFin α x).1 + d, by
        have := (orderIsoFin α y).2; omega⟩) := hres
  rw [hx_eq, hy_eq] at hres'
  exact hres'

/-- Elements with the same block index have the same `f`-value. -/
theorem eq_of_blockIdx_eq (f : α → β) {x y : α} (hxy : blockIdx f x = blockIdx f y) :
    f x = f y := by
  rcases le_total x y with hle | hle
  · exact eq_of_blockIdx_eq_le f hle hxy
  · exact (eq_of_blockIdx_eq_le f hle hxy.symm).symm

/-- If `f` is constant on the closed interval `[x, y]`, then `x` and `y` have the same block index.
-/
theorem blockIdx_eq_of_const_le (f : α → β) {x y : α} (hxy : x ≤ y)
    (hconst : ∀ z : α, x ≤ z → z ≤ y → f z = f x) :
    blockIdx f x = blockIdx f y := by
  classical
  simp only [blockIdx]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    have hle : (orderIsoFin α x).1 ≤ (orderIsoFin α y).1 := (orderIsoFin α).monotone hxy
    exact ⟨lt_of_lt_of_le hi.1 hle, hi.2⟩
  · intro hi
    refine ⟨?_, hi.2⟩
    by_contra hnot
    have hi1 : (orderIsoFin α x).1 ≤ i.1 := Nat.le_of_not_lt hnot
    let w1 : α := (orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩
    let w2 : α := (orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩
    have hw1_lo : x ≤ w1 := by
      rw [← (orderIsoFin α).le_iff_le]
      change (orderIsoFin α x).1 ≤ (orderIsoFin α w1).1
      simp only [w1, (orderIsoFin α).apply_symm_apply]
      exact hi1
    have hw1_hi : w1 ≤ y := by
      rw [← (orderIsoFin α).le_iff_le]
      change (orderIsoFin α w1).1 ≤ (orderIsoFin α y).1
      simp only [w1, (orderIsoFin α).apply_symm_apply]
      exact Nat.le_of_lt hi.1
    have hw2_lo : x ≤ w2 := by
      rw [← (orderIsoFin α).le_iff_le]
      change (orderIsoFin α x).1 ≤ (orderIsoFin α w2).1
      simp only [w2, (orderIsoFin α).apply_symm_apply]
      exact Nat.le_trans hi1 (Nat.le_succ _)
    have hw2_hi : w2 ≤ y := by
      rw [← (orderIsoFin α).le_iff_le]
      change (orderIsoFin α w2).1 ≤ (orderIsoFin α y).1
      simp only [w2, (orderIsoFin α).apply_symm_apply]
      exact hi.1
    exact hi.2 ((hconst w1 hw1_lo hw1_hi).trans (hconst w2 hw2_lo hw2_hi).symm)

/-- Every block index `a < numBlocks f` is realized by some element of a nonempty finite linear
order `α`. -/
theorem exists_blockIdx_eq [Nonempty α] (f : α → β) (a : ℕ) (ha : a < numBlocks f) :
    ∃ x : α, blockIdx f x = a := by
  classical
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  let ψ : ℕ → ℕ := fun k =>
    if hk : k < Fintype.card α then blockIdx f ((orderIsoFin α).symm ⟨k, hk⟩) else 0
  have hψ0 : ψ 0 = 0 := by
    simp only [ψ, dite_eq_left hpos, blockIdx]
    have hempty : Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
        i.1 < (orderIsoFin α ((orderIsoFin α).symm ⟨0, hpos⟩)).1 ∧
          f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
            f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩)) = ∅ := by
      ext i
      simp [(orderIsoFin α).apply_symm_apply]
    rw [hempty, Finset.card_empty]
  have hψ_step : ∀ k, k + 1 < Fintype.card α → ψ (k + 1) ≤ ψ k + 1 := by
    intro k hk1
    have hk : k < Fintype.card α := by omega
    simp only [ψ, dite_eq_left hk, dite_eq_left hk1, blockIdx]
    let S0 := Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
      i.1 < (orderIsoFin α ((orderIsoFin α).symm ⟨k, hk⟩)).1 ∧
        f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
          f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩))
    let S1 := Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
      i.1 < (orderIsoFin α ((orderIsoFin α).symm ⟨k + 1, hk1⟩)).1 ∧
        f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
          f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩))
    change S1.card ≤ S0.card + 1
    have hsub : S1 ⊆ insert ⟨k, by omega⟩ S0 := by
      intro i hi
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and,
        (orderIsoFin α).apply_symm_apply] at hi
      simp only [Finset.mem_insert, S0, Finset.mem_filter, Finset.mem_univ, true_and,
        (orderIsoFin α).apply_symm_apply]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi.1) with hlt | heq
      · right; exact ⟨hlt, hi.2⟩
      · left; ext; exact heq
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hψ_end : ψ (Fintype.card α - 1) = numBlocks f - 1 := by
    have hend : Fintype.card α - 1 < Fintype.card α := by omega
    simp only [ψ, dite_eq_left hend, blockIdx, numBlocks, numTransitions]
    have heq : Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
        i.1 < (orderIsoFin α ((orderIsoFin α).symm ⟨Fintype.card α - 1, hend⟩)).1 ∧
          f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
            f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩)) =
        Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
          f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
            f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, (orderIsoFin α).apply_symm_apply]
      exact ⟨fun h => h.2, fun h => ⟨i.2, h⟩⟩
    rw [heq]
    omega
  have hIVT : ∀ m b, m < Fintype.card α → b ≤ ψ m → ∃ k ≤ m, ψ k = b := by
    intro m
    induction m with
    | zero =>
      intro b _ hb
      rw [hψ0] at hb
      exact ⟨0, le_rfl, by rw [hψ0]; omega⟩
    | succ m ih =>
      intro b hm hb
      have hstepm := hψ_step m hm
      rcases le_or_gt b (ψ m) with hle | hgt
      · obtain ⟨k, hk, hψk⟩ := ih b (by omega) hle
        exact ⟨k, by omega, hψk⟩
      · exact ⟨m + 1, le_rfl, by omega⟩
  have ha_le : a ≤ ψ (Fintype.card α - 1) := by omega
  obtain ⟨k, hk_le, hψk⟩ := hIVT (Fintype.card α - 1) a (by omega) ha_le
  have hk_lt : k < Fintype.card α := by omega
  refine ⟨(orderIsoFin α).symm ⟨k, hk_lt⟩, ?_⟩
  simpa [ψ, dite_eq_left hk_lt] using hψk

end Blocks

/-! ### Exact complexity characterization: `D^comp(f) = ⌈log₂ μ(f)⌉` -/

section Characterization

variable {α β : Type*} [LinearOrder α] [Fintype α]

/-- Splitting a nonempty finite subset of a linear order at its median divides the remaining
elements into halves of sizes `T.card / 2` and `T.card - 1 - T.card / 2`. -/
private lemma exists_split_finset_card {γ : Type*} [LinearOrder γ] (T : Finset γ)
    (hT : 0 < T.card) :
    ∃ m ∈ T,
      (T.filter (· < m)).card = T.card / 2 ∧
      (T.filter (m < ·)).card = T.card - 1 - T.card / 2 := by
  let e : Fin T.card ≃o T := T.orderIsoOfFin rfl
  let k : Fin T.card := ⟨T.card / 2, Nat.div_lt_self hT (by decide)⟩
  refine ⟨(e k).1, (e k).2, ?_, ?_⟩
  · let f : Fin (T.card / 2) → γ := fun i => (e ⟨i.1, by omega⟩).1
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h1 : (⟨a.1, by omega⟩ : Fin T.card) = ⟨b.1, by omega⟩ :=
        e.injective (Subtype.ext hab)
      exact Fin.ext (Fin.mk.inj h1)
    have himg : T.filter (· < (e k).1) = Finset.univ.image f := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hlt⟩
        let j : Fin T.card := e.symm ⟨x, hx⟩
        have hj : j < k := by
          rw [← e.lt_iff_lt, e.apply_symm_apply]
          exact hlt
        refine ⟨⟨j.1, hj⟩, ?_⟩
        simp only [f]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      · rintro ⟨i, rfl⟩
        refine ⟨(e ⟨i.1, by omega⟩).2, ?_⟩
        exact e.lt_iff_lt.mpr i.2
    rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  · let g : Fin (T.card - 1 - T.card / 2) → γ :=
      fun i => (e ⟨T.card / 2 + 1 + i.1, by omega⟩).1
    have hg_inj : Function.Injective g := by
      intro a b hab
      have h1 : (⟨T.card / 2 + 1 + a.1, by omega⟩ : Fin T.card) =
          ⟨T.card / 2 + 1 + b.1, by omega⟩ :=
        e.injective (Subtype.ext hab)
      have h2 := Fin.mk.inj h1
      exact Fin.ext (by omega)
    have himg : T.filter ((e k).1 < ·) = Finset.univ.image g := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hlt⟩
        let j : Fin T.card := e.symm ⟨x, hx⟩
        have hj : k < j := by
          rw [← e.lt_iff_lt, e.apply_symm_apply]
          exact hlt
        have hj1 : T.card / 2 < j.1 := hj
        have hj2 : j.1 < T.card := j.2
        refine ⟨⟨j.1 - (T.card / 2 + 1), by omega⟩, ?_⟩
        simp only [g]
        have hidx : (⟨T.card / 2 + 1 + (j.1 - (T.card / 2 + 1)), by omega⟩ : Fin T.card) = j := by
          apply Fin.ext
          dsimp
          omega
        rw [hidx]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      · rintro ⟨i, rfl⟩
        refine ⟨(e ⟨T.card / 2 + 1 + i.1, by omega⟩).2, ?_⟩
        exact e.lt_iff_lt.mpr (show T.card / 2 < T.card / 2 + 1 + i.1 by omega)
    rw [himg, Finset.card_image_of_injective _ hg_inj, Finset.card_fin]

private lemma interval_const_of_no_transitions (f : α → β) (a b : ℕ) (hab : a ≤ b)
    (hb : b < Fintype.card α)
    (hcard : (open Classical in Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
      a ≤ i.1 ∧ i.1 < b ∧
        f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
          f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩))).card = 0) :
    ∀ (k : ℕ) (_hak : a ≤ k) (_hkb : k ≤ b),
      f ((orderIsoFin α).symm ⟨k, by omega⟩) = f ((orderIsoFin α).symm ⟨a, by omega⟩) := by
  classical
  intro k
  induction k with
  | zero =>
    intro hak _
    have ha0 : a = 0 := by omega
    subst ha0
    rfl
  | succ k ihk =>
    intro hak hkb
    by_cases hk : a ≤ k
    · have hne : ¬ (f ((orderIsoFin α).symm ⟨k, by omega⟩) ≠
          f ((orderIsoFin α).symm ⟨k + 1, by omega⟩)) := by
        intro hne
        have hmem : (⟨k, by omega⟩ : Fin (Fintype.card α - 1)) ∈
            Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
              a ≤ i.1 ∧ i.1 < b ∧
                f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
                  f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hk, by omega, hne⟩
        rw [Finset.card_eq_zero] at hcard
        rw [hcard] at hmem
        exact Finset.notMem_empty _ hmem
      push Not at hne
      exact hne.symm.trans (ihk hk (by omega))
    · have hka : k + 1 = a := by omega
      simp only [hka]

/-- Any interval `[a, b]` containing at most `2 ^ d` monochromatic blocks of `f` admits a
comparison decision tree of depth at most `d` agreeing with `f` on `[a, b]`. -/
theorem exists_comparisonTree_of_interval (f : α → β) (a b : ℕ) (hab : a ≤ b)
    (hb : b < Fintype.card α) (d : ℕ)
    (hblocks : 1 + (open Classical in Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
      a ≤ i.1 ∧ i.1 < b ∧
        f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
          f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩))).card ≤ 2 ^ d) :
    ∃ t : ComparisonTree α β, t.depth ≤ d ∧
      ∀ x : α, a ≤ (orderIsoFin α x).1 → (orderIsoFin α x).1 ≤ b → t.eval x = f x := by
  classical
  induction d generalizing a b with
  | zero =>
    have hcard : (Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
        a ≤ i.1 ∧ i.1 < b ∧
          f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
            f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩))).card = 0 := by
      simp only [pow_zero] at hblocks
      omega
    refine ⟨ComparisonTree.leaf (f ((orderIsoFin α).symm ⟨a, by omega⟩)),
        by simp, ?_⟩
    intro x hxa hxb
    simp only [ComparisonTree.eval_leaf]
    have hx := interval_const_of_no_transitions f a b hab hb hcard (orderIsoFin α x).1 hxa hxb
    have hsymm : (orderIsoFin α).symm ⟨(orderIsoFin α x).1, by omega⟩ = x := by
      simp only [Fin.eta, OrderIso.symm_apply_apply]
    rw [hsymm] at hx
    exact hx.symm
  | succ d ih =>
    set T := Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
      a ≤ i.1 ∧ i.1 < b ∧
        f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
          f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩))
    by_cases hT : T.card = 0
    · refine ⟨ComparisonTree.leaf (f ((orderIsoFin α).symm ⟨a, by omega⟩)),
        by simp, ?_⟩
      intro x hxa hxb
      simp only [ComparisonTree.eval_leaf]
      have hx := interval_const_of_no_transitions f a b hab hb hT (orderIsoFin α x).1 hxa hxb
      have hsymm : (orderIsoFin α).symm ⟨(orderIsoFin α x).1, by omega⟩ = x := by
        simp only [Fin.eta, OrderIso.symm_apply_apply]
      rw [hsymm] at hx
      exact hx.symm
    · have hTpos : 0 < T.card := Nat.pos_of_ne_zero hT
      obtain ⟨m, hm, hlo_card, hhi_card⟩ := exists_split_finset_card T hTpos
      have hm_prop : a ≤ m.1 ∧ m.1 < b := by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact ⟨hm.1, hm.2.1⟩
      have hlo_eq : Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
          a ≤ i.1 ∧ i.1 < m.1 ∧
            f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
              f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩)) = T.filter (· < m) := by
        ext i
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        constructor
        · rintro ⟨ha, hlt, hne⟩
          exact ⟨⟨ha, by omega, hne⟩, hlt⟩
        · rintro ⟨⟨ha, _, hne⟩, hlt⟩
          exact ⟨ha, hlt, hne⟩
      have hhi_eq : Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
          m.1 + 1 ≤ i.1 ∧ i.1 < b ∧
            f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
              f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩)) = T.filter (m < ·) := by
        ext i
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        constructor
        · rintro ⟨hm1, hlt, hne⟩
          exact ⟨⟨by omega, hlt, hne⟩, by omega⟩
        · rintro ⟨⟨_, hlt, hne⟩, hmlt⟩
          exact ⟨by omega, hlt, hne⟩
      have hT_le : 1 + T.card ≤ 2 ^ (d + 1) := hblocks
      rw [Nat.pow_succ] at hT_le
      have hlo_blocks : 1 + (Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
          a ≤ i.1 ∧ i.1 < m.1 ∧
            f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
              f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩))).card ≤ 2 ^ d := by
        rw [hlo_eq, hlo_card]
        omega
      have hhi_blocks : 1 + (Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
          m.1 + 1 ≤ i.1 ∧ i.1 < b ∧
            f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
              f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩))).card ≤ 2 ^ d := by
        rw [hhi_eq, hhi_card]
        omega
      obtain ⟨lo, hlo_depth, hlo_eval⟩ := ih a m.1 hm_prop.1 (by omega) hlo_blocks
      obtain ⟨hi, hhi_depth, hhi_eval⟩ := ih (m.1 + 1) b (by omega) hb hhi_blocks
      let thr : α := (orderIsoFin α).symm ⟨m.1 + 1, by omega⟩
      refine ⟨ComparisonTree.node thr lo hi, ?_, ?_⟩
      · simp only [ComparisonTree.depth_node]
        omega
      · intro x hxa hxb
        simp only [ComparisonTree.eval_node]
        have hcmp : thr ≤ x ↔ m.1 + 1 ≤ (orderIsoFin α x).1 := by
          rw [← (orderIsoFin α).le_iff_le]
          simp only [thr, OrderIso.apply_symm_apply, Fin.le_def]
        by_cases h : thr ≤ x
        · simp only [h, ↓reduceIte]
          exact hhi_eval x (hcmp.mp h) hxb
        · simp only [h, ↓reduceIte]
          have h' : (orderIsoFin α x).1 ≤ m.1 := by
            rw [hcmp] at h
            omega
          exact hlo_eval x hxa h'

/-- Every comparison decision tree computing `f` has at least `numBlocks f` leaves. -/
theorem numBlocks_le_leafCount_of_computes [Nonempty α] (f : α → β) (t : ComparisonTree α β)
    (ht : t.Computes f) : numBlocks f ≤ t.leafCount := by
  classical
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  let T := Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
    f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
      f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩))
  let B : Finset (Fin (Fintype.card α)) :=
    insert ⟨0, hpos⟩ (T.image (fun i : Fin (Fintype.card α - 1) => ⟨i.1 + 1, by omega⟩))
  have hB_card : numBlocks f = B.card := by
    have hnot : (⟨0, hpos⟩ : Fin (Fintype.card α)) ∉
        T.image (fun i : Fin (Fintype.card α - 1) =>
          (⟨i.1 + 1, by omega⟩ : Fin (Fintype.card α))) := by
      simp [Fin.ext_iff]
    have hinj_img : Function.Injective
        (fun i : Fin (Fintype.card α - 1) => (⟨i.1 + 1, by omega⟩ : Fin (Fintype.card α))) := by
      intro a b h
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj_img]
    change 1 + T.card = T.card + 1
    omega
  have hcov : ∀ k : Fin (Fintype.card α),
      ∃ idx : Fin t.leafSets.length, (orderIsoFin α).symm k ∈ t.leafSets[idx] := by
    intro k
    obtain ⟨S, hS, hx⟩ := t.leafSets_cover ((orderIsoFin α).symm k)
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hS
    exact ⟨⟨idx, hidx⟩, hx⟩
  let g : Fin (Fintype.card α) → Fin t.leafSets.length := fun k => Classical.choose (hcov k)
  have hg : ∀ k, (orderIsoFin α).symm k ∈ t.leafSets[g k] :=
    fun k => Classical.choose_spec (hcov k)
  have hinj : Set.InjOn g B := by
    intro k₁ hk₁ k₂ hk₂ hge
    by_contra hne
    suffices h : ∀ a b : Fin (Fintype.card α), a ∈ B → b ∈ B → g a = g b → a < b → False by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact h k₁ k₂ hk₁ hk₂ hge hlt
      · exact h k₂ k₁ hk₂ hk₁ hge.symm hlt
    intro a b _ hb hgab hab
    have hb0 : b ≠ ⟨0, hpos⟩ := by
      intro h0
      subst h0
      exact Fin.not_lt_zero a hab
    simp only [B, Finset.mem_insert, Finset.mem_image, hb0, false_or] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    let S := t.leafSets[g a]
    have hS : S ∈ t.leafSets := List.getElem_mem _
    have haS : (orderIsoFin α).symm a ∈ S := hg a
    have hbS : (orderIsoFin α).symm ⟨i.1 + 1, by omega⟩ ∈ S := by
      have h1 := hg ⟨i.1 + 1, by omega⟩
      have h2 : t.leafSets[g ⟨i.1 + 1, by omega⟩] = S :=
        (by rintro x _ rfl; rfl :
          ∀ x y : Fin t.leafSets.length, x = y → t.leafSets[x] = t.leafSets[y])
          _ _ hgab.symm
      rwa [h2] at h1
    have hle1 : (orderIsoFin α).symm a ≤ (orderIsoFin α).symm ⟨i.1, by omega⟩ :=
      (orderIsoFin α).symm.monotone (Fin.le_def.mpr (Nat.lt_succ_iff.mp hab))
    have hle2 : (orderIsoFin α).symm ⟨i.1, by omega⟩ ≤
        (orderIsoFin α).symm ⟨i.1 + 1, by omega⟩ :=
      (orderIsoFin α).symm.monotone (by simp [Fin.le_def])
    have hiS : (orderIsoFin α).symm ⟨i.1, by omega⟩ ∈ S :=
      (t.leafSets_ordConnected S hS).out haS hbS ⟨hle1, hle2⟩
    obtain ⟨z, hz⟩ := t.leafSets_mono f ht S hS
    have heq : f ((orderIsoFin α).symm ⟨i.1, by omega⟩) =
        f ((orderIsoFin α).symm ⟨i.1 + 1, by omega⟩) :=
      (hz _ hiS).trans (hz _ hbS).symm
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi heq
  have hcard : B.card ≤ (Finset.univ : Finset (Fin t.leafSets.length)).card :=
    Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
  rw [Finset.card_fin, t.leafSets_length] at hcard
  omega

/-- Every function on a nonempty finite linear order admits a comparison decision tree of depth at
most `⌈log₂ (numBlocks f)⌉`. -/
theorem exists_comparisonTree_computes [Nonempty α] (f : α → β) :
    ∃ t : ComparisonTree α β, t.Computes f ∧ t.depth ≤ Nat.clog 2 (numBlocks f) := by
  classical
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  have hblocks : 1 + (Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
      0 ≤ i.1 ∧ i.1 < Fintype.card α - 1 ∧
        f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
          f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩))).card ≤
      2 ^ Nat.clog 2 (numBlocks f) := by
    have hsub : (Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
        0 ≤ i.1 ∧ i.1 < Fintype.card α - 1 ∧
          f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
            f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩))).card ≤
        numTransitions f := by
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2.2
    have hclog : 1 + numTransitions f ≤ 2 ^ Nat.clog 2 (numBlocks f) :=
      Nat.le_pow_clog (by decide) (numBlocks f)
    omega
  obtain ⟨t, hdepth, heval⟩ :=
    exists_comparisonTree_of_interval f 0 (Fintype.card α - 1) (Nat.zero_le _) (by omega)
      (Nat.clog 2 (numBlocks f)) hblocks
  refine ⟨t, fun x => heval x (Nat.zero_le _) ?_, hdepth⟩
  have hx := (orderIsoFin α x).isLt
  omega

/-- **Exact characterization of comparison decision tree complexity**: for every function `f` on a
nonempty finite linear order `α`, the minimum comparison decision tree depth equals
`⌈log₂ (numBlocks f)⌉`. -/
theorem complexity_eq_clog_numBlocks [Nonempty α] (f : α → β) :
    ComparisonTree.complexity f = Nat.clog 2 (numBlocks f) := by
  apply le_antisymm
  · exact Nat.sInf_le (exists_comparisonTree_computes f)
  · refine le_csInf ?_ ?_
    · obtain ⟨t, ht, hd⟩ := exists_comparisonTree_computes f
      exact ⟨Nat.clog 2 (numBlocks f), t, ht, hd⟩
    · rintro d ⟨t, ht, hd⟩
      refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
      calc
        numBlocks f ≤ t.leafCount := numBlocks_le_leafCount_of_computes f t ht
        _ ≤ 2 ^ t.depth := t.leafCount_le_two_pow_depth
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd

/-- Comparison decision tree complexity is at most `⌈log₂ |α|⌉`. -/
theorem complexity_le_clog_card [Nonempty α] (f : α → β) :
    ComparisonTree.complexity f ≤ Nat.clog 2 (Fintype.card α) := by
  rw [complexity_eq_clog_numBlocks]
  exact Nat.clog_mono_right 2 (numBlocks_le_card f)

end Characterization

/-! ### Exact counting of Boolean functions by block count and maximum complexity -/

section Counting

variable {α : Type*} [LinearOrder α] [Fintype α] [Nonempty α]

/-- Exact count of Boolean functions on a nonempty finite linear order `α` having exactly `k`
maximal monochromatic blocks (`1 ≤ k ≤ |α|`): there are `2 * Nat.choose (|α| - 1) (k - 1)` such
functions. -/
theorem card_numBlocks_eq {k : ℕ} (hk1 : 1 ≤ k) (_hk2 : k ≤ Fintype.card α) :
    (Finset.univ.filter (fun f : α → Bool => numBlocks f = k)).card =
      2 * Nat.choose (Fintype.card α - 1) (k - 1) := by
  classical
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  let toFun (f : α → Bool) : Bool × Finset (Fin (Fintype.card α - 1)) :=
    (f ((orderIsoFin α).symm ⟨0, hpos⟩),
      Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
        f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
          f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩)))
  let gAux (b0 : Bool) (S : Finset (Fin (Fintype.card α - 1))) (m : ℕ) : Bool :=
    Nat.rec b0 (fun j acc =>
      if hj : j < Fintype.card α - 1 then
        if ⟨j, hj⟩ ∈ S then !acc else acc
      else false) m
  let invFun (p : Bool × Finset (Fin (Fintype.card α - 1))) : α → Bool :=
    fun x => gAux p.1 p.2 (orderIsoFin α x).1
  have hleft : ∀ f, invFun (toFun f) = f := by
    intro f
    funext x
    have hrec : ∀ m (hm : m < Fintype.card α),
        gAux (toFun f).1 (toFun f).2 m = f ((orderIsoFin α).symm ⟨m, hm⟩) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hm' : m < Fintype.card α - 1 := by omega
        have hm_lt : m < Fintype.card α := by omega
        change (if hj : m < Fintype.card α - 1 then
          if ⟨m, hj⟩ ∈ (toFun f).2 then !(gAux (toFun f).1 (toFun f).2 m)
          else gAux (toFun f).1 (toFun f).2 m else false) =
          f ((orderIsoFin α).symm ⟨m + 1, hm⟩)
        simp only [hm', ↓reduceDIte, ih hm_lt, toFun, Finset.mem_filter,
          Finset.mem_univ, true_and]
        cases f ((orderIsoFin α).symm ⟨m, hm_lt⟩) <;>
          cases f ((orderIsoFin α).symm ⟨m + 1, hm⟩) <;> rfl
    simpa [invFun] using hrec (orderIsoFin α x).1 (orderIsoFin α x).2
  have hright : ∀ p, toFun (invFun p) = p := by
    rintro ⟨b0, S⟩
    ext1
    · simp [toFun, invFun, gAux]
    · ext i
      simp only [toFun, invFun, Finset.mem_filter, Finset.mem_univ, true_and,
        OrderIso.apply_symm_apply]
      have hi : i.1 < Fintype.card α - 1 := i.2
      change (gAux b0 S i.1 ≠
        (if hj : i.1 < Fintype.card α - 1 then
          if ⟨i.1, hj⟩ ∈ S then !(gAux b0 S i.1) else gAux b0 S i.1
        else false)) ↔ i ∈ S
      simp only [hi, ↓reduceDIte, Fin.eta]
      by_cases hmem : i ∈ S <;> simp [hmem]
  have hcard : (Finset.univ.filter (fun f : α → Bool => numBlocks f = k)).card =
      ((Finset.univ : Finset Bool) ×ˢ
        (Finset.univ : Finset (Fin (Fintype.card α - 1))).powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun f _ => toFun f) ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_filter] at hf
      have hf' : 1 + numTransitions f = k := hf.2
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      have htr : (toFun f).2.card = numTransitions f := by
        simp only [toFun, numTransitions]
        congr 1
        ext i
        simp
      change (toFun f).2.card = k - 1
      omega
    · intro f₁ _ f₂ _ h
      have := congrArg invFun h
      rwa [hleft, hleft] at this
    · rintro ⟨b0, S⟩ hmem
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hmem
      refine ⟨invFun (b0, S), ?_, hright (b0, S)⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hS : (toFun (invFun (b0, S))).2 = S := congrArg Prod.snd (hright (b0, S))
      have htr : numTransitions (invFun (b0, S)) = (toFun (invFun (b0, S))).2.card := by
        simp only [toFun, numTransitions]
        congr 1
        ext i
        simp
      rw [numBlocks, htr, hS, hmem]
      omega
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_bool,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Characterization of Boolean functions achieving maximum comparison decision tree complexity
`n` on a linear order of size `2 ^ n` (`n ≥ 1`): `D^comp(f) = n ↔ 2 ^ (n - 1) < numBlocks f`. -/
theorem complexity_eq_max_iff {n : ℕ} (hn : 0 < n) (hcard : Fintype.card α = 2 ^ n)
    (f : α → Bool) :
    ComparisonTree.complexity f = n ↔ 2 ^ (n - 1) < numBlocks f := by
  rw [complexity_eq_clog_numBlocks f]
  have hle : Nat.clog 2 (numBlocks f) ≤ n := by
    have h1 := complexity_le_clog_card f
    rw [complexity_eq_clog_numBlocks, hcard, Nat.clog_pow _ _ (by decide)] at h1
    exact h1
  have hlt : Nat.clog 2 (numBlocks f) ≤ n - 1 ↔ numBlocks f ≤ 2 ^ (n - 1) :=
    Nat.clog_le_iff_le_pow (by decide)
  omega

/-- On any linear order `α` of size `2 ^ n` (`n ≥ 1`), exactly half of all Boolean functions
(`2 ^ (2 ^ n - 1)`) have maximum comparison decision tree complexity `n`. -/
theorem card_complexity_eq_max {n : ℕ} (hn : 0 < n) (hcard_α : Fintype.card α = 2 ^ n) :
    (Finset.univ.filter (fun f : α → Bool => ComparisonTree.complexity f = n)).card =
      2 ^ (2 ^ n - 1) := by
  classical
  let S := Finset.univ.filter (fun f : α → Bool => ComparisonTree.complexity f = n)
  let T := Finset.univ.filter (fun f : α → Bool => ComparisonTree.complexity f ≠ n)
  let flipOdd : (α → Bool) → (α → Bool) :=
    fun f x => if (orderIsoFin α x).1 % 2 = 1 then !(f x) else f x
  have hflip_invol : ∀ f, flipOdd (flipOdd f) = f := by
    intro f
    funext x
    dsimp [flipOdd]
    split_ifs <;> simp
  have htrans : ∀ f, numTransitions (flipOdd f) = (Fintype.card α - 1) - numTransitions f := by
    intro f
    have hiff : ∀ i : Fin (Fintype.card α - 1),
        (flipOdd f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
          flipOdd f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩)) ↔
        ¬ (f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
          f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩)) := by
      intro i
      dsimp [flipOdd]
      simp only [OrderIso.apply_symm_apply]
      have hmod : i.1 % 2 = 1 ↔ (i.1 + 1) % 2 ≠ 1 := by omega
      by_cases h1 : i.1 % 2 = 1
      · have h2 : (i.1 + 1) % 2 ≠ 1 := hmod.mp h1
        simp [h1, h2]
      · have h2 : (i.1 + 1) % 2 = 1 := by omega
        simp [h1, h2]
    have hcard : numTransitions (flipOdd f) + numTransitions f = Fintype.card α - 1 := by
      have h1 : numTransitions (flipOdd f) =
          (Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
            ¬ (f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
              f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩)))).card := by
        simp only [numTransitions]
        congr 1
        ext i
        simp [hiff i]
      have h2 : numTransitions f =
          (Finset.univ.filter (fun i : Fin (Fintype.card α - 1) =>
            f ((orderIsoFin α).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
              f ((orderIsoFin α).symm ⟨i.1 + 1, by have := i.2; omega⟩))).card := by
        simp only [numTransitions]
        congr 1
        ext i
        simp
      rw [h1, h2, add_comm, Finset.card_filter_add_card_filter_not]
      simp
    omega
  have hcomp_iff : ∀ f, ComparisonTree.complexity (flipOdd f) = n ↔
      ComparisonTree.complexity f ≠ n := by
    intro f
    simp only [ne_eq, complexity_eq_max_iff hn hcard_α]
    simp only [numBlocks, htrans f, hcard_α]
    have hle : numTransitions f ≤ 2 ^ n - 1 := by
      simpa [hcard_α] using numTransitions_le_card_sub_one f
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.pow_succ, mul_comm]
    have hpos_pow : 0 < 2 ^ (n - 1) := by positivity
    rw [hpow] at hle ⊢
    omega
  have hST : S.card = T.card := by
    refine Finset.card_bij (fun f _ => flipOdd f) ?_ ?_ ?_
    · intro f hf
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have h := hcomp_iff (flipOdd f)
      rw [hflip_invol] at h
      exact h.mp hf
    · intro f₁ _ f₂ _ h
      have := congrArg flipOdd h
      simpa [hflip_invol] using this
    · intro g hg
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact ⟨flipOdd g, (hcomp_iff g).mpr hg, hflip_invol g⟩
  have hsum : S.card + T.card = 2 ^ (2 ^ n) := by
    have huniv : (Finset.univ : Finset (α → Bool)).card = 2 ^ (2 ^ n) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcard_α]
    rw [← huniv]
    exact Finset.card_filter_add_card_filter_not _
  have hpow2 : 2 ^ (2 ^ n) = 2 * 2 ^ (2 ^ n - 1) := by
    have hpos : 0 < 2 ^ n := by positivity
    conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ, mul_comm]
  change S.card = 2 ^ (2 ^ n - 1)
  omega

end Counting

end CslibFrontier.Computability.DecisionTree.Comparison
