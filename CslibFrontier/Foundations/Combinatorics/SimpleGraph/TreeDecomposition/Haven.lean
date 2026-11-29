/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Subtree
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Max

/-!
# Havens and Treewidth Lower Bounds

A **haven of order `k`** in a simple graph `G` assigns to every finite vertex separator `X` of
cardinality strictly less than `k` a connected component `φ X` of the induced subgraph `G - X`,
subject to the monotonicity law `X ⊆ Y → φ Y ⊆ φ X`. Havens form a canonical dual obstruction to
small treewidth: every graph admitting a haven of order `k` has treewidth at least `k - 1`.

## Main definitions

* `SimpleGraph.IsHaven G k φ`: predicate asserting that `φ : Finset V → Set V` is a haven of
  order `k` in `G`.
* `SimpleGraph.HasHaven G k`: existential statement that `G` admits a haven of order `k`.

## Main results

* `SimpleGraph.IsHaven.mono_order` / `SimpleGraph.HasHaven.mono`: monotonicity of havens with
  respect to order.
* `SimpleGraph.IsHaven.nonempty`: every component assigned by a haven is nonempty.
* `SimpleGraph.IsHaven.disjoint`: the component `φ X` is disjoint from the separator `X`.
* `SimpleGraph.HasHaven.le_treewidth_add_one`: if a finite graph `G` admits a haven of order `k`,
  then `k ≤ G.treewidth + 1`.
-/

namespace SimpleGraph

universe uV

variable {V : Type uV} {G : SimpleGraph V}

/-- A haven of order `k` in a simple graph `G` assigns to each vertex set `X` of cardinality
strictly less than `k` a connected component `φ X` of `G - X`, monotonically:
`X ⊆ Y → φ Y ⊆ φ X`. -/
@[expose] public def IsHaven (G : SimpleGraph V) (k : ℕ) (φ : Finset V → Set V) : Prop :=
  (∀ X : Finset V, X.card < k →
    ∃ C : (G.induce (X : Set V)ᶜ).ConnectedComponent, φ X = Subtype.val '' C.supp) ∧
  (∀ X Y : Finset V, X ⊆ Y → Y.card < k → φ Y ⊆ φ X)

/-- `G` admits a haven of order `k`. -/
@[expose] public def HasHaven (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ φ : Finset V → Set V, IsHaven G k φ

/-- A haven of order `k₂` is also a haven of any smaller order `k₁ ≤ k₂`. -/
public theorem IsHaven.mono_order {k₁ k₂ : ℕ} {φ : Finset V → Set V}
    (h : IsHaven G k₂ φ) (hle : k₁ ≤ k₂) : IsHaven G k₁ φ :=
  ⟨fun X hX => h.1 X (lt_of_lt_of_le hX hle),
   fun X Y hXY hY => h.2 X Y hXY (lt_of_lt_of_le hY hle)⟩

/-- Existence of a haven is monotone downward in the order. -/
public theorem HasHaven.mono {k₁ k₂ : ℕ} (h : HasHaven G k₂) (hle : k₁ ≤ k₂) : HasHaven G k₁ :=
  let ⟨φ, hφ⟩ := h; ⟨φ, hφ.mono_order hle⟩

/-- Every component assigned by a haven of order `k` to a set `X` of size `< k` is nonempty. -/
public theorem IsHaven.nonempty {k : ℕ} {φ : Finset V → Set V}
    (h : IsHaven G k φ) {X : Finset V} (hX : X.card < k) : (φ X).Nonempty := by
  obtain ⟨C, hC⟩ := h.1 X hX
  rw [hC]
  exact C.nonempty_supp.image _

/-- The component `φ X` assigned by a haven is disjoint from the separator `X`. -/
public theorem IsHaven.disjoint {k : ℕ} {φ : Finset V → Set V}
    (h : IsHaven G k φ) {X : Finset V} (hX : X.card < k) : Disjoint (X : Set V) (φ X) := by
  obtain ⟨C, hC⟩ := h.1 X hX
  rw [hC, Set.disjoint_left]
  rintro x hx ⟨y, -, rfl⟩
  exact y.2 hx

/-- Haven lower bound on treewidth: if a finite simple graph `G` admits a haven of order `k`,
then `k ≤ G.treewidth + 1`. -/
public theorem HasHaven.le_treewidth_add_one [Finite V] {k : ℕ} (h : HasHaven G k) :
    k ≤ G.treewidth + 1 := by
  classical
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨m, R, hR⟩ := (SimpleGraph.treewidth_le_iff_exists_rooted (G := G)).1 le_rfl
  by_contra hlt
  push Not at hlt
  have hbag_lt : ∀ i : Fin (m + 1), (R.bag i).card < k := fun i => by
    have h1 := R.card_bag_le i
    omega
  let S : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun i => φ (R.bag i) ⊆ (R.subtreeVerts i : Set V)
  have h0 : (0 : Fin (m + 1)) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v _
    exact R.mem_subtreeVerts_zero v
  let i := S.max' ⟨0, h0⟩
  have hi_mem : i ∈ S := Finset.max'_mem S ⟨0, h0⟩
  have hi_sub : φ (R.bag i) ⊆ (R.subtreeVerts i : Set V) := (Finset.mem_filter.1 hi_mem).2
  obtain ⟨v, hv⟩ := hφ.nonempty (hbag_lt i)
  have hv_not_bag : v ∉ R.bag i := fun hmem =>
    Set.disjoint_left.1 (hφ.disjoint (hbag_lt i)) hmem hv
  obtain ⟨c, hc_child, hvc⟩ := R.exists_mem_children_of_mem_subtreeVerts (hi_sub hv) hv_not_bag
  have hparent : R.parent c = i := (R.mem_children.1 hc_child).2
  have hic : i < c := R.lt_of_mem_children hc_child
  let X : Finset V := R.bag i ∩ R.bag c
  have hXi : X ⊆ R.bag i := Finset.inter_subset_left
  have hXc : X ⊆ R.bag c := Finset.inter_subset_right
  have hX_lt : X.card < k := lt_of_le_of_lt (Finset.card_le_card hXi) (hbag_lt i)
  have hvX : v ∈ φ X := hφ.2 X (R.bag i) hXi (hbag_lt i) hv
  obtain ⟨C, hC⟩ := hφ.1 X hX_lt
  have hφX_sub : φ X ⊆ (R.subtreeVerts c : Set V) := by
    rw [hC] at hvX ⊢
    rcases hvX with ⟨v', hv'C, rfl⟩
    rintro _ ⟨w', hw'C, rfl⟩
    have hreach : (G.induce (X : Set V)ᶜ).Reachable v' w' :=
      SimpleGraph.ConnectedComponent.exact
        (((C.mem_supp_iff v').1 hv'C).trans ((C.mem_supp_iff w').1 hw'C).symm)
    obtain ⟨p⟩ := hreach
    suffices hwalk : ∀ {a b : {x : V // x ∈ (X : Set V)ᶜ}}
        (q : (G.induce (X : Set V)ᶜ).Walk a b),
        a.1 ∈ R.subtreeVerts c → a.1 ∉ R.bag i → b.1 ∈ R.subtreeVerts c ∧ b.1 ∉ R.bag i from
      (hwalk p hvc hv_not_bag).1
    intro a b q
    induction q with
    | nil => exact fun h1 h2 => ⟨h1, h2⟩
    | @cons x y z hadj q' ih =>
      intro hx_sub hx_not
      have hy_sub : y.1 ∈ R.subtreeVerts c :=
        R.mem_subtreeVerts_of_adj hx_sub (by rwa [hparent]) hadj
      have hy_not : y.1 ∉ R.bag i := fun hyi => by
        have hyc : y.1 ∈ R.bag c :=
          R.mem_bag_of_mem_subtreeVerts_of_mem_bag_parent hy_sub (by rwa [hparent])
        exact y.2 (Finset.mem_inter.2 ⟨hyi, hyc⟩)
      exact ih hy_sub hy_not
  have hc_sub : φ (R.bag c) ⊆ (R.subtreeVerts c : Set V) :=
    (hφ.2 X (R.bag c) hXc (hbag_lt c)).trans hφX_sub
  have hc_mem : c ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hc_sub⟩
  exact absurd (Finset.le_max' S c hc_mem) (not_le.2 hic)

end SimpleGraph
