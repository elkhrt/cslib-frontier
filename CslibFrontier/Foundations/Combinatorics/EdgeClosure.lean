module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Edge-Deletion Subgraphs, Bridges, and Bridge Closure in Finite Multigraphs

This module develops edge deletion, connected component partitions, bridges, and the bridge closure
operator `edgeClosure` for finite multigraphs represented by endpoint maps `ends : E → Sym2 V`
from `Cslib.Multigraph`.

## Main definitions

* `CslibFrontier.Foundations.Combinatorics.EdgeClosure.deleteEdgesEnds` and `deleteEdgesGraph`:
  the multigraph and underlying simple graph obtained by deleting an edge set `S : Finset E`.
* `CslibFrontier.Foundations.Combinatorics.EdgeClosure.compFinset`, `compSet`, and `numComps`:
  connected components and component count of `G - S`.
* `CslibFrontier.Foundations.Combinatorics.EdgeClosure.IsBridgeIn` and `bridgesIn`: bridges of
  `G - S`.
* `CslibFrontier.Foundations.Combinatorics.EdgeClosure.edgeClosure`: the union of `S` with all
  bridges of `G - S`.

## Main results

* `CslibFrontier.Foundations.Combinatorics.EdgeClosure.connected_iff_numComps_eq_one`:
  connectivity of `G - S` characterized by having a single component.
* `CslibFrontier.Foundations.Combinatorics.EdgeClosure.sum_card_edgeCut_compSet_le`: the sum of
  edge-cut sizes over any family of components of `G - S` is at most `2 * #S`.
* `CslibFrontier.Foundations.Combinatorics.EdgeClosure.numComps_insert_of_bridge` and
  `numComps_union_bridges`: deleting a set `T` of bridges increases the component count by `#T`.
* `CslibFrontier.Foundations.Combinatorics.EdgeClosure.edgeClosure_mono` and `edgeClosure_idem`:
  monotonicity and idempotence of the bridge closure operator.
* `CslibFrontier.Foundations.Combinatorics.EdgeClosure.card_edgeClosure_le_two_mul`: in every
  4-edge-connected finite multigraph, the bridge closure of any edge set `S` has cardinality at
  most `2 * #S`.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics.EdgeClosure

open Finset Function
open Cslib

variable {V E : Type*}

/-- The multigraph obtained from `ends : E → Sym2 V` by deleting the edges in `S`. -/
def deleteEdgesEnds (ends : E → Sym2 V) (S : Finset E) : {e : E // e ∉ S} → Sym2 V :=
  fun e => ends e.1

/-- The underlying simple graph of `ends` after deleting the edges in `S`. -/
def deleteEdgesGraph (ends : E → Sym2 V) (S : Finset E) : SimpleGraph V :=
  Multigraph.toSimpleGraph (deleteEdgesEnds ends S)

/-- Adjacency in `deleteEdgesGraph ends S`. -/
theorem deleteEdgesGraph_adj {ends : E → Sym2 V} {S : Finset E} {u v : V} :
    (deleteEdgesGraph ends S).Adj u v ↔ u ≠ v ∧ ∃ e ∉ S, ends e = s(u, v) := by
  simp only [deleteEdgesGraph, Multigraph.toSimpleGraph_adj, deleteEdgesEnds, Subtype.exists,
    exists_prop]

/-- Deleting fewer edges yields a larger simple graph. -/
theorem deleteEdgesGraph_anti {ends : E → Sym2 V} {S₁ S₂ : Finset E} (h : S₁ ⊆ S₂) :
    deleteEdgesGraph ends S₂ ≤ deleteEdgesGraph ends S₁ := by
  intro u v huv
  rw [deleteEdgesGraph_adj] at huv ⊢
  obtain ⟨hne, e, he, hlink⟩ := huv
  exact ⟨hne, e, fun hm => he (h hm), hlink⟩

/-- Reachability is antimonotone in the set of deleted edges. -/
theorem reachable_of_subset {ends : E → Sym2 V} {S₁ S₂ : Finset E} (h : S₁ ⊆ S₂) {u v : V}
    (hr : (deleteEdgesGraph ends S₂).Reachable u v) :
    (deleteEdgesGraph ends S₁).Reachable u v :=
  hr.mono (deleteEdgesGraph_anti h)

/-- The surviving edges of `ends` in the edge cut of `A` after deleting `S`. -/
def graphCut [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (S : Finset E) (A : Finset V) : Finset E :=
  Multigraph.edgeCut ends A \ S

/-- Membership in `graphCut`. -/
theorem mem_graphCut [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} {S : Finset E} {A : Finset V} {e : E} :
    e ∈ graphCut ends S A ↔ e ∉ S ∧ ∃ v ∈ A, ∃ w ∈ Aᶜ, ends e = s(v, w) := by
  rw [graphCut, mem_sdiff, Multigraph.mem_edgeCut, and_comm]

/-- The connected component of `v` in `G - S` as a `Finset V`. -/
noncomputable def compFinset [Fintype V] (ends : E → Sym2 V) (S : Finset E) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w => (deleteEdgesGraph ends S).Reachable v w

/-- Membership in `compFinset`. -/
theorem mem_compFinset [Fintype V] {ends : E → Sym2 V} {S : Finset E} {v w : V} :
    w ∈ compFinset ends S v ↔ (deleteEdgesGraph ends S).Reachable v w := by
  classical
  simp [compFinset]

/-- Every vertex belongs to its own component. -/
theorem mem_compFinset_self [Fintype V] (ends : E → Sym2 V) (S : Finset E) (v : V) :
    v ∈ compFinset ends S v :=
  mem_compFinset.2 (SimpleGraph.Reachable.refl v)

/-- Every component is nonempty. -/
theorem compFinset_nonempty [Fintype V] (ends : E → Sym2 V) (S : Finset E) (v : V) :
    (compFinset ends S v).Nonempty :=
  ⟨v, mem_compFinset_self ends S v⟩

/-- Reachable vertices have the same component. -/
theorem compFinset_eq_of_mem [Fintype V] {ends : E → Sym2 V} {S : Finset E} {v w : V}
    (h : w ∈ compFinset ends S v) : compFinset ends S w = compFinset ends S v := by
  ext z
  simp only [mem_compFinset] at h ⊢
  exact ⟨fun hz => h.trans hz, fun hz => h.symm.trans hz⟩

/-- Distinct components are disjoint. -/
theorem disjoint_compFinset_of_ne [Fintype V] {ends : E → Sym2 V} {S : Finset E} {v w : V}
    (h : compFinset ends S v ≠ compFinset ends S w) :
    Disjoint (compFinset ends S v) (compFinset ends S w) := by
  rw [Finset.disjoint_left]
  intro z hzv hzw
  exact h ((compFinset_eq_of_mem hzv).symm.trans (compFinset_eq_of_mem hzw))

/-- A smaller deleted edge set yields larger connected components. -/
theorem compFinset_subset_of_subset [Fintype V] {ends : E → Sym2 V} {S₁ S₂ : Finset E}
    (h : S₁ ⊆ S₂) (v : V) :
    compFinset ends S₂ v ⊆ compFinset ends S₁ v := by
  intro w hw
  exact mem_compFinset.2 (reachable_of_subset h (mem_compFinset.1 hw))

/-- No surviving edge leaves a connected component of `G - S`. -/
theorem graphCut_compFinset_eq_empty [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (S : Finset E) (v : V) :
    graphCut ends S (compFinset ends S v) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_graphCut] at he
  obtain ⟨heS, a, ha, b, hb, hab⟩ := he
  have hne : a ≠ b := fun h => (Finset.mem_compl.1 hb) (h ▸ ha)
  have hadj : (deleteEdgesGraph ends S).Adj a b :=
    deleteEdgesGraph_adj.2 ⟨hne, e, heS, hab⟩
  exact (Finset.mem_compl.1 hb) (mem_compFinset.2 ((mem_compFinset.1 ha).trans hadj.reachable))

/-- Every edge in the full edge cut of a component of `G - S` must belong to `S`. -/
theorem edgeCut_compFinset_subset [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (S : Finset E) (v : V) :
    Multigraph.edgeCut ends (compFinset ends S v) ⊆ S := by
  classical
  intro e he
  by_contra heS
  have : e ∈ graphCut ends S (compFinset ends S v) := Finset.mem_sdiff.2 ⟨he, heS⟩
  rw [graphCut_compFinset_eq_empty] at this
  exact Finset.notMem_empty e this

/-- The finite set of all connected components of `G - S`. -/
@[expose] noncomputable def compSet [Fintype V] [DecidableEq V] (ends : E → Sym2 V)
    (S : Finset E) : Finset (Finset V) :=
  Finset.univ.image (compFinset ends S)

/-- The number of connected components of `G - S`. -/
noncomputable def numComps [Fintype V] [DecidableEq V] (ends : E → Sym2 V) (S : Finset E) : ℕ :=
  #(compSet ends S)

/-- Every component in `compSet` is nonempty. -/
theorem nonempty_of_mem_compSet [Fintype V] [DecidableEq V] {ends : E → Sym2 V} {S : Finset E}
    {C : Finset V} (hC : C ∈ compSet ends S) : C.Nonempty := by
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hC
  exact compFinset_nonempty ends S v

/-- Distinct elements of `compSet` are pairwise disjoint. -/
theorem pairwiseDisjoint_compSet [Fintype V] [DecidableEq V] (ends : E → Sym2 V) (S : Finset E) :
    (compSet ends S : Set (Finset V)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.1 hC₁
  obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.1 hC₂
  exact disjoint_compFinset_of_ne hne

/-- The connected components partition `Finset.univ`. -/
theorem biUnion_compSet [Fintype V] [DecidableEq V] (ends : E → Sym2 V) (S : Finset E) :
    (compSet ends S).biUnion id = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨compFinset ends S v, Finset.mem_image.2 ⟨v, Finset.mem_univ v, rfl⟩,
    mem_compFinset_self ends S v⟩

/-- The sum of component sizes equals `Fintype.card V`. -/
theorem sum_card_compSet [Fintype V] [DecidableEq V] (ends : E → Sym2 V) (S : Finset E) :
    ∑ C ∈ compSet ends S, #C = Fintype.card V := by
  have h := Finset.card_biUnion (s := compSet ends S) (t := id) (pairwiseDisjoint_compSet ends S)
  rw [biUnion_compSet, Finset.card_univ] at h
  simpa only [id_eq] using h.symm

/-- When `V` is nonempty, `numComps ends S ≥ 1`. -/
theorem one_le_numComps [Fintype V] [DecidableEq V] [Nonempty V] (ends : E → Sym2 V)
    (S : Finset E) : 1 ≤ numComps ends S := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact Finset.card_pos.2 ⟨compFinset ends S v, Finset.mem_image.2 ⟨v, Finset.mem_univ v, rfl⟩⟩

/-- `G - S` is connected iff it has a vertex and exactly one component. -/
theorem connected_iff_numComps_eq_one [Fintype V] [DecidableEq V] [Nonempty V]
    (ends : E → Sym2 V) (S : Finset E) :
    (deleteEdgesGraph ends S).Connected ↔ numComps ends S = 1 := by
  constructor
  · intro hconn
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hEq : compSet ends S = {compFinset ends S v₀} := by
      ext C
      simp only [compSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨w, rfl⟩
        exact compFinset_eq_of_mem (mem_compFinset.2 (hconn.preconnected v₀ w))
      · rintro rfl
        exact ⟨v₀, rfl⟩
    rw [numComps, hEq, Finset.card_singleton]
  · intro h1
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hv₀ : compFinset ends S v₀ ∈ compSet ends S :=
      Finset.mem_image.2 ⟨v₀, Finset.mem_univ v₀, rfl⟩
    have hEq : compSet ends S = {compFinset ends S v₀} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨hv₀, fun C hC => by
        by_contra hne
        have h2 : 2 ≤ #(compSet ends S) :=
          Finset.one_lt_card.2 ⟨C, hC, compFinset ends S v₀, hv₀, hne⟩
        rw [numComps] at h1
        omega⟩
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨v₀, fun w => ?_⟩
    have hw : compFinset ends S w ∈ compSet ends S :=
      Finset.mem_image.2 ⟨w, Finset.mem_univ w, rfl⟩
    rw [hEq, Finset.mem_singleton] at hw
    exact mem_compFinset.1 (hw ▸ mem_compFinset_self ends S w)

/-- Each edge `e` belongs to the edge cut of at most 2 pairwise-disjoint vertex sets. -/
theorem card_filter_mem_edgeCut_le_two [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) {𝒞 : Finset (Finset V)}
    (hdisj : (𝒞 : Set (Finset V)).PairwiseDisjoint id) (e : E) :
    #(𝒞.filter fun C => e ∈ Multigraph.edgeCut ends C) ≤ 2 := by
  obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) := by
    obtain ⟨a, b⟩ := ends e
    exact ⟨a, b, rfl⟩
  have hsub : (𝒞.filter fun C => e ∈ Multigraph.edgeCut ends C) ⊆
      (𝒞.filter fun C => a ∈ C) ∪ (𝒞.filter fun C => b ∈ C) := by
    intro C hC
    rw [Finset.mem_filter] at hC
    obtain ⟨v, hv, w, hw, hvw⟩ := Multigraph.mem_edgeCut.1 hC.2
    rw [hab, Sym2.eq_iff] at hvw
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hC.1, hv⟩
    · exact Or.inr ⟨hC.1, hv⟩
  have hle1 : ∀ x : V, #(𝒞.filter fun C => x ∈ C) ≤ 1 := by
    intro x
    refine Finset.card_le_one.2 fun C₁ h₁ C₂ h₂ => ?_
    rw [Finset.mem_filter] at h₁ h₂
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj h₁.1 h₂.1 hne) h₁.2 h₂.2
  calc
    #(𝒞.filter fun C => e ∈ Multigraph.edgeCut ends C)
      ≤ #((𝒞.filter fun C => a ∈ C) ∪ (𝒞.filter fun C => b ∈ C)) := Finset.card_le_card hsub
    _ ≤ #(𝒞.filter fun C => a ∈ C) + #(𝒞.filter fun C => b ∈ C) := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (hle1 a) (hle1 b)
    _ = 2 := rfl

/-- Sum of edge cuts over any subset `𝒞` of `compSet ends S` is at most `2 * #S`. -/
theorem sum_card_edgeCut_compSet_le [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (S : Finset E) {𝒞 : Finset (Finset V)} (h𝒞 : 𝒞 ⊆ compSet ends S) :
    ∑ C ∈ 𝒞, #(Multigraph.edgeCut ends C) ≤ 2 * #S := by
  classical
  have hsub : ∀ C ∈ 𝒞, Multigraph.edgeCut ends C ⊆ S := by
    intro C hC
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (h𝒞 hC)
    exact edgeCut_compFinset_subset ends S v
  have hdisj : (𝒞 : Set (Finset V)).PairwiseDisjoint id :=
    (pairwiseDisjoint_compSet ends S).subset (Finset.coe_subset.2 h𝒞)
  calc
    ∑ C ∈ 𝒞, #(Multigraph.edgeCut ends C)
      = ∑ C ∈ 𝒞, ∑ e ∈ S, if e ∈ Multigraph.edgeCut ends C then 1 else 0 := by
          refine Finset.sum_congr rfl fun C hC => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext e
          simp only [Finset.mem_filter]
          exact ⟨fun he => ⟨hsub C hC he, he⟩, fun h => h.2⟩
    _ = ∑ e ∈ S, ∑ C ∈ 𝒞, if e ∈ Multigraph.edgeCut ends C then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ S, #(𝒞.filter fun C => e ∈ Multigraph.edgeCut ends C) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ _e ∈ S, 2 := Finset.sum_le_sum fun e _ => card_filter_mem_edgeCut_le_two ends hdisj e
    _ = 2 * #S := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private theorem reachable_insert_or_of_walk [DecidableEq E] {ends : E → Sym2 V} {S : Finset E}
    {e : E} {u v : V} (he : ends e = s(u, v)) :
    ∀ {a b : V}, (deleteEdgesGraph ends S).Walk a b →
      (deleteEdgesGraph ends (insert e S)).Reachable a b ∨
      ((deleteEdgesGraph ends (insert e S)).Reachable a u ∨
        (deleteEdgesGraph ends (insert e S)).Reachable a v) ∧
      ((deleteEdgesGraph ends (insert e S)).Reachable u b ∨
        (deleteEdgesGraph ends (insert e S)).Reachable v b)
  | a, _, .nil => Or.inl (SimpleGraph.Reachable.refl a)
  | a, b, .cons (v := c) hac w => by
      have hstep : (deleteEdgesGraph ends (insert e S)).Adj a c ∨
          (a = u ∧ c = v) ∨ (a = v ∧ c = u) := by
        rw [deleteEdgesGraph_adj] at hac
        obtain ⟨hne, e', he'S, he'link⟩ := hac
        by_cases hEq : e' = e
        · subst hEq
          have hpair : s(a, c) = s(u, v) := he'link.symm.trans he
          exact Or.inr (Sym2.eq_iff.1 hpair)
        · exact Or.inl (deleteEdgesGraph_adj.2
            ⟨hne, e', by simp [Finset.mem_insert, hEq, he'S], he'link⟩)
      have ih := reachable_insert_or_of_walk he w
      rcases hstep with hadj | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hcb | ⟨hcu, hub⟩
        · exact Or.inl (hadj.reachable.trans hcb)
        · exact Or.inr ⟨hcu.imp (hadj.reachable.trans ·) (hadj.reachable.trans ·), hub⟩
      · rcases ih with hvb | ⟨-, hub⟩
        · exact Or.inr ⟨Or.inl (SimpleGraph.Reachable.refl _), Or.inr hvb⟩
        · exact Or.inr ⟨Or.inl (SimpleGraph.Reachable.refl _), hub⟩
      · rcases ih with hub | ⟨-, hub⟩
        · exact Or.inr ⟨Or.inr (SimpleGraph.Reachable.refl _), Or.inl hub⟩
        · exact Or.inr ⟨Or.inr (SimpleGraph.Reachable.refl _), hub⟩

/-- An edge `e` is a bridge in `G - S` if `e ∉ S` and deleting `e` disconnects its endpoints. -/
@[expose] def IsBridgeIn [DecidableEq E] (ends : E → Sym2 V) (S : Finset E) (e : E) : Prop :=
  e ∉ S ∧ ∃ u v, ends e = s(u, v) ∧ ¬ (deleteEdgesGraph ends (insert e S)).Reachable u v

/-- Removing an edge `e ∉ S` splits its component in `G - S` into the union of the components of
its endpoints in `G - (insert e S)`. -/
theorem compFinset_eq_union_of_notMem [Fintype V] [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} {S : Finset E} {e : E} {u v : V}
    (heS : e ∉ S) (he : ends e = s(u, v)) :
    compFinset ends S u =
      compFinset ends (insert e S) u ∪ compFinset ends (insert e S) v := by
  ext w
  simp only [Finset.mem_union, mem_compFinset]
  constructor
  · intro hw
    obtain ⟨p⟩ := hw
    rcases reachable_insert_or_of_walk he p with hdirect | ⟨-, huv⟩
    · exact Or.inl hdirect
    · exact huv
  · intro hw
    rcases hw with huw | hvw
    · exact reachable_of_subset (Finset.subset_insert e S) huw
    · by_cases huv : u = v
      · subst huv
        exact reachable_of_subset (Finset.subset_insert e S) hvw
      · have hadj : (deleteEdgesGraph ends S).Adj u v :=
          deleteEdgesGraph_adj.2 ⟨huv, e, heS, he⟩
        exact hadj.reachable.trans (reachable_of_subset (Finset.subset_insert e S) hvw)

/-- Removing an edge `e ∉ S` leaves every component not containing its endpoints unchanged. -/
theorem compFinset_insert_eq_of_notMem [Fintype V] [DecidableEq E] {ends : E → Sym2 V}
    {S : Finset E} {e : E} {u v w : V}
    (heS : e ∉ S) (he : ends e = s(u, v)) (hw : w ∉ compFinset ends S u) :
    compFinset ends (insert e S) w = compFinset ends S w := by
  ext z
  simp only [mem_compFinset]
  constructor
  · exact reachable_of_subset (Finset.subset_insert e S)
  · intro hrz
    obtain ⟨p⟩ := hrz
    rcases reachable_insert_or_of_walk he p with hdirect | ⟨hwuv, -⟩
    · exact hdirect
    · exfalso
      apply hw
      rw [mem_compFinset]
      rcases hwuv with hwu | hwv
      · exact (reachable_of_subset (Finset.subset_insert e S) hwu).symm
      · by_cases huv : u = v
        · subst huv
          exact (reachable_of_subset (Finset.subset_insert e S) hwv).symm
        · exact (deleteEdgesGraph_adj.2 ⟨huv, e, heS, he⟩).reachable.trans
            (reachable_of_subset (Finset.subset_insert e S) hwv).symm

/-- Deleting a bridge increases the number of connected components by exactly 1. -/
theorem numComps_insert_of_bridge [Fintype V] [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} {S : Finset E} {e : E} (hb : IsBridgeIn ends S e) :
    numComps ends (insert e S) = numComps ends S + 1 := by
  obtain ⟨heS, u, v, he, hnr⟩ := hb
  have hCuCv : compFinset ends (insert e S) u ≠ compFinset ends (insert e S) v := by
    intro hEq
    exact hnr (mem_compFinset.1 (hEq ▸ mem_compFinset_self ends (insert e S) v))
  have hCmem : compFinset ends S u ∈ compSet ends S :=
    Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩
  have hCu_not : compFinset ends (insert e S) u ∉
      (compSet ends S).erase (compFinset ends S u) := by
    intro hmem
    obtain ⟨hne, hmemS⟩ := Finset.mem_erase.1 hmem
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hmemS
    have hu : u ∈ compFinset ends S w := hw.symm ▸ mem_compFinset_self ends (insert e S) u
    exact hne (hw.symm.trans (compFinset_eq_of_mem hu).symm)
  have hCv_not : compFinset ends (insert e S) v ∉
      (compSet ends S).erase (compFinset ends S u) := by
    intro hmem
    obtain ⟨hne, hmemS⟩ := Finset.mem_erase.1 hmem
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hmemS
    have hv : v ∈ compFinset ends S w := hw.symm ▸ mem_compFinset_self ends (insert e S) v
    have hvu : v ∈ compFinset ends S u := by
      rw [compFinset_eq_union_of_notMem heS he]
      exact Finset.mem_union_right _ (mem_compFinset_self ends (insert e S) v)
    exact hne (hw.symm.trans ((compFinset_eq_of_mem hv).symm.trans (compFinset_eq_of_mem hvu)))
  have hEq : compSet ends (insert e S) =
      insert (compFinset ends (insert e S) u)
        (insert (compFinset ends (insert e S) v)
          ((compSet ends S).erase (compFinset ends S u))) := by
    ext D
    simp only [Finset.mem_insert, Finset.mem_erase, compSet, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨w, rfl⟩
      by_cases hw : w ∈ compFinset ends S u
      · rw [compFinset_eq_union_of_notMem heS he, Finset.mem_union] at hw
        rcases hw with hwu | hwv
        · exact Or.inl (compFinset_eq_of_mem hwu)
        · exact Or.inr (Or.inl (compFinset_eq_of_mem hwv))
      · refine Or.inr (Or.inr ⟨?_, w, ?_⟩)
        · intro hEq'
          exact hw (hEq' ▸ mem_compFinset_self ends (insert e S) w)
        · exact (compFinset_insert_eq_of_notMem heS he hw).symm
    · rintro (rfl | rfl | ⟨hne, w, rfl⟩)
      · exact ⟨u, rfl⟩
      · exact ⟨v, rfl⟩
      · have hw : w ∉ compFinset ends S u := fun hmem => hne (compFinset_eq_of_mem hmem)
        exact ⟨w, compFinset_insert_eq_of_notMem heS he hw⟩
  rw [numComps, hEq, Finset.card_insert_of_notMem (by simp [hCuCv, hCu_not]),
    Finset.card_insert_of_notMem hCv_not, Finset.card_erase_of_mem hCmem]
  have hpos : 1 ≤ #(compSet ends S) := Finset.card_pos.2 ⟨compFinset ends S u, hCmem⟩
  rw [numComps]
  omega

/-- The set of all bridges in `G - S`. -/
noncomputable def bridgesIn [Fintype E] [DecidableEq E] (ends : E → Sym2 V)
    (S : Finset E) : Finset E := by
  classical
  exact Finset.univ.filter (IsBridgeIn ends S)

/-- Membership in `bridgesIn`. -/
theorem mem_bridgesIn [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {S : Finset E} {e : E} :
    e ∈ bridgesIn ends S ↔ IsBridgeIn ends S e := by
  classical
  simp [bridgesIn]

/-- `bridgesIn ends S` is disjoint from `S`. -/
theorem disjoint_bridgesIn [Fintype E] [DecidableEq E] (ends : E → Sym2 V) (S : Finset E) :
    Disjoint S (bridgesIn ends S) := by
  rw [Finset.disjoint_right]
  intro e he
  exact (mem_bridgesIn.1 he).1

/-- Deleting any subset `T ⊆ bridgesIn ends S` increases the component count by `#T`. -/
theorem numComps_union_bridges [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (S : Finset E) {T : Finset E} (hT : T ⊆ bridgesIn ends S) :
    numComps ends (S ∪ T) = numComps ends S + #T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T heT ih =>
    have heB : IsBridgeIn ends S e := mem_bridgesIn.1 (hT (Finset.mem_insert_self e T))
    have hT' : T ⊆ bridgesIn ends S := fun x hx => hT (Finset.mem_insert_of_mem hx)
    have heST : e ∉ S ∪ T := by
      rw [Finset.mem_union]
      exact fun h => h.elim heB.1 heT
    have heB' : IsBridgeIn ends (S ∪ T) e := by
      obtain ⟨-, u, v, hlink, hnr⟩ := heB
      exact ⟨heST, u, v, hlink, fun hr =>
        hnr (reachable_of_subset (Finset.insert_subset_insert e Finset.subset_union_left) hr)⟩
    have hEq : S ∪ insert e T = insert e (S ∪ T) := by
      ext x
      simp [Finset.mem_union, Finset.mem_insert]
    rw [hEq, numComps_insert_of_bridge heB', ih hT', Finset.card_insert_of_notMem heT]
    omega

/-- The bridge closure of `S`: `S` together with all bridges of `G - S`. -/
@[expose] noncomputable def edgeClosure [Fintype E] [DecidableEq E] (ends : E → Sym2 V)
    (S : Finset E) : Finset E :=
  S ∪ bridgesIn ends S

/-- Membership in `edgeClosure`. -/
theorem mem_edgeClosure [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {S : Finset E} {e : E} :
    e ∈ edgeClosure ends S ↔ e ∈ S ∨ IsBridgeIn ends S e := by
  rw [edgeClosure, Finset.mem_union, mem_bridgesIn]

/-- `S ⊆ edgeClosure ends S`. -/
theorem subset_edgeClosure [Fintype E] [DecidableEq E] (ends : E → Sym2 V) (S : Finset E) :
    S ⊆ edgeClosure ends S :=
  Finset.subset_union_left

/-- Edge closure is monotone in `S`. -/
theorem edgeClosure_mono [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {S₁ S₂ : Finset E}
    (h : S₁ ⊆ S₂) : edgeClosure ends S₁ ⊆ edgeClosure ends S₂ := by
  intro e he
  rw [mem_edgeClosure] at he ⊢
  rcases he with he₁ | ⟨_, u, v, hlink, hnr⟩
  · exact Or.inl (h he₁)
  · by_cases he₂ : e ∈ S₂
    · exact Or.inl he₂
    · exact Or.inr ⟨he₂, u, v, hlink, fun hr =>
        hnr (reachable_of_subset (Finset.insert_subset_insert e h) hr)⟩

private theorem reachable_insert_bridge_of_reachable [DecidableEq E] {ends : E → Sym2 V}
    {S R : Finset E} (hSR : S ⊆ R) {e f : E} (heR : e ∉ R) (hef : e ≠ f)
    (hf : IsBridgeIn ends S f) {u v : V} (he : ends e = s(u, v))
    (hr : (deleteEdgesGraph ends (insert e R)).Reachable u v) :
    (deleteEdgesGraph ends (insert e (insert f R))).Reachable u v := by
  obtain ⟨-, x, y, hflink, hfnr⟩ := hf
  obtain ⟨p⟩ := hr
  have hcomm : insert f (insert e R) = insert e (insert f R) := Finset.insert_comm f e R
  rcases reachable_insert_or_of_walk hflink p with hdirect | ⟨huxy, hxyv⟩
  · rwa [hcomm] at hdirect
  · rw [hcomm] at huxy hxyv
    have hsub : insert f S ⊆ insert e (insert f R) := by
      intro z hz
      rw [Finset.mem_insert] at hz ⊢
      rcases hz with hzf | hzS
      · exact Or.inr (hzf ▸ Finset.mem_insert_self f R)
      · exact Or.inr (Finset.mem_insert_of_mem (hSR hzS))
    have hlift : ∀ {a b : V}, (deleteEdgesGraph ends (insert e (insert f R))).Reachable a b →
        (deleteEdgesGraph ends (insert f S)).Reachable a b := fun hab =>
      reachable_of_subset hsub hab
    have heS : e ∉ insert f S := by
      rw [Finset.mem_insert]
      exact fun h => h.elim hef (fun hS => heR (hSR hS))
    rcases huxy with hux | huy <;> rcases hxyv with hxv | hyv
    · exact hux.trans hxv
    · exfalso
      by_cases huv : u = v
      · exact hfnr ((hlift hux).symm.trans (huv ▸ (hlift hyv).symm))
      · have headj : (deleteEdgesGraph ends (insert f S)).Adj u v :=
          deleteEdgesGraph_adj.2 ⟨huv, e, heS, he⟩
        exact hfnr (((hlift hux).symm.trans headj.reachable).trans (hlift hyv).symm)
    · exfalso
      by_cases huv : u = v
      · exact hfnr ((hlift hxv).trans (huv ▸ (hlift huy)))
      · have headj : (deleteEdgesGraph ends (insert f S)).Adj v u :=
          deleteEdgesGraph_adj.2 ⟨Ne.symm huv, e, heS, he.trans Sym2.eq_swap⟩
        exact hfnr (((hlift hxv).trans headj.reachable).trans (hlift huy))
    · exact huy.trans hyv

/-- Edge closure is idempotent: `G - edgeClosure ends S` has no bridges. -/
theorem edgeClosure_idem [Fintype E] [DecidableEq E] (ends : E → Sym2 V) (S : Finset E) :
    edgeClosure ends (edgeClosure ends S) = edgeClosure ends S := by
  apply Finset.Subset.antisymm _ (subset_edgeClosure ends _)
  intro e he
  rw [mem_edgeClosure] at he
  rcases he with hecl | ⟨hecl, u, v, hlink, hnr⟩
  · exact hecl
  · exfalso
    have heS : e ∉ S := fun h => hecl (subset_edgeClosure ends S h)
    have hreach : (deleteEdgesGraph ends (insert e S)).Reachable u v := by
      by_contra hnrS
      exact hecl (mem_edgeClosure.2 (Or.inr ⟨heS, u, v, hlink, hnrS⟩))
    have hstep : ∀ T : Finset E, T ⊆ bridgesIn ends S → e ∉ T →
        (deleteEdgesGraph ends (insert e (S ∪ T))).Reachable u v := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _ _
        simpa using hreach
      | @insert f T hfT ih =>
        intro hT heins
        have hfB : IsBridgeIn ends S f := mem_bridgesIn.1 (hT (Finset.mem_insert_self f T))
        have hT' : T ⊆ bridgesIn ends S := fun z hz => hT (Finset.mem_insert_of_mem hz)
        have hef : e ≠ f := fun h => heins (h ▸ Finset.mem_insert_self f T)
        have heT : e ∉ T := fun h => heins (Finset.mem_insert_of_mem h)
        have heST : e ∉ S ∪ T := by
          rw [Finset.mem_union]
          exact fun h => h.elim heS heT
        have hEq : S ∪ insert f T = insert f (S ∪ T) := by
          ext z
          simp [Finset.mem_union, Finset.mem_insert]
        rw [hEq]
        exact reachable_insert_bridge_of_reachable Finset.subset_union_left heST hef hfB hlink
          (ih hT' heT)
    have heB : e ∉ bridgesIn ends S := fun h => hecl (Finset.mem_union_right S h)
    exact hnr (hstep (bridgesIn ends S) Finset.Subset.rfl heB)

/-- On every 4-edge-connected finite multigraph, the bridge closure of any edge set `S` satisfies
`#(edgeClosure ends S) ≤ 2 * #S`. -/
theorem card_edgeClosure_le_two_mul [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Nonempty V] {ends : E → Sym2 V}
    (h4 : ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → 4 ≤ #(Multigraph.edgeCut ends A))
    (S : Finset E) :
    #(edgeClosure ends S) ≤ 2 * #S := by
  let B := bridgesIn ends S
  have hcard : #(edgeClosure ends S) = #S + #B :=
    Finset.card_union_of_disjoint (disjoint_bridgesIn ends S)
  rw [hcard]
  by_cases hB : #B = 0
  · omega
  · have hm : 2 ≤ numComps ends (edgeClosure ends S) := by
      have h1 := one_le_numComps ends S
      have h2 := numComps_union_bridges ends S (T := B) Finset.Subset.rfl
      change numComps ends (edgeClosure ends S) = numComps ends S + #B at h2
      omega
    have h4C : ∀ C ∈ compSet ends (edgeClosure ends S), 4 ≤ #(Multigraph.edgeCut ends C) := by
      intro C hC
      refine h4 C (nonempty_of_mem_compSet hC) ?_
      intro hU
      have hother : ∃ C' ∈ compSet ends (edgeClosure ends S), C' ≠ C := by
        obtain ⟨C₁, h₁, C₂, h₂, hne⟩ := Finset.one_lt_card.1 (by rwa [numComps] at hm)
        by_cases h1C : C₁ = C
        · exact ⟨C₂, h₂, h1C ▸ hne.symm⟩
        · exact ⟨C₁, h₁, h1C⟩
      obtain ⟨C', hC', hne'⟩ := hother
      have hdisj : Disjoint C C' :=
        pairwiseDisjoint_compSet ends (edgeClosure ends S) hC hC' hne'.symm
      rw [hU] at hdisj
      obtain ⟨v, hv⟩ := nonempty_of_mem_compSet hC'
      exact Finset.disjoint_left.1 hdisj (Finset.mem_univ v) hv
    have hlow : 4 * numComps ends (edgeClosure ends S) ≤
        ∑ C ∈ compSet ends (edgeClosure ends S), #(Multigraph.edgeCut ends C) := by
      calc
        4 * numComps ends (edgeClosure ends S)
          = ∑ _C ∈ compSet ends (edgeClosure ends S), 4 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm, numComps]
        _ ≤ ∑ C ∈ compSet ends (edgeClosure ends S), #(Multigraph.edgeCut ends C) :=
              Finset.sum_le_sum h4C
    have hhigh := sum_card_edgeCut_compSet_le ends (edgeClosure ends S) Finset.Subset.rfl
    have hcomp := numComps_union_bridges ends S (T := B) Finset.Subset.rfl
    have h1 := one_le_numComps ends S
    rw [hcard] at hhigh
    change numComps ends (edgeClosure ends S) = numComps ends S + #B at hcomp
    omega

end CslibFrontier.Foundations.Combinatorics.EdgeClosure
