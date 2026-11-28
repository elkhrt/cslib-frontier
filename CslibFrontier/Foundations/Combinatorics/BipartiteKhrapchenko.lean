module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Graphs and Khrapchenko's Graph Measure

Defines finite bipartite graphs, average left and right degrees, Khrapchenko's bipartite
graph measure `ψ(G) = avgDegLeft(G) * avgDegRight(G) = |E|² / (|A| · |B|)`, induced
subgraphs, edge filtering, and part swapping, together with subadditivity under vertex
partitions and low-degree vertex pruning.

## Main definitions

* `CslibFrontier.Foundations.Combinatorics.BipartiteGraph`: finite bipartite graph on vertex
  types `α` and `β`.
* `CslibFrontier.Foundations.Combinatorics.BipartiteGraph.graphMeasure`: Khrapchenko's
  bipartite graph measure `ψ(G)`.

## Main results

* `CslibFrontier.Foundations.Combinatorics.khrapchenko_subadditive` and
  `khrapchenko_subadditive_right`: subadditivity of `ψ(G)` under disjoint partitions of
  either vertex part.
* `CslibFrontier.Foundations.Combinatorics.minimal_degree_balancing` and
  `minimal_degree_balancing_right`: deleting a vertex of degree at most half the average
  degree of its part does not decrease `ψ(G)` or the part average degree.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics

open Finset

/-! ### Bipartite graphs and Khrapchenko's graph measure -/

/-- A finite bipartite graph with vertex parts `left ⊆ α`, `right ⊆ β`, and edge set
`edges ⊆ left ×ˢ right`. -/
@[ext]
structure BipartiteGraph (α β : Type*) where
  /-- Left vertex part. -/
  left : Finset α
  /-- Right vertex part. -/
  right : Finset β
  /-- Bipartite edges between `left` and `right`. -/
  edges : Finset (α × β)
  /-- Every edge starts in `left`. -/
  mem_left_of_mem_edges : ∀ {e}, e ∈ edges → e.1 ∈ left
  /-- Every edge ends in `right`. -/
  mem_right_of_mem_edges : ∀ {e}, e ∈ edges → e.2 ∈ right

namespace BipartiteGraph

variable {α β : Type*}

/-- The empty bipartite graph. -/
def empty : BipartiteGraph α β where
  left := ∅
  right := ∅
  edges := ∅
  mem_left_of_mem_edges h := by simp at h
  mem_right_of_mem_edges h := by simp at h

@[simp] theorem left_empty : (empty : BipartiteGraph α β).left = ∅ := by simp only [empty]
@[simp] theorem right_empty : (empty : BipartiteGraph α β).right = ∅ := by simp only [empty]
@[simp] theorem edges_empty : (empty : BipartiteGraph α β).edges = ∅ := by simp only [empty]

/-- Degree of a vertex `a` in the left part. -/
noncomputable def degLeft (G : BipartiteGraph α β) (a : α) : ℕ := by
  classical
  exact (G.edges.filter fun e => e.1 = a).card

/-- Degree of a vertex `b` in the right part. -/
noncomputable def degRight (G : BipartiteGraph α β) (b : β) : ℕ := by
  classical
  exact (G.edges.filter fun e => e.2 = b).card

theorem degLeft_eq_card_filter [DecidableEq α] (G : BipartiteGraph α β) (a : α) :
    G.degLeft a = (G.edges.filter fun e => e.1 = a).card := by
  classical
  simp only [degLeft]
  congr 1
  ext e
  simp

theorem degRight_eq_card_filter [DecidableEq β] (G : BipartiteGraph α β) (b : β) :
    G.degRight b = (G.edges.filter fun e => e.2 = b).card := by
  classical
  simp only [degRight]
  congr 1
  ext e
  simp

/-- Average degree of the left part: `|E| / |A|`. -/
noncomputable def avgDegLeft (G : BipartiteGraph α β) : ℝ :=
  (G.edges.card : ℝ) / G.left.card

/-- Average degree of the right part: `|E| / |B|`. -/
noncomputable def avgDegRight (G : BipartiteGraph α β) : ℝ :=
  (G.edges.card : ℝ) / G.right.card

theorem avgDegLeft_eq_div (G : BipartiteGraph α β) :
    G.avgDegLeft = (G.edges.card : ℝ) / G.left.card := by
  simp only [avgDegLeft]

theorem avgDegRight_eq_div (G : BipartiteGraph α β) :
    G.avgDegRight = (G.edges.card : ℝ) / G.right.card := by
  simp only [avgDegRight]

/-- Khrapchenko's bipartite graph measure:
`ψ(G) = avgdeg(G, A) * avgdeg(G, B)`. -/
noncomputable def graphMeasure (G : BipartiteGraph α β) : ℝ :=
  G.avgDegLeft * G.avgDegRight

theorem graphMeasure_eq_mul (G : BipartiteGraph α β) :
    G.graphMeasure = G.avgDegLeft * G.avgDegRight := by
  simp only [graphMeasure]

/-- Swap the two parts of a bipartite graph. -/
noncomputable def swap (G : BipartiteGraph α β) : BipartiteGraph β α := by
  classical
  exact
    { left := G.right
      right := G.left
      edges := G.edges.image Prod.swap
      mem_left_of_mem_edges := by
        intro e he
        rcases mem_image.1 he with ⟨p, hp, rfl⟩
        exact G.mem_right_of_mem_edges hp
      mem_right_of_mem_edges := by
        intro e he
        rcases mem_image.1 he with ⟨p, hp, rfl⟩
        exact G.mem_left_of_mem_edges hp }

@[simp] theorem swap_left (G : BipartiteGraph α β) : G.swap.left = G.right := by simp only [swap]
@[simp] theorem swap_right (G : BipartiteGraph α β) : G.swap.right = G.left := by simp only [swap]

theorem mem_swap_edges {G : BipartiteGraph α β} {e : β × α} :
    e ∈ G.swap.edges ↔ e.swap ∈ G.edges := by
  classical
  simp only [swap, mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro h
    exact ⟨e.swap, h, Prod.swap_swap e⟩

theorem swap_swap (G : BipartiteGraph α β) : G.swap.swap = G := by
  refine BipartiteGraph.ext rfl rfl ?_
  ext e
  simp only [mem_swap_edges, Prod.swap_swap]

theorem swap_edges_card (G : BipartiteGraph α β) : G.swap.edges.card = G.edges.card := by
  classical
  change (G.edges.image Prod.swap).card = G.edges.card
  exact card_image_of_injective G.edges Prod.swap_injective

theorem swap_degLeft (G : BipartiteGraph α β) (b : β) :
    G.swap.degLeft b = G.degRight b := by
  classical
  simp only [degLeft, degRight, swap]
  refine card_bij (fun e _ => e.swap) (fun e he => ?_) (fun _ _ _ _ h => Prod.swap_injective h)
    (fun p hp => ?_)
  · rcases mem_filter.1 he with ⟨he', h1⟩
    rcases mem_image.1 he' with ⟨p, hp, rfl⟩
    exact mem_filter.2 ⟨hp, h1⟩
  · rcases mem_filter.1 hp with ⟨hp', h2⟩
    exact ⟨p.swap, mem_filter.2 ⟨mem_image.2 ⟨p, hp', rfl⟩, h2⟩, Prod.swap_swap p⟩

theorem swap_degRight (G : BipartiteGraph α β) (a : α) :
    G.swap.degRight a = G.degLeft a := by
  classical
  simp only [degLeft, degRight, swap]
  refine card_bij (fun e _ => e.swap) (fun e he => ?_) (fun _ _ _ _ h => Prod.swap_injective h)
    (fun p hp => ?_)
  · rcases mem_filter.1 he with ⟨he', h2⟩
    rcases mem_image.1 he' with ⟨p, hp, rfl⟩
    exact mem_filter.2 ⟨hp, h2⟩
  · rcases mem_filter.1 hp with ⟨hp', h1⟩
    exact ⟨p.swap, mem_filter.2 ⟨mem_image.2 ⟨p, hp', rfl⟩, h1⟩, Prod.swap_swap p⟩

@[simp] theorem swap_avgDegLeft (G : BipartiteGraph α β) :
    G.swap.avgDegLeft = G.avgDegRight := by
  simp only [avgDegLeft, avgDegRight, swap_left, swap_edges_card]

@[simp] theorem swap_avgDegRight (G : BipartiteGraph α β) :
    G.swap.avgDegRight = G.avgDegLeft := by
  simp only [avgDegLeft, avgDegRight, swap_right, swap_edges_card]

@[simp] theorem swap_graphMeasure (G : BipartiteGraph α β) :
    G.swap.graphMeasure = G.graphMeasure := by
  simp only [graphMeasure, swap_avgDegLeft, swap_avgDegRight, mul_comm]

/-- The sum of left degrees equals the total number of edges. -/
theorem sum_degLeft_eq_card_edges (G : BipartiteGraph α β) :
    ∑ a ∈ G.left, G.degLeft a = G.edges.card := by
  classical
  simp only [degLeft]
  rw [← card_biUnion]
  · congr 1
    ext e
    simp only [mem_biUnion, mem_filter]
    exact ⟨fun ⟨_, _, he, _⟩ => he, fun he => ⟨e.1, G.mem_left_of_mem_edges he, he, rfl⟩⟩
  · intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    exact hne ((mem_filter.1 h₁).2.symm.trans (mem_filter.1 h₂).2)

/-- The sum of right degrees equals the total number of edges. -/
theorem sum_degRight_eq_card_edges (G : BipartiteGraph α β) :
    ∑ b ∈ G.right, G.degRight b = G.edges.card := by
  have h := G.swap.sum_degLeft_eq_card_edges
  rw [swap_edges_card, swap_left] at h
  simpa only [swap_degLeft] using h

/-- `avgDegLeft` agrees with the average of left vertex degrees. -/
theorem avgDegLeft_eq_sum_degLeft (G : BipartiteGraph α β) :
    G.avgDegLeft = (∑ a ∈ G.left, (G.degLeft a : ℝ)) / G.left.card := by
  rw [avgDegLeft, ← Nat.cast_sum, sum_degLeft_eq_card_edges]

/-- `avgDegRight` agrees with the average of right vertex degrees. -/
theorem avgDegRight_eq_sum_degRight (G : BipartiteGraph α β) :
    G.avgDegRight = (∑ b ∈ G.right, (G.degRight b : ℝ)) / G.right.card := by
  rw [avgDegRight, ← Nat.cast_sum, sum_degRight_eq_card_edges]

/-- Explicit closed form `ψ(G) = |E|² / (|A| * |B|)`. -/
theorem graphMeasure_eq_sq_div (G : BipartiteGraph α β) :
    G.graphMeasure = (G.edges.card : ℝ) ^ 2 / ((G.left.card : ℝ) * G.right.card) := by
  rw [graphMeasure, avgDegLeft, avgDegRight, div_mul_div_comm, sq]

theorem avgDegLeft_nonneg (G : BipartiteGraph α β) : 0 ≤ G.avgDegLeft := by
  rw [avgDegLeft]; positivity

theorem avgDegRight_nonneg (G : BipartiteGraph α β) : 0 ≤ G.avgDegRight := by
  rw [avgDegRight]; positivity

theorem graphMeasure_nonneg (G : BipartiteGraph α β) : 0 ≤ G.graphMeasure :=
  mul_nonneg G.avgDegLeft_nonneg G.avgDegRight_nonneg

@[simp] theorem avgDegLeft_empty : (empty : BipartiteGraph α β).avgDegLeft = 0 := by
  simp [avgDegLeft]

@[simp] theorem avgDegRight_empty : (empty : BipartiteGraph α β).avgDegRight = 0 := by
  simp [avgDegRight]

@[simp] theorem graphMeasure_empty : (empty : BipartiteGraph α β).graphMeasure = 0 := by
  simp [graphMeasure]

/-- Induced bipartite subgraph on subsets `A' ⊆ G.left` and `B' ⊆ G.right`. -/
noncomputable def induce (G : BipartiteGraph α β) (A' : Finset α) (B' : Finset β) :
    BipartiteGraph α β := by
  classical
  exact
    { left := G.left ∩ A'
      right := G.right ∩ B'
      edges := G.edges.filter fun e => e.1 ∈ A' ∧ e.2 ∈ B'
      mem_left_of_mem_edges := fun h =>
        mem_inter.2 ⟨G.mem_left_of_mem_edges (mem_filter.1 h).1, (mem_filter.1 h).2.1⟩
      mem_right_of_mem_edges := fun h =>
        mem_inter.2 ⟨G.mem_right_of_mem_edges (mem_filter.1 h).1, (mem_filter.1 h).2.2⟩ }

/-- Subgraph obtained by keeping only edges satisfying predicate `P`. -/
noncomputable def filterEdges (G : BipartiteGraph α β) (P : α × β → Prop) :
    BipartiteGraph α β := by
  classical
  exact
    { left := G.left
      right := G.right
      edges := G.edges.filter P
      mem_left_of_mem_edges := fun h => G.mem_left_of_mem_edges (mem_filter.1 h).1
      mem_right_of_mem_edges := fun h => G.mem_right_of_mem_edges (mem_filter.1 h).1 }

/-- Subgraph relation on bipartite graphs. -/
@[expose] def IsSubgraph (H G : BipartiteGraph α β) : Prop :=
  H.left ⊆ G.left ∧ H.right ⊆ G.right ∧ H.edges ⊆ G.edges

theorem IsSubgraph.refl (G : BipartiteGraph α β) : G.IsSubgraph G :=
  ⟨Subset.refl _, Subset.refl _, Subset.refl _⟩

theorem IsSubgraph.trans {G₁ G₂ G₃ : BipartiteGraph α β}
    (h₁₂ : G₁.IsSubgraph G₂) (h₂₃ : G₂.IsSubgraph G₃) : G₁.IsSubgraph G₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, h₁₂.2.2.trans h₂₃.2.2⟩

theorem IsSubgraph.swap {H G : BipartiteGraph α β} (h : H.IsSubgraph G) :
    H.swap.IsSubgraph G.swap :=
  ⟨h.2.1, h.1, fun _ he => mem_swap_edges.2 (h.2.2 (mem_swap_edges.1 he))⟩

@[simp] theorem left_induce [DecidableEq α] (G : BipartiteGraph α β) (A' : Finset α)
    (B' : Finset β) : (G.induce A' B').left = G.left ∩ A' := by
  classical
  ext a
  simp only [induce, mem_inter]

@[simp] theorem right_induce [DecidableEq β] (G : BipartiteGraph α β) (A' : Finset α)
    (B' : Finset β) : (G.induce A' B').right = G.right ∩ B' := by
  classical
  ext b
  simp only [induce, mem_inter]

theorem mem_edges_induce {G : BipartiteGraph α β} {A' : Finset α} {B' : Finset β}
    {e : α × β} : e ∈ (G.induce A' B').edges ↔ e ∈ G.edges ∧ e.1 ∈ A' ∧ e.2 ∈ B' := by
  classical
  simp only [induce, mem_filter]

@[simp] theorem left_filterEdges (G : BipartiteGraph α β) (P : α × β → Prop) :
    (G.filterEdges P).left = G.left := by
  simp only [filterEdges]

@[simp] theorem right_filterEdges (G : BipartiteGraph α β) (P : α × β → Prop) :
    (G.filterEdges P).right = G.right := by
  simp only [filterEdges]

theorem mem_edges_filterEdges {G : BipartiteGraph α β} {P : α × β → Prop} {e : α × β} :
    e ∈ (G.filterEdges P).edges ↔ e ∈ G.edges ∧ P e := by
  classical
  simp only [filterEdges, mem_filter]

theorem swap_induce (G : BipartiteGraph α β) (A' : Finset α) (B' : Finset β) :
    (G.induce A' B').swap = G.swap.induce B' A' := by
  classical
  refine BipartiteGraph.ext rfl rfl ?_
  ext e
  simp only [mem_swap_edges, mem_edges_induce]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩

theorem swap_filterEdges (G : BipartiteGraph α β) (P : α × β → Prop) :
    (G.filterEdges P).swap = G.swap.filterEdges fun e => P e.swap := by
  classical
  refine BipartiteGraph.ext rfl rfl ?_
  ext e
  simp only [mem_swap_edges, mem_edges_filterEdges]

theorem induce_isSubgraph (G : BipartiteGraph α β) (A' : Finset α) (B' : Finset β) :
    (G.induce A' B').IsSubgraph G := by
  classical
  exact ⟨inter_subset_left, inter_subset_left, filter_subset _ _⟩

theorem filterEdges_isSubgraph (G : BipartiteGraph α β) (P : α × β → Prop) :
    (G.filterEdges P).IsSubgraph G := by
  classical
  exact ⟨Subset.refl _, Subset.refl _, filter_subset _ _⟩

theorem empty_isSubgraph (G : BipartiteGraph α β) : empty.IsSubgraph G :=
  ⟨empty_subset _, empty_subset _, empty_subset _⟩

theorem induce_left_eq {G : BipartiteGraph α β} {A' : Finset α} (hA : A' ⊆ G.left)
    (B' : Finset β) : (G.induce A' B').left = A' := by
  classical
  exact inter_eq_right.2 hA

theorem induce_right_eq {G : BipartiteGraph α β} (A' : Finset α) {B' : Finset β}
    (hB : B' ⊆ G.right) : (G.induce A' B').right = B' := by
  classical
  exact inter_eq_right.2 hB

theorem induce_edges_left_eq [DecidableEq α] {G : BipartiteGraph α β} {A' : Finset α} :
    (G.induce A' G.right).edges = G.edges.filter fun e => e.1 ∈ A' := by
  classical
  ext e
  simp only [induce, mem_filter]
  exact ⟨fun ⟨he, h1, _⟩ => ⟨he, h1⟩, fun ⟨he, h1⟩ => ⟨he, h1, G.mem_right_of_mem_edges he⟩⟩

theorem degLeft_induce_left {G : BipartiteGraph α β} {A' : Finset α} {a : α} (ha : a ∈ A') :
    (G.induce A' G.right).degLeft a = G.degLeft a := by
  classical
  simp only [degLeft, induce, filter_filter]
  congr 1
  ext e
  simp only [mem_filter]
  refine ⟨fun ⟨he, _, h1⟩ => ⟨he, h1⟩, fun ⟨he, h1⟩ => ⟨he, ⟨?_, G.mem_right_of_mem_edges he⟩, h1⟩⟩
  rwa [h1]

theorem degLeft_erase_left [DecidableEq α] {G : BipartiteGraph α β} (a : α) :
    (G.induce (G.left.erase a) G.right).edges.card + G.degLeft a = G.edges.card := by
  rw [induce_edges_left_eq, degLeft_eq_card_filter]
  classical
  have hdisj : Disjoint (G.edges.filter fun e => e.1 ∈ G.left.erase a)
      (G.edges.filter fun e => e.1 = a) := by
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    exact (mem_erase.1 (mem_filter.1 h₁).2).1 (mem_filter.1 h₂).2
  rw [← card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [mem_union, mem_filter, mem_erase]
  constructor
  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  · intro he
    by_cases h : e.1 = a
    · exact Or.inr ⟨he, h⟩
    · exact Or.inl ⟨he, h, G.mem_left_of_mem_edges he⟩

end BipartiteGraph

/-- Subadditivity of Khrapchenko's bipartite graph measure `ψ(G)` under partitioning the left
part `A = A_L ⊔ A_R`. Holds for all partitions (including when `A_L` or `A_R` is empty). -/
theorem khrapchenko_subadditive {α β : Type*} [DecidableEq α] (G : BipartiteGraph α β)
    (A_L A_R : Finset α)
    (hdisj : Disjoint A_L A_R)
    (hunion : A_L ∪ A_R = G.left) :
    G.graphMeasure ≤
      (G.induce A_L G.right).graphMeasure + (G.induce A_R G.right).graphMeasure := by
  classical
  have hAL_sub : A_L ⊆ G.left := hunion ▸ subset_union_left
  have hAR_sub : A_R ⊆ G.left := hunion ▸ subset_union_right
  have hAL_eq : (G.induce A_L G.right).left = A_L := BipartiteGraph.induce_left_eq hAL_sub _
  have hAR_eq : (G.induce A_R G.right).left = A_R := BipartiteGraph.induce_left_eq hAR_sub _
  have hBR_L : (G.induce A_L G.right).right = G.right :=
    BipartiteGraph.induce_right_eq _ (Subset.refl _)
  have hBR_R : (G.induce A_R G.right).right = G.right :=
    BipartiteGraph.induce_right_eq _ (Subset.refl _)
  have hA_card : G.left.card = A_L.card + A_R.card := by
    rw [← hunion, card_union_of_disjoint hdisj]
  have hE_disj : Disjoint (G.induce A_L G.right).edges (G.induce A_R G.right).edges := by
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    exact Finset.disjoint_left.1 hdisj
      (hAL_eq ▸ (G.induce A_L G.right).mem_left_of_mem_edges h₁)
      (hAR_eq ▸ (G.induce A_R G.right).mem_left_of_mem_edges h₂)
  have hE_union : (G.induce A_L G.right).edges ∪ (G.induce A_R G.right).edges = G.edges := by
    ext e
    simp only [mem_union, BipartiteGraph.mem_edges_induce]
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      have h1 : e.1 ∈ A_L ∪ A_R := hunion.symm ▸ G.mem_left_of_mem_edges he
      have h2 : e.2 ∈ G.right := G.mem_right_of_mem_edges he
      rcases mem_union.1 h1 with hL | hR
      · exact Or.inl ⟨he, hL, h2⟩
      · exact Or.inr ⟨he, hR, h2⟩
  have hE_card : G.edges.card =
      (G.induce A_L G.right).edges.card + (G.induce A_R G.right).edges.card := by
    rw [← hE_union, card_union_of_disjoint hE_disj]
  simp only [BipartiteGraph.graphMeasure_eq_sq_div, hAL_eq, hAR_eq, hBR_L, hBR_R]
  set eL : ℝ := ((G.induce A_L G.right).edges.card : ℝ)
  set eR : ℝ := ((G.induce A_R G.right).edges.card : ℝ)
  set aL : ℝ := (A_L.card : ℝ)
  set aR : ℝ := (A_R.card : ℝ)
  set b : ℝ := (G.right.card : ℝ)
  have hE_cast : (G.edges.card : ℝ) = eL + eR := by simp only [eL, eR]; exact_mod_cast hE_card
  have hA_cast : (G.left.card : ℝ) = aL + aR := by simp only [aL, aR]; exact_mod_cast hA_card
  rw [hE_cast, hA_cast]
  rcases Nat.eq_zero_or_pos G.right.card with hb0 | hbpos
  · simp [b, hb0]
  have hb : 0 < b := Nat.cast_pos.2 hbpos
  rcases Nat.eq_zero_or_pos A_L.card with haL0 | haLpos
  · have hAL_empty : A_L = ∅ := card_eq_zero.1 haL0
    have heL0 : eL = 0 := by
      have : (G.induce A_L G.right).edges = ∅ := by
        ext e; simp [BipartiteGraph.mem_edges_induce, hAL_empty]
      simp [eL, this]
    simp [aL, haL0, heL0]
  rcases Nat.eq_zero_or_pos A_R.card with haR0 | haRpos
  · have hAR_empty : A_R = ∅ := card_eq_zero.1 haR0
    have heR0 : eR = 0 := by
      have : (G.induce A_R G.right).edges = ∅ := by
        ext e; simp [BipartiteGraph.mem_edges_induce, hAR_empty]
      simp [eR, this]
    simp [aR, haR0, heR0]
  have haL : 0 < aL := Nat.cast_pos.2 haLpos
  have haR : 0 < aR := Nat.cast_pos.2 haRpos
  have hden1 : 0 < (aL + aR) * b := by positivity
  have hden2 : 0 < aL * b := by positivity
  have hden3 : 0 < aR * b := by positivity
  rw [div_add_div _ _ hden2.ne' hden3.ne', div_le_div_iff₀ hden1 (mul_pos hden2 hden3)]
  have hsq : 0 ≤ b ^ 2 * (eR * aL - eL * aR) ^ 2 := by positivity
  nlinarith

/-- Symmetric version of `khrapchenko_subadditive` for partitioning the right part `B`. -/
theorem khrapchenko_subadditive_right {α β : Type*} [DecidableEq β] (G : BipartiteGraph α β)
    (B_L B_R : Finset β)
    (hdisj : Disjoint B_L B_R)
    (hunion : B_L ∪ B_R = G.right) :
    G.graphMeasure ≤
      (G.induce G.left B_L).graphMeasure + (G.induce G.left B_R).graphMeasure := by
  have h := khrapchenko_subadditive G.swap B_L B_R hdisj (by
    rw [BipartiteGraph.swap_left]; exact hunion)
  have hswap (B' : Finset β) :
      (G.swap.induce B' G.swap.right).graphMeasure = (G.induce G.left B').graphMeasure := by
    rw [BipartiteGraph.swap_right, ← BipartiteGraph.swap_induce, BipartiteGraph.swap_graphMeasure]
  rwa [BipartiteGraph.swap_graphMeasure, hswap B_L, hswap B_R] at h

/-- Deleting a left vertex `a ∈ A` with `deg(a) ≤ avgdeg(G, A) / 2` does not decrease
`ψ(G)` or `avgdeg(G, A)`. -/
theorem minimal_degree_balancing {α β : Type*} [DecidableEq α] (G : BipartiteGraph α β)
    {a : α} (ha : a ∈ G.left)
    (hdeg : (G.degLeft a : ℝ) ≤ G.avgDegLeft / 2) :
    G.graphMeasure ≤ (G.induce (G.left.erase a) G.right).graphMeasure ∧
      G.avgDegLeft ≤ (G.induce (G.left.erase a) G.right).avgDegLeft := by
  classical
  set G' := G.induce (G.left.erase a) G.right
  have hA_sub : G.left.erase a ⊆ G.left := erase_subset a G.left
  have hA'_eq : G'.left = G.left.erase a := BipartiteGraph.induce_left_eq hA_sub _
  have hB'_eq : G'.right = G.right := BipartiteGraph.induce_right_eq _ (Subset.refl _)
  have hA_card : G'.left.card + 1 = G.left.card := by
    rw [hA'_eq, card_erase_add_one ha]
  have hE_card : G'.edges.card + G.degLeft a = G.edges.card :=
    BipartiteGraph.degLeft_erase_left a
  rcases Nat.eq_zero_or_pos G.edges.card with hE0 | hEpos
  · have hE'0 : G'.edges.card = 0 := by omega
    simp [BipartiteGraph.graphMeasure_eq_mul, BipartiteGraph.avgDegLeft_eq_div, hE0, hE'0]
  have hA_pos : 0 < G.left.card := card_pos.2 ⟨a, ha⟩
  have hA_ge2 : 2 ≤ G.left.card := by
    by_contra hlt
    have hA1 : G.left.card = 1 := by omega
    have hdeg_eq : G.degLeft a = G.edges.card := by
      have hsum := G.sum_degLeft_eq_card_edges
      have hsing : G.left = {a} := card_eq_one.1 hA1 |> fun ⟨x, hx⟩ => by
        have hax : a = x := mem_singleton.1 (hx ▸ ha)
        rwa [hax]
      simpa [hsing] using hsum
    rw [BipartiteGraph.avgDegLeft_eq_div, hA1, Nat.cast_one, div_one, hdeg_eq] at hdeg
    have hEposR : (0 : ℝ) < G.edges.card := Nat.cast_pos.2 hEpos
    linarith
  have hA'_pos : 0 < G'.left.card := by omega
  set E : ℝ := (G.edges.card : ℝ)
  set d : ℝ := (G.degLeft a : ℝ)
  set A : ℝ := (G.left.card : ℝ)
  set B : ℝ := (G.right.card : ℝ)
  have hE'_cast : (G'.edges.card : ℝ) = E - d := by
    have : (G'.edges.card : ℝ) + d = E := by simp only [d, E]; exact_mod_cast hE_card
    linarith
  have hA'_cast : (G'.left.card : ℝ) = A - 1 := by
    have : (G'.left.card : ℝ) + 1 = A := by simp only [A]; exact_mod_cast hA_card
    linarith
  have hA_R : 0 < A := Nat.cast_pos.2 hA_pos
  have hA'_R : 0 < A - 1 := by rw [← hA'_cast]; exact Nat.cast_pos.2 hA'_pos
  have hE_R : 0 < E := Nat.cast_pos.2 hEpos
  have hd_bound : 2 * d * A ≤ E := by
    rw [BipartiteGraph.avgDegLeft_eq_div] at hdeg
    have h1 : d * (2 * A) ≤ E := by
      have h2A : (0 : ℝ) < 2 * A := by positivity
      have := mul_le_mul_of_nonneg_right hdeg h2A.le
      have hsimp : E / A / 2 * (2 * A) = E := by field_simp [hA_R.ne']
      linarith
    linarith
  have havg : G.avgDegLeft ≤ G'.avgDegLeft := by
    rw [BipartiteGraph.avgDegLeft_eq_div, BipartiteGraph.avgDegLeft_eq_div, hE'_cast, hA'_cast,
      div_le_div_iff₀ hA_R hA'_R]
    nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg _]
  refine ⟨?_, havg⟩
  rcases Nat.eq_zero_or_pos G.right.card with hB0 | hBpos
  · simp [BipartiteGraph.graphMeasure_eq_sq_div, hB'_eq, hB0]
  have hB_R : 0 < B := Nat.cast_pos.2 hBpos
  rw [BipartiteGraph.graphMeasure_eq_sq_div, BipartiteGraph.graphMeasure_eq_sq_div,
    hE'_cast, hA'_cast, hB'_eq]
  change E ^ 2 / (A * B) ≤ (E - d) ^ 2 / ((A - 1) * B)
  rw [div_le_div_iff₀ (mul_pos hA_R hB_R) (mul_pos hA'_R hB_R)]
  have hsq : 0 ≤ d ^ 2 * A := by positivity
  have hnum : E ^ 2 * (A - 1) ≤ (E - d) ^ 2 * A := by
    nlinarith [mul_nonneg hE_R.le (sub_nonneg.2 hd_bound), hsq]
  nlinarith [mul_le_mul_of_nonneg_right hnum hB_R.le]

/-- Symmetric version of `minimal_degree_balancing` for deleting a low-degree right vertex. -/
theorem minimal_degree_balancing_right {α β : Type*} [DecidableEq β] (G : BipartiteGraph α β)
    {b : β} (hb : b ∈ G.right)
    (hdeg : (G.degRight b : ℝ) ≤ G.avgDegRight / 2) :
    G.graphMeasure ≤ (G.induce G.left (G.right.erase b)).graphMeasure ∧
      G.avgDegRight ≤ (G.induce G.left (G.right.erase b)).avgDegRight := by
  have h := minimal_degree_balancing G.swap (a := b) (by rwa [BipartiteGraph.swap_left]) (by
    rwa [BipartiteGraph.swap_degLeft, BipartiteGraph.swap_avgDegLeft])
  have hswap : G.swap.induce (G.swap.left.erase b) G.swap.right =
      (G.induce G.left (G.right.erase b)).swap := by
    rw [BipartiteGraph.swap_left, BipartiteGraph.swap_right, ← BipartiteGraph.swap_induce]
  rwa [hswap, BipartiteGraph.swap_graphMeasure, BipartiteGraph.swap_graphMeasure,
    BipartiteGraph.swap_avgDegLeft, BipartiteGraph.swap_avgDegLeft] at h


end CslibFrontier.Foundations.Combinatorics
