module

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image

/-!
# Hash-Consed Labeled Term DAGs and Maximal-Sharing Compression

This module defines finite labeled trees (`TermTree α`), topologically ordered acyclic term DAGs
(`TermHeap α`, `TermDag α`), structural bisimilarity (`TermDag.Bisim`), and executable algorithms
for maximal-sharing hash-consing compression (`TermDag.compress`) and unshared tree expansion
(`TermDag.expand`).

## Main definitions

* `TermTree`: finite trees with nullary (`leaf`), unary (`unary`), and binary (`binary`) nodes
  labeled by `α`.
* `TermTree.size`, `TermTree.subtrees`, `TermTree.compressedSize`: total node count, finite set of
  distinct subtrees, and distinct-subtree count.
* `DagNode`, `TermHeap`, `TermDag`: topologically ordered acyclic heaps (`ChildrenLt i`) and
  rooted term DAGs.
* `TermHeap.reach`, `TermDag.size`, `TermDag.unfold`: reachable vertex set, DAG vertex count, and
  unfolded `TermTree`.
* `TermDag.Bisim`: structural bisimulation between rooted term DAGs.
* `TermDag.IsCompressed`: maximal-sharing invariant (distinct reachable vertices unfold to distinct
  trees).
* `TermDag.compress`, `TermDag.expand`: executable hash-consing compressor and full tree expander.

## Main results

* `TermDag.bisim_iff_unfold_eq`: two rooted term DAGs are bisimilar if and only if they unfold to
  the same `TermTree`.
* `TermDag.compressedSize_le_size`, `TermDag.size_le_treeSize`: every rooted term DAG satisfies
  `d.unfold.compressedSize ≤ d.size ≤ d.unfold.size`.
* `TermDag.size_eq_compressedSize_of_isCompressed`: maximally shared DAGs realize the exact
  distinct-subtree lower bound.
* `TermDag.compress_unfold`, `TermDag.compress_isCompressed`, `TermDag.compress_isLeast`:
  `compress` preserves unfolding semantics, achieves maximal sharing, and attains the minimum
  reachable vertex count across all bisimilar DAGs.
* `TermDag.expand_unfold`, `TermDag.expand_size`, `TermDag.expand_isGreatest`: `expand` preserves
  unfolding semantics and attains the maximum reachable vertex count across all bisimilar DAGs.
-/

public section

namespace CslibFrontier.DataStructure

universe u

/-- Finite labeled trees with nullary, unary, and binary constructors over label type `α`. -/
inductive TermTree (α : Type u) : Type u where
  | leaf (label : α)
  | unary (label : α) (child : TermTree α)
  | binary (label : α) (left right : TermTree α)
  deriving DecidableEq, Repr

/-- Total number of nodes in a `TermTree`. -/
@[expose] def TermTree.size {α : Type u} : TermTree α → ℕ
  | .leaf _ => 1
  | .unary _ c => 1 + c.size
  | .binary _ l r => 1 + l.size + r.size

/-- Every `TermTree` has positive size. -/
theorem TermTree.size_pos {α : Type u} : ∀ t : TermTree α, 1 ≤ t.size
  | .leaf _ => le_refl 1
  | .unary _ _ => Nat.le_add_right 1 _
  | .binary _ _ _ => by simp only [TermTree.size]; omega

/-- Finite set of all distinct subtrees of a `TermTree`. -/
def TermTree.subtrees {α : Type u} [DecidableEq α] : TermTree α → Finset (TermTree α)
  | .leaf a => {.leaf a}
  | .unary a c => insert (.unary a c) c.subtrees
  | .binary a l r => insert (.binary a l r) (l.subtrees ∪ r.subtrees)

/-- Every tree belongs to its own set of subtrees. -/
theorem TermTree.mem_subtrees_self {α : Type u} [DecidableEq α] :
    ∀ t : TermTree α, t ∈ t.subtrees
  | .leaf _ => Finset.mem_singleton_self _
  | .unary _ _ => Finset.mem_insert_self _ _
  | .binary _ _ _ => Finset.mem_insert_self _ _

/-- The `subtrees` relation is transitive. -/
theorem TermTree.subtrees_subset_of_mem {α : Type u} [DecidableEq α] :
    ∀ {t s : TermTree α}, s ∈ t.subtrees → s.subtrees ⊆ t.subtrees
  | .leaf a, s, hs => by
    simp only [TermTree.subtrees, Finset.mem_singleton] at hs
    subst hs; exact Finset.Subset.refl _
  | .unary a c, s, hs => by
    simp only [TermTree.subtrees, Finset.mem_insert] at hs
    rcases hs with rfl | hc
    · exact Finset.Subset.refl _
    · exact Finset.Subset.trans (subtrees_subset_of_mem hc) (Finset.subset_insert _ _)
  | .binary a l r, s, hs => by
    simp only [TermTree.subtrees, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | hl | hr
    · exact Finset.Subset.refl _
    · exact Finset.Subset.trans (subtrees_subset_of_mem hl)
        (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _))
    · exact Finset.Subset.trans (subtrees_subset_of_mem hr)
        (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _))

/-- Number of distinct subtrees of a `TermTree` (the compressed DAG size). -/
def TermTree.compressedSize {α : Type u} [DecidableEq α] (t : TermTree α) : ℕ :=
  t.subtrees.card

/-- Distinct subtree count is at most total node count. -/
theorem TermTree.compressedSize_le_size {α : Type u} [DecidableEq α] :
    ∀ t : TermTree α, t.compressedSize ≤ t.size
  | .leaf a => by simp [TermTree.compressedSize, TermTree.subtrees, TermTree.size]
  | .unary a c => by
    unfold TermTree.compressedSize TermTree.subtrees TermTree.size
    have ih := compressedSize_le_size c
    unfold TermTree.compressedSize at ih
    have h1 := Finset.card_insert_le (.unary a c) c.subtrees
    omega
  | .binary a l r => by
    unfold TermTree.compressedSize TermTree.subtrees TermTree.size
    have ihl := compressedSize_le_size l
    have ihr := compressedSize_le_size r
    unfold TermTree.compressedSize at ihl ihr
    have h1 := Finset.card_insert_le (.binary a l r) (l.subtrees ∪ r.subtrees)
    have h2 := Finset.card_union_le l.subtrees r.subtrees
    omega

/-- A single vertex in a topologically ordered term DAG heap. -/
inductive DagNode (α : Type u) : Type u where
  | leaf (label : α)
  | unary (label : α) (child : ℕ)
  | binary (label : α) (left right : ℕ)
  deriving DecidableEq, Repr

/-- Acyclicity condition: all child pointers of a `DagNode` are strictly less than `k`. -/
@[expose] def DagNode.ChildrenLt {α : Type u} (k : ℕ) : DagNode α → Prop
  | .leaf _ => True
  | .unary _ c => c < k
  | .binary _ l r => l < k ∧ r < k

/-- Topologically ordered acyclic heap of labeled `DagNode` vertices. -/
@[ext]
structure TermHeap (α : Type u) : Type u where
  /-- Array of DAG vertices in topological order (children always have smaller indices). -/
  nodes : List (DagNode α)
  /-- Acyclicity invariant: every child pointer at index `i` is strictly less than `i`. -/
  acyclic : ∀ i, (hi : i < nodes.length) → (nodes[i]).ChildrenLt i

/-- Number of vertices stored in a `TermHeap`. -/
@[expose] def TermHeap.len {α : Type u} (H : TermHeap α) : ℕ :=
  H.nodes.length

/-- The empty `TermHeap`. -/
def TermHeap.empty (α : Type u) : TermHeap α where
  nodes := []
  acyclic := fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- Push a new vertex onto the end of a `TermHeap`, preserving acyclicity. -/
def TermHeap.push {α : Type u} (H : TermHeap α) (nd : DagNode α) (hnd : nd.ChildrenLt H.len) :
    TermHeap α where
  nodes := H.nodes ++ [nd]
  acyclic := fun i hi ↦ by
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < H.nodes.length
    · rw [List.getElem_append_left hlt]
      exact H.acyclic i hlt
    · have hi_eq : i = H.nodes.length := by omega
      subst hi_eq
      rw [List.getElem_append_right (le_refl _)]
      simpa [TermHeap.len] using hnd

/-- Length after pushing a node increases by `1`. -/
@[simp] theorem TermHeap.len_push {α : Type u} (H : TermHeap α) (nd : DagNode α)
    (hnd : nd.ChildrenLt H.len) : (H.push nd hnd).len = H.len + 1 := by
  simp [TermHeap.push, TermHeap.len]

/-- The original length is strictly less than the length after pushing a node. -/
theorem TermHeap.lt_len_push {α : Type u} (H : TermHeap α) (nd : DagNode α)
    (hnd : nd.ChildrenLt H.len) : H.len < (H.push nd hnd).len := by
  rw [TermHeap.len_push]; exact Nat.lt_succ_self _

/-- Reading the newly pushed vertex returns `nd`. -/
theorem TermHeap.getElem_push_self {α : Type u} (H : TermHeap α) (nd : DagNode α)
    (hnd : nd.ChildrenLt H.len) :
    (H.push nd hnd).nodes[H.len]'(H.lt_len_push nd hnd) = nd := by
  simp [TermHeap.push, TermHeap.len]

/-- Heap prefix relation: `H₁` is an initial segment of `H₂`. -/
def TermHeap.Prefix {α : Type u} (H₁ H₂ : TermHeap α) : Prop :=
  H₁.len ≤ H₂.len ∧ ∀ i, (hi₁ : i < H₁.len) → (hi₂ : i < H₂.len) →
    H₁.nodes[i] = H₂.nodes[i]

/-- `Prefix` is reflexive. -/
theorem TermHeap.Prefix.refl {α : Type u} (H : TermHeap α) : H.Prefix H :=
  ⟨le_refl _, fun _ _ _ ↦ rfl⟩

/-- `Prefix` is transitive. -/
theorem TermHeap.Prefix.trans {α : Type u} {H₁ H₂ H₃ : TermHeap α}
    (h₁₂ : H₁.Prefix H₂) (h₂₃ : H₂.Prefix H₃) : H₁.Prefix H₃ :=
  ⟨le_trans h₁₂.1 h₂₃.1, fun i hi₁ hi₃ ↦
    (h₁₂.2 i hi₁ (lt_of_lt_of_le hi₁ h₁₂.1)).trans
      (h₂₃.2 i (lt_of_lt_of_le hi₁ h₁₂.1) hi₃)⟩

/-- Pushing a node produces a heap extending the original heap as a prefix. -/
theorem TermHeap.prefix_push {α : Type u} (H : TermHeap α) (nd : DagNode α)
    (hnd : nd.ChildrenLt H.len) : H.Prefix (H.push nd hnd) :=
  ⟨by rw [TermHeap.len_push]; exact Nat.le_succ _, fun i hi _ ↦ by
    simp only [TermHeap.push]
    exact (List.getElem_append_left hi).symm⟩

/-- Unfold vertex `u` of `H` (with `hu : u < H.len`) into its finite `TermTree`. -/
def TermHeap.unfold {α : Type u} (H : TermHeap α) (u : ℕ) (hu : u < H.len) : TermTree α :=
  match hnd : H.nodes[u]'hu with
  | .leaf a => .leaf a
  | .unary a c =>
    have hc_lt : c < u := by
      have h := H.acyclic u hu; rw [hnd] at h; exact h
    .unary a (H.unfold c (lt_trans hc_lt hu))
  | .binary a l r =>
    have hlr : l < u ∧ r < u := by
      have h := H.acyclic u hu; rw [hnd] at h; exact h
    .binary a (H.unfold l (lt_trans hlr.1 hu)) (H.unfold r (lt_trans hlr.2 hu))
termination_by u

/-- Unfolding a leaf vertex yields `.leaf`. -/
theorem TermHeap.unfold_leaf {α : Type u} {H : TermHeap α} {u : ℕ} {hu : u < H.len} {a : α}
    (hnd : H.nodes[u]'hu = .leaf a) : H.unfold u hu = .leaf a := by
  rw [TermHeap.unfold]; split <;> simp_all

/-- Unfolding a unary vertex yields `.unary` of the child unfolding. -/
theorem TermHeap.unfold_unary {α : Type u} {H : TermHeap α} {u c : ℕ} {hu : u < H.len} {a : α}
    (hnd : H.nodes[u]'hu = .unary a c) (hc : c < H.len) :
    H.unfold u hu = .unary a (H.unfold c hc) := by
  rw [TermHeap.unfold]; split <;> simp_all

/-- Unfolding a binary vertex yields `.binary` of the left and right child unfoldings. -/
theorem TermHeap.unfold_binary {α : Type u} {H : TermHeap α} {u l r : ℕ} {hu : u < H.len} {a : α}
    (hnd : H.nodes[u]'hu = .binary a l r) (hl : l < H.len) (hr : r < H.len) :
    H.unfold u hu = .binary a (H.unfold l hl) (H.unfold r hr) := by
  rw [TermHeap.unfold]; split <;> simp_all

/-- Unfolding is invariant under heap prefix extension. -/
theorem TermHeap.unfold_prefix_eq {α : Type u} {H₁ H₂ : TermHeap α} (hpre : H₁.Prefix H₂) :
    ∀ (u : ℕ) (hu₁ : u < H₁.len) (hu₂ : u < H₂.len), H₁.unfold u hu₁ = H₂.unfold u hu₂ := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu₁ hu₂
    have heq := hpre.2 u hu₁ hu₂
    cases hnd : H₁.nodes[u]'hu₁ with
    | leaf a =>
      rw [H₁.unfold_leaf hnd, H₂.unfold_leaf (heq.symm.trans hnd)]
    | unary a c =>
      have hc : c < u := by have h := H₁.acyclic u hu₁; rw [hnd] at h; exact h
      rw [H₁.unfold_unary hnd (lt_trans hc hu₁),
        H₂.unfold_unary (heq.symm.trans hnd) (lt_trans hc hu₂)]
      rw [ih c hc (lt_trans hc hu₁) (lt_trans hc hu₂)]
    | binary a l r =>
      have hlr : l < u ∧ r < u := by have h := H₁.acyclic u hu₁; rw [hnd] at h; exact h
      rw [H₁.unfold_binary hnd (lt_trans hlr.1 hu₁) (lt_trans hlr.2 hu₁),
        H₂.unfold_binary (heq.symm.trans hnd) (lt_trans hlr.1 hu₂) (lt_trans hlr.2 hu₂)]
      rw [ih l hlr.1 (lt_trans hlr.1 hu₁) (lt_trans hlr.1 hu₂),
        ih r hlr.2 (lt_trans hlr.2 hu₁) (lt_trans hlr.2 hu₂)]

/-- Reachable vertex indices from vertex `u` in `H` (empty when `u ≥ H.len`). -/
def TermHeap.reach {α : Type u} (H : TermHeap α) (u : ℕ) : Finset ℕ :=
  if hu : u < H.len then
    match hnd : H.nodes[u]'hu with
    | .leaf _ => {u}
    | .unary _ c =>
      have : c < u := by have h := H.acyclic u hu; rw [hnd] at h; exact h
      insert u (H.reach c)
    | .binary _ l r =>
      have : l < u ∧ r < u := by have h := H.acyclic u hu; rw [hnd] at h; exact h
      insert u (H.reach l ∪ H.reach r)
  else ∅
termination_by u

/-- Reachability equation for a leaf vertex. -/
theorem TermHeap.reach_leaf {α : Type u} {H : TermHeap α} {u : ℕ} (hu : u < H.len) {a : α}
    (hnd : H.nodes[u]'hu = .leaf a) : H.reach u = {u} := by
  rw [TermHeap.reach]; simp only [hu, ↓reduceDIte]; split <;> simp_all

/-- Reachability equation for a unary vertex. -/
theorem TermHeap.reach_unary {α : Type u} {H : TermHeap α} {u c : ℕ} (hu : u < H.len) {a : α}
    (hnd : H.nodes[u]'hu = .unary a c) : H.reach u = insert u (H.reach c) := by
  rw [TermHeap.reach]; simp only [hu, ↓reduceDIte]; split <;> simp_all

/-- Reachability equation for a binary vertex. -/
theorem TermHeap.reach_binary {α : Type u} {H : TermHeap α} {u l r : ℕ} (hu : u < H.len) {a : α}
    (hnd : H.nodes[u]'hu = .binary a l r) : H.reach u = insert u (H.reach l ∪ H.reach r) := by
  rw [TermHeap.reach]; simp only [hu, ↓reduceDIte]; split <;> simp_all

/-- Every valid vertex is reachable from itself. -/
theorem TermHeap.mem_reach_self {α : Type u} {H : TermHeap α} {u : ℕ} (hu : u < H.len) :
    u ∈ H.reach u := by
  cases hnd : H.nodes[u]'hu with
  | leaf a => rw [H.reach_leaf hu hnd]; exact Finset.mem_singleton_self u
  | unary a c => rw [H.reach_unary hu hnd]; exact Finset.mem_insert_self u _
  | binary a l r => rw [H.reach_binary hu hnd]; exact Finset.mem_insert_self u _

/-- Every vertex reachable from `u` has index `≤ u` (hence `< H.len`). -/
theorem TermHeap.reach_le {α : Type u} {H : TermHeap α} :
    ∀ {u v : ℕ}, v ∈ H.reach u → v ≤ u := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro v hv
    by_cases hu : u < H.len
    · cases hnd : H.nodes[u]'hu with
      | leaf a =>
        rw [H.reach_leaf hu hnd, Finset.mem_singleton] at hv
        exact hv ▸ le_refl _
      | unary a c =>
        have hc : c < u := by have h := H.acyclic u hu; rw [hnd] at h; exact h
        rw [H.reach_unary hu hnd, Finset.mem_insert] at hv
        rcases hv with rfl | hvc
        · exact le_refl _
        · exact le_trans (ih c hc hvc) (Nat.le_of_lt hc)
      | binary a l r =>
        have hlr : l < u ∧ r < u := by have h := H.acyclic u hu; rw [hnd] at h; exact h
        rw [H.reach_binary hu hnd, Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | hvl | hvr
        · exact le_refl _
        · exact le_trans (ih l hlr.1 hvl) (Nat.le_of_lt hlr.1)
        · exact le_trans (ih r hlr.2 hvr) (Nat.le_of_lt hlr.2)
    · rw [TermHeap.reach] at hv
      simp only [hu, ↓reduceDIte] at hv
      exact absurd hv (Finset.notMem_empty v)

/-- Reachability is transitive. -/
theorem TermHeap.reach_subset_of_mem {α : Type u} {H : TermHeap α} :
    ∀ {u v : ℕ}, v ∈ H.reach u → H.reach v ⊆ H.reach u := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro v hv
    by_cases hu : u < H.len
    · cases hnd : H.nodes[u]'hu with
      | leaf a =>
        rw [H.reach_leaf hu hnd, Finset.mem_singleton] at hv
        subst hv; exact Finset.Subset.refl _
      | unary a c =>
        have hc : c < u := by have h := H.acyclic u hu; rw [hnd] at h; exact h
        rw [H.reach_unary hu hnd, Finset.mem_insert] at hv
        rcases hv with rfl | hvc
        · exact Finset.Subset.refl _
        · rw [H.reach_unary hu hnd]
          exact Finset.Subset.trans (ih c hc hvc) (Finset.subset_insert _ _)
      | binary a l r =>
        have hlr : l < u ∧ r < u := by have h := H.acyclic u hu; rw [hnd] at h; exact h
        rw [H.reach_binary hu hnd, Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | hvl | hvr
        · exact Finset.Subset.refl _
        · rw [H.reach_binary hu hnd]
          exact Finset.Subset.trans (ih l hlr.1 hvl)
            (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _))
        · rw [H.reach_binary hu hnd]
          exact Finset.Subset.trans (ih r hlr.2 hvr)
            (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _))
    · rw [TermHeap.reach] at hv
      simp only [hu, ↓reduceDIte] at hv
      exact absurd hv (Finset.notMem_empty v)

/-- Reachability is invariant under heap prefix extension. -/
theorem TermHeap.reach_prefix_eq {α : Type u} {H₁ H₂ : TermHeap α} (hpre : H₁.Prefix H₂) :
    ∀ (u : ℕ), u < H₁.len → H₁.reach u = H₂.reach u := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu₁
    have hu₂ : u < H₂.len := lt_of_lt_of_le hu₁ hpre.1
    have heq := hpre.2 u hu₁ hu₂
    cases hnd : H₁.nodes[u]'hu₁ with
    | leaf a =>
      rw [H₁.reach_leaf hu₁ hnd, H₂.reach_leaf hu₂ (heq.symm.trans hnd)]
    | unary a c =>
      have hc : c < u := by have h := H₁.acyclic u hu₁; rw [hnd] at h; exact h
      rw [H₁.reach_unary hu₁ hnd, H₂.reach_unary hu₂ (heq.symm.trans hnd),
        ih c hc (lt_trans hc hu₁)]
    | binary a l r =>
      have hlr : l < u ∧ r < u := by have h := H₁.acyclic u hu₁; rw [hnd] at h; exact h
      rw [H₁.reach_binary hu₁ hnd, H₂.reach_binary hu₂ (heq.symm.trans hnd),
        ih l hlr.1 (lt_trans hlr.1 hu₁), ih r hlr.2 (lt_trans hlr.2 hu₁)]

/-- A rooted acyclic term DAG over label type `α`. -/
@[ext]
structure TermDag (α : Type u) : Type u where
  /-- Underlying topologically ordered heap. -/
  heap : TermHeap α
  /-- Root vertex index. -/
  root : ℕ
  /-- The root index is in bounds of `heap`. -/
  root_lt : root < heap.len

/-- Unfolded `TermTree` of a rooted `TermDag`. -/
def TermDag.unfold {α : Type u} (d : TermDag α) : TermTree α :=
  d.heap.unfold d.root d.root_lt

/-- Reachable vertex count of a rooted `TermDag`. -/
def TermDag.size {α : Type u} (d : TermDag α) : ℕ :=
  (d.heap.reach d.root).card

/-- Structural bisimilarity between two rooted term DAGs: there exists a relation `R` between
reachable vertex indices preserving node labels and child pointers and relating the roots. -/
def TermDag.Bisim {α : Type u} (d₁ d₂ : TermDag α) : Prop :=
  ∃ R : ℕ → ℕ → Prop, R d₁.root d₂.root ∧
    ∀ u₁ u₂, R u₁ u₂ → ∃ (hu₁ : u₁ < d₁.heap.len) (hu₂ : u₂ < d₂.heap.len),
      match d₁.heap.nodes[u₁]'hu₁, d₂.heap.nodes[u₂]'hu₂ with
      | .leaf a₁, .leaf a₂ => a₁ = a₂
      | .unary a₁ c₁, .unary a₂ c₂ => a₁ = a₂ ∧ R c₁ c₂
      | .binary a₁ l₁ r₁, .binary a₂ l₂ r₂ => a₁ = a₂ ∧ R l₁ l₂ ∧ R r₁ r₂
      | _, _ => False

private theorem unfold_eq_of_bisimRel {α : Type u} {H₁ H₂ : TermHeap α} {R : ℕ → ℕ → Prop}
    (hR : ∀ u₁ u₂, R u₁ u₂ → ∃ (hu₁ : u₁ < H₁.len) (hu₂ : u₂ < H₂.len),
      match H₁.nodes[u₁]'hu₁, H₂.nodes[u₂]'hu₂ with
      | .leaf a₁, .leaf a₂ => a₁ = a₂
      | .unary a₁ c₁, .unary a₂ c₂ => a₁ = a₂ ∧ R c₁ c₂
      | .binary a₁ l₁ r₁, .binary a₂ l₂ r₂ => a₁ = a₂ ∧ R l₁ l₂ ∧ R r₁ r₂
      | _, _ => False) :
    ∀ u₁ u₂ (hu₁ : u₁ < H₁.len) (hu₂ : u₂ < H₂.len), R u₁ u₂ →
      H₁.unfold u₁ hu₁ = H₂.unfold u₂ hu₂ := by
  intro u₁
  induction u₁ using Nat.strong_induction_on with
  | ind u₁ ih =>
    intro u₂ hu₁ hu₂ hrel
    obtain ⟨_, _, hmatch⟩ := hR u₁ u₂ hrel
    cases h₁ : H₁.nodes[u₁]'hu₁ with
    | leaf a₁ =>
      cases h₂ : H₂.nodes[u₂]'hu₂ with
      | leaf a₂ =>
        rw [h₁, h₂] at hmatch; subst hmatch
        rw [H₁.unfold_leaf h₁, H₂.unfold_leaf h₂]
      | unary _ _ => rw [h₁, h₂] at hmatch; exact False.elim hmatch
      | binary _ _ _ => rw [h₁, h₂] at hmatch; exact False.elim hmatch
    | unary a₁ c₁ =>
      cases h₂ : H₂.nodes[u₂]'hu₂ with
      | leaf _ => rw [h₁, h₂] at hmatch; exact False.elim hmatch
      | unary a₂ c₂ =>
        rw [h₁, h₂] at hmatch
        obtain ⟨rfl, hrc⟩ := hmatch
        have hc₁ : c₁ < u₁ := by have h := H₁.acyclic u₁ hu₁; rw [h₁] at h; exact h
        have hc₂ : c₂ < u₂ := by have h := H₂.acyclic u₂ hu₂; rw [h₂] at h; exact h
        rw [H₁.unfold_unary h₁ (lt_trans hc₁ hu₁), H₂.unfold_unary h₂ (lt_trans hc₂ hu₂),
          ih c₁ hc₁ c₂ (lt_trans hc₁ hu₁) (lt_trans hc₂ hu₂) hrc]
      | binary _ _ _ => rw [h₁, h₂] at hmatch; exact False.elim hmatch
    | binary a₁ l₁ r₁ =>
      cases h₂ : H₂.nodes[u₂]'hu₂ with
      | leaf _ => rw [h₁, h₂] at hmatch; exact False.elim hmatch
      | unary _ _ => rw [h₁, h₂] at hmatch; exact False.elim hmatch
      | binary a₂ l₂ r₂ =>
        rw [h₁, h₂] at hmatch
        obtain ⟨rfl, hrl, hrr⟩ := hmatch
        have hlr₁ : l₁ < u₁ ∧ r₁ < u₁ := by have h := H₁.acyclic u₁ hu₁; rw [h₁] at h; exact h
        have hlr₂ : l₂ < u₂ ∧ r₂ < u₂ := by have h := H₂.acyclic u₂ hu₂; rw [h₂] at h; exact h
        rw [H₁.unfold_binary h₁ (lt_trans hlr₁.1 hu₁) (lt_trans hlr₁.2 hu₁),
          H₂.unfold_binary h₂ (lt_trans hlr₂.1 hu₂) (lt_trans hlr₂.2 hu₂),
          ih l₁ hlr₁.1 l₂ (lt_trans hlr₁.1 hu₁) (lt_trans hlr₂.1 hu₂) hrl,
          ih r₁ hlr₁.2 r₂ (lt_trans hlr₁.2 hu₁) (lt_trans hlr₂.2 hu₂) hrr]

/-- Two rooted term DAGs are structurally bisimilar if and only if they unfold to the same tree. -/
theorem TermDag.bisim_iff_unfold_eq {α : Type u} (d₁ d₂ : TermDag α) :
    d₁.Bisim d₂ ↔ d₁.unfold = d₂.unfold := by
  constructor
  · rintro ⟨R, hroot, hR⟩
    exact unfold_eq_of_bisimRel hR d₁.root d₂.root d₁.root_lt d₂.root_lt hroot
  · intro hunf
    refine ⟨fun u₁ u₂ ↦ ∃ (hu₁ : u₁ < d₁.heap.len) (hu₂ : u₂ < d₂.heap.len),
      d₁.heap.unfold u₁ hu₁ = d₂.heap.unfold u₂ hu₂, ⟨d₁.root_lt, d₂.root_lt, hunf⟩, ?_⟩
    rintro u₁ u₂ ⟨hu₁, hu₂, heq⟩
    refine ⟨hu₁, hu₂, ?_⟩
    cases h₁ : d₁.heap.nodes[u₁]'hu₁ with
    | leaf a₁ =>
      cases h₂ : d₂.heap.nodes[u₂]'hu₂ with
      | leaf a₂ =>
        rw [d₁.heap.unfold_leaf h₁, d₂.heap.unfold_leaf h₂] at heq
        injection heq
      | unary a₂ c₂ =>
        have hc₂ : c₂ < u₂ := by have h := d₂.heap.acyclic u₂ hu₂; rw [h₂] at h; exact h
        rw [d₁.heap.unfold_leaf h₁, d₂.heap.unfold_unary h₂ (lt_trans hc₂ hu₂)] at heq
        cases heq
      | binary a₂ l₂ r₂ =>
        have hlr₂ : l₂ < u₂ ∧ r₂ < u₂ := by
          have h := d₂.heap.acyclic u₂ hu₂; rw [h₂] at h; exact h
        rw [d₁.heap.unfold_leaf h₁,
          d₂.heap.unfold_binary h₂ (lt_trans hlr₂.1 hu₂) (lt_trans hlr₂.2 hu₂)] at heq
        cases heq
    | unary a₁ c₁ =>
      have hc₁ : c₁ < u₁ := by have h := d₁.heap.acyclic u₁ hu₁; rw [h₁] at h; exact h
      cases h₂ : d₂.heap.nodes[u₂]'hu₂ with
      | leaf a₂ =>
        rw [d₁.heap.unfold_unary h₁ (lt_trans hc₁ hu₁), d₂.heap.unfold_leaf h₂] at heq
        cases heq
      | unary a₂ c₂ =>
        have hc₂ : c₂ < u₂ := by have h := d₂.heap.acyclic u₂ hu₂; rw [h₂] at h; exact h
        rw [d₁.heap.unfold_unary h₁ (lt_trans hc₁ hu₁),
          d₂.heap.unfold_unary h₂ (lt_trans hc₂ hu₂)] at heq
        injection heq with ha hc
        exact ⟨ha, lt_trans hc₁ hu₁, lt_trans hc₂ hu₂, hc⟩
      | binary a₂ l₂ r₂ =>
        have hlr₂ : l₂ < u₂ ∧ r₂ < u₂ := by
          have h := d₂.heap.acyclic u₂ hu₂; rw [h₂] at h; exact h
        rw [d₁.heap.unfold_unary h₁ (lt_trans hc₁ hu₁),
          d₂.heap.unfold_binary h₂ (lt_trans hlr₂.1 hu₂) (lt_trans hlr₂.2 hu₂)] at heq
        cases heq
    | binary a₁ l₁ r₁ =>
      have hlr₁ : l₁ < u₁ ∧ r₁ < u₁ := by
        have h := d₁.heap.acyclic u₁ hu₁; rw [h₁] at h; exact h
      cases h₂ : d₂.heap.nodes[u₂]'hu₂ with
      | leaf a₂ =>
        rw [d₁.heap.unfold_binary h₁ (lt_trans hlr₁.1 hu₁) (lt_trans hlr₁.2 hu₁),
          d₂.heap.unfold_leaf h₂] at heq
        cases heq
      | unary a₂ c₂ =>
        have hc₂ : c₂ < u₂ := by have h := d₂.heap.acyclic u₂ hu₂; rw [h₂] at h; exact h
        rw [d₁.heap.unfold_binary h₁ (lt_trans hlr₁.1 hu₁) (lt_trans hlr₁.2 hu₁),
          d₂.heap.unfold_unary h₂ (lt_trans hc₂ hu₂)] at heq
        cases heq
      | binary a₂ l₂ r₂ =>
        have hlr₂ : l₂ < u₂ ∧ r₂ < u₂ := by
          have h := d₂.heap.acyclic u₂ hu₂; rw [h₂] at h; exact h
        rw [d₁.heap.unfold_binary h₁ (lt_trans hlr₁.1 hu₁) (lt_trans hlr₁.2 hu₁),
          d₂.heap.unfold_binary h₂ (lt_trans hlr₂.1 hu₂) (lt_trans hlr₂.2 hu₂)] at heq
        injection heq with ha hl hr
        exact ⟨ha, ⟨lt_trans hlr₁.1 hu₁, lt_trans hlr₂.1 hu₂, hl⟩,
          ⟨lt_trans hlr₁.2 hu₁, lt_trans hlr₂.2 hu₂, hr⟩⟩

/-- Bisimilarity is reflexive. -/
theorem TermDag.Bisim.refl {α : Type u} (d : TermDag α) : d.Bisim d :=
  (TermDag.bisim_iff_unfold_eq d d).mpr rfl

/-- Bisimilarity is symmetric. -/
theorem TermDag.Bisim.symm {α : Type u} {d₁ d₂ : TermDag α} (h : d₁.Bisim d₂) : d₂.Bisim d₁ :=
  (TermDag.bisim_iff_unfold_eq d₂ d₁).mpr ((TermDag.bisim_iff_unfold_eq d₁ d₂).mp h).symm

/-- Bisimilarity is transitive. -/
theorem TermDag.Bisim.trans {α : Type u} {d₁ d₂ d₃ : TermDag α}
    (h₁₂ : d₁.Bisim d₂) (h₂₃ : d₂.Bisim d₃) : d₁.Bisim d₃ :=
  (TermDag.bisim_iff_unfold_eq d₁ d₃).mpr
    (((TermDag.bisim_iff_unfold_eq d₁ d₂).mp h₁₂).trans
      ((TermDag.bisim_iff_unfold_eq d₂ d₃).mp h₂₃))

/-- Totalized unfolding returning `Option (TermTree α)` for `Finset.image` reasoning. -/
def TermHeap.unfoldOpt {α : Type u} (H : TermHeap α) (u : ℕ) : Option (TermTree α) :=
  if hu : u < H.len then some (H.unfold u hu) else none

/-- Every subtree of `H.unfold u hu` is the unfolding of some vertex reachable from `u`. -/
theorem TermHeap.subtrees_subset_image_reach {α : Type u} [DecidableEq α] {H : TermHeap α} :
    ∀ (u : ℕ) (hu : u < H.len) (s : TermTree α),
      s ∈ (H.unfold u hu).subtrees → ∃ v ∈ H.reach u, H.unfoldOpt v = some s := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu s hs
    cases hnd : H.nodes[u]'hu with
    | leaf a =>
      rw [H.unfold_leaf hnd] at hs
      simp only [TermTree.subtrees, Finset.mem_singleton] at hs
      subst hs
      exact ⟨u, H.mem_reach_self hu, by simp [TermHeap.unfoldOpt, hu, H.unfold_leaf hnd]⟩
    | unary a c =>
      have hc : c < u := by have h := H.acyclic u hu; rw [hnd] at h; exact h
      rw [H.unfold_unary hnd (lt_trans hc hu)] at hs
      simp only [TermTree.subtrees, Finset.mem_insert] at hs
      rcases hs with rfl | hsc
      · exact ⟨u, H.mem_reach_self hu, by
          simp [TermHeap.unfoldOpt, hu, H.unfold_unary hnd (lt_trans hc hu)]⟩
      · obtain ⟨v, hv, hopt⟩ := ih c hc (lt_trans hc hu) s hsc
        rw [H.reach_unary hu hnd]
        exact ⟨v, Finset.mem_insert_of_mem hv, hopt⟩
    | binary a l r =>
      have hlr : l < u ∧ r < u := by have h := H.acyclic u hu; rw [hnd] at h; exact h
      rw [H.unfold_binary hnd (lt_trans hlr.1 hu) (lt_trans hlr.2 hu)] at hs
      simp only [TermTree.subtrees, Finset.mem_insert, Finset.mem_union] at hs
      rcases hs with rfl | hsl | hsr
      · exact ⟨u, H.mem_reach_self hu, by
          simp [TermHeap.unfoldOpt, hu,
            H.unfold_binary hnd (lt_trans hlr.1 hu) (lt_trans hlr.2 hu)]⟩
      · obtain ⟨v, hv, hopt⟩ := ih l hlr.1 (lt_trans hlr.1 hu) s hsl
        rw [H.reach_binary hu hnd]
        exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_union_left _ hv), hopt⟩
      · obtain ⟨v, hv, hopt⟩ := ih r hlr.2 (lt_trans hlr.2 hu) s hsr
        rw [H.reach_binary hu hnd]
        exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_union_right _ hv), hopt⟩

/-- Every reachable vertex unfolds to a subtree of the root's unfolding. -/
theorem TermHeap.unfold_mem_subtrees_of_reach {α : Type u} [DecidableEq α] {H : TermHeap α} :
    ∀ (u : ℕ) (hu : u < H.len) (v : ℕ) (hv : v ∈ H.reach u),
      H.unfold v (lt_of_le_of_lt (H.reach_le hv) hu) ∈ (H.unfold u hu).subtrees := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu v hv
    cases hnd : H.nodes[u]'hu with
    | leaf a =>
      rw [H.reach_leaf hu hnd, Finset.mem_singleton] at hv
      subst hv; exact TermTree.mem_subtrees_self _
    | unary a c =>
      have hc : c < u := by have h := H.acyclic u hu; rw [hnd] at h; exact h
      rw [H.reach_unary hu hnd, Finset.mem_insert] at hv
      rcases hv with rfl | hvc
      · exact TermTree.mem_subtrees_self _
      · rw [H.unfold_unary hnd (lt_trans hc hu)]
        exact Finset.mem_insert_of_mem (ih c hc (lt_trans hc hu) v hvc)
    | binary a l r =>
      have hlr : l < u ∧ r < u := by have h := H.acyclic u hu; rw [hnd] at h; exact h
      rw [H.reach_binary hu hnd, Finset.mem_insert, Finset.mem_union] at hv
      rcases hv with rfl | hvl | hvr
      · exact TermTree.mem_subtrees_self _
      · rw [H.unfold_binary hnd (lt_trans hlr.1 hu) (lt_trans hlr.2 hu)]
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (ih l hlr.1 (lt_trans hlr.1 hu) v hvl))
      · rw [H.unfold_binary hnd (lt_trans hlr.1 hu) (lt_trans hlr.2 hu)]
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (ih r hlr.2 (lt_trans hlr.2 hu) v hvr))

/-- Distinct-subtree count lower-bounds the reachable vertex count of any term DAG. -/
theorem TermDag.compressedSize_le_size {α : Type u} [DecidableEq α] (d : TermDag α) :
    d.unfold.compressedSize ≤ d.size := by
  unfold TermTree.compressedSize TermDag.size
  have hsub : d.unfold.subtrees.image some ⊆ (d.heap.reach d.root).image d.heap.unfoldOpt := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    obtain ⟨v, hv, hopt⟩ := d.heap.subtrees_subset_image_reach d.root d.root_lt s hs
    exact Finset.mem_image.mpr ⟨v, hv, hopt⟩
  calc d.unfold.subtrees.card
      = (d.unfold.subtrees.image some).card :=
        (Finset.card_image_of_injective _ (Option.some_injective (TermTree α))).symm
    _ ≤ ((d.heap.reach d.root).image d.heap.unfoldOpt).card := Finset.card_le_card hsub
    _ ≤ (d.heap.reach d.root).card := Finset.card_image_le

/-- Reachable vertex count of any term DAG is at most the total node count of its unfolding. -/
theorem TermDag.size_le_treeSize {α : Type u} (d : TermDag α) :
    d.size ≤ d.unfold.size := by
  unfold TermDag.size TermDag.unfold
  suffices h : ∀ (u : ℕ) (hu : u < d.heap.len), (d.heap.reach u).card ≤ (d.heap.unfold u hu).size by
    exact h d.root d.root_lt
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu
    cases hnd : d.heap.nodes[u]'hu with
    | leaf a =>
      rw [d.heap.reach_leaf hu hnd, d.heap.unfold_leaf hnd]
      simp [TermTree.size]
    | unary a c =>
      have hc : c < u := by have h := d.heap.acyclic u hu; rw [hnd] at h; exact h
      rw [d.heap.reach_unary hu hnd, d.heap.unfold_unary hnd (lt_trans hc hu)]
      simp only [TermTree.size]
      have h1 := Finset.card_insert_le u (d.heap.reach c)
      have ihc := ih c hc (lt_trans hc hu)
      omega
    | binary a l r =>
      have hlr : l < u ∧ r < u := by have h := d.heap.acyclic u hu; rw [hnd] at h; exact h
      rw [d.heap.reach_binary hu hnd,
        d.heap.unfold_binary hnd (lt_trans hlr.1 hu) (lt_trans hlr.2 hu)]
      simp only [TermTree.size]
      have h1 := Finset.card_insert_le u (d.heap.reach l ∪ d.heap.reach r)
      have h2 := Finset.card_union_le (d.heap.reach l) (d.heap.reach r)
      have ihl := ih l hlr.1 (lt_trans hlr.1 hu)
      have ihr := ih r hlr.2 (lt_trans hlr.2 hu)
      omega

/-- Maximal sharing invariant on a `TermHeap`: distinct vertices unfold to distinct trees. -/
def TermHeap.IsMaxShared {α : Type u} (H : TermHeap α) : Prop :=
  ∀ u₁ u₂ (hu₁ : u₁ < H.len) (hu₂ : u₂ < H.len), H.unfold u₁ hu₁ = H.unfold u₂ hu₂ → u₁ = u₂

/-- Maximal sharing invariant on a rooted `TermDag`: distinct reachable vertices unfold to
distinct trees. -/
def TermDag.IsCompressed {α : Type u} (d : TermDag α) : Prop :=
  ∀ u₁ (hu₁ : u₁ ∈ d.heap.reach d.root) u₂ (hu₂ : u₂ ∈ d.heap.reach d.root),
    d.heap.unfold u₁ (lt_of_le_of_lt (d.heap.reach_le hu₁) d.root_lt) =
      d.heap.unfold u₂ (lt_of_le_of_lt (d.heap.reach_le hu₂) d.root_lt) → u₁ = u₂

/-- A maximally shared (compressed) DAG has vertex count equal to its distinct-subtree count. -/
theorem TermDag.size_eq_compressedSize_of_isCompressed {α : Type u} [DecidableEq α]
    {d : TermDag α} (hcomp : d.IsCompressed) :
    d.size = d.unfold.compressedSize := by
  apply le_antisymm _ d.compressedSize_le_size
  unfold TermDag.size TermTree.compressedSize
  have hinj : Set.InjOn d.heap.unfoldOpt (d.heap.reach d.root) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : u₁ < d.heap.len := lt_of_le_of_lt (d.heap.reach_le hu₁) d.root_lt
    have h2 : u₂ < d.heap.len := lt_of_le_of_lt (d.heap.reach_le hu₂) d.root_lt
    simp only [TermHeap.unfoldOpt, h1, h2, ↓reduceDIte, Option.some.injEq] at heq
    exact hcomp u₁ hu₁ u₂ hu₂ heq
  have hsub : (d.heap.reach d.root).image d.heap.unfoldOpt ⊆ d.unfold.subtrees.image some := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    have hv_lt : v < d.heap.len := lt_of_le_of_lt (d.heap.reach_le hv) d.root_lt
    refine Finset.mem_image.mpr ⟨d.heap.unfold v hv_lt,
      d.heap.unfold_mem_subtrees_of_reach d.root d.root_lt v hv, ?_⟩
    simp [TermHeap.unfoldOpt, hv_lt]
  calc (d.heap.reach d.root).card
      = ((d.heap.reach d.root).image d.heap.unfoldOpt).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (d.unfold.subtrees.image some).card := Finset.card_le_card hsub
    _ = d.unfold.subtrees.card :=
        Finset.card_image_of_injective _ (Option.some_injective (TermTree α))

/-- Find an existing vertex index in `H` equal to `nd`, if one already exists. -/
def TermHeap.findNode {α : Type u} [DecidableEq α] (H : TermHeap α) (nd : DagNode α) :
    Option (Fin H.len) :=
  go 0
where
  go (i : ℕ) : Option (Fin H.len) :=
    if hi : i < H.len then
      if H.nodes[i]'hi = nd then some ⟨i, hi⟩ else go (i + 1)
    else none
  termination_by H.len - i

private theorem findNode_go_spec {α : Type u} [DecidableEq α] (H : TermHeap α) (nd : DagNode α) :
    ∀ i, (∀ idx, TermHeap.findNode.go H nd i = some idx → H.nodes[idx.1]'idx.2 = nd) ∧
      (TermHeap.findNode.go H nd i = none →
        ∀ j, i ≤ j → (hj : j < H.len) → H.nodes[j]'hj ≠ nd) := by
  intro i
  fun_induction TermHeap.findNode.go H nd i with
  | case1 i hi heq =>
    exact ⟨fun idx h ↦ by injection h with h; subst h; exact heq, fun h ↦ by cases h⟩
  | case2 i hi hne ih =>
    refine ⟨ih.1, fun hnone j hij hj ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; exact hne
    · exact ih.2 hnone j (by omega) hj
  | case3 i hni =>
    refine ⟨(fun _ h ↦ by cases h), (fun _ j hij hj ↦ by omega)⟩

/-- If `findNode` returns `some idx`, then vertex `idx` equals `nd`. -/
theorem TermHeap.findNode_some {α : Type u} [DecidableEq α] {H : TermHeap α} {nd : DagNode α}
    {idx : Fin H.len} (h : H.findNode nd = some idx) : H.nodes[idx.1]'idx.2 = nd :=
  (findNode_go_spec H nd 0).1 idx h

/-- If `findNode` returns `none`, then no vertex in `H` equals `nd`. -/
theorem TermHeap.findNode_none {α : Type u} [DecidableEq α] {H : TermHeap α} {nd : DagNode α}
    (h : H.findNode nd = none) (j : ℕ) (hj : j < H.len) : H.nodes[j]'hj ≠ nd :=
  (findNode_go_spec H nd 0).2 h j (Nat.zero_le j) hj

private theorem unfold_ne_pushed_of_lt {α : Type u} {H : TermHeap α} {nd : DagNode α}
    (hnd : nd.ChildrenLt H.len) (hms : H.IsMaxShared)
    (hnone : ∀ j (hj : j < H.len), H.nodes[j]'hj ≠ nd)
    {u : ℕ} (hu : u < H.len) :
    (H.push nd hnd).unfold u (lt_of_lt_of_le hu (H.prefix_push nd hnd).1) ≠
      (H.push nd hnd).unfold H.len (H.lt_len_push nd hnd) := by
  intro hunf
  set H' := H.push nd hnd
  have hpre : H.Prefix H' := H.prefix_push nd hnd
  have hlen : H.len < H'.len := H.lt_len_push nd hnd
  have hu' : u < H'.len := lt_of_lt_of_le hu hpre.1
  have hnd_top : H'.nodes[H.len]'hlen = nd := H.getElem_push_self nd hnd
  have hnd_u : H'.nodes[u]'hu' = H.nodes[u]'hu := (hpre.2 u hu hu').symm
  have hne := hnone u hu
  cases hnode : H.nodes[u]'hu with
  | leaf a₁ =>
    cases hnd_eq : nd with
    | leaf a₂ =>
      rw [hnd_eq] at hnd_top hne
      rw [H'.unfold_leaf (hnd_u.trans hnode), H'.unfold_leaf hnd_top] at hunf
      injection hunf with ha; subst ha; exact hne hnode
    | unary a₂ c₂ =>
      have hc₂ : c₂ < H.len := by rw [hnd_eq] at hnd; exact hnd
      rw [hnd_eq] at hnd_top
      rw [H'.unfold_leaf (hnd_u.trans hnode), H'.unfold_unary hnd_top (lt_trans hc₂ hlen)] at hunf
      cases hunf
    | binary a₂ l₂ r₂ =>
      have hlr₂ : l₂ < H.len ∧ r₂ < H.len := by rw [hnd_eq] at hnd; exact hnd
      rw [hnd_eq] at hnd_top
      rw [H'.unfold_leaf (hnd_u.trans hnode),
        H'.unfold_binary hnd_top (lt_trans hlr₂.1 hlen) (lt_trans hlr₂.2 hlen)] at hunf
      cases hunf
  | unary a₁ c₁ =>
    have hc₁ : c₁ < u := by have h := H.acyclic u hu; rw [hnode] at h; exact h
    cases hnd_eq : nd with
    | leaf a₂ =>
      rw [hnd_eq] at hnd_top
      rw [H'.unfold_unary (hnd_u.trans hnode) (lt_trans hc₁ hu'), H'.unfold_leaf hnd_top] at hunf
      cases hunf
    | unary a₂ c₂ =>
      have hc₂ : c₂ < H.len := by rw [hnd_eq] at hnd; exact hnd
      rw [hnd_eq] at hnd_top hne
      rw [H'.unfold_unary (hnd_u.trans hnode) (lt_trans hc₁ hu'),
        H'.unfold_unary hnd_top (lt_trans hc₂ hlen)] at hunf
      injection hunf with ha hcu; subst ha
      have hc_eq : c₁ = c₂ := hms c₁ c₂ (lt_trans hc₁ hu) hc₂ (by
        rw [H.unfold_prefix_eq hpre c₁ (lt_trans hc₁ hu) (lt_trans hc₁ hu'),
          H.unfold_prefix_eq hpre c₂ hc₂ (lt_trans hc₂ hlen)]
        exact hcu)
      subst hc_eq; exact hne hnode
    | binary a₂ l₂ r₂ =>
      have hlr₂ : l₂ < H.len ∧ r₂ < H.len := by rw [hnd_eq] at hnd; exact hnd
      rw [hnd_eq] at hnd_top
      rw [H'.unfold_unary (hnd_u.trans hnode) (lt_trans hc₁ hu'),
        H'.unfold_binary hnd_top (lt_trans hlr₂.1 hlen) (lt_trans hlr₂.2 hlen)] at hunf
      cases hunf
  | binary a₁ l₁ r₁ =>
    have hlr₁ : l₁ < u ∧ r₁ < u := by have h := H.acyclic u hu; rw [hnode] at h; exact h
    cases hnd_eq : nd with
    | leaf a₂ =>
      rw [hnd_eq] at hnd_top
      rw [H'.unfold_binary (hnd_u.trans hnode) (lt_trans hlr₁.1 hu') (lt_trans hlr₁.2 hu'),
        H'.unfold_leaf hnd_top] at hunf
      cases hunf
    | unary a₂ c₂ =>
      have hc₂ : c₂ < H.len := by rw [hnd_eq] at hnd; exact hnd
      rw [hnd_eq] at hnd_top
      rw [H'.unfold_binary (hnd_u.trans hnode) (lt_trans hlr₁.1 hu') (lt_trans hlr₁.2 hu'),
        H'.unfold_unary hnd_top (lt_trans hc₂ hlen)] at hunf
      cases hunf
    | binary a₂ l₂ r₂ =>
      have hlr₂ : l₂ < H.len ∧ r₂ < H.len := by rw [hnd_eq] at hnd; exact hnd
      rw [hnd_eq] at hnd_top hne
      rw [H'.unfold_binary (hnd_u.trans hnode) (lt_trans hlr₁.1 hu') (lt_trans hlr₁.2 hu'),
        H'.unfold_binary hnd_top (lt_trans hlr₂.1 hlen) (lt_trans hlr₂.2 hlen)] at hunf
      injection hunf with ha hl hr; subst ha
      have hl_eq : l₁ = l₂ := hms l₁ l₂ (lt_trans hlr₁.1 hu) hlr₂.1 (by
        rw [H.unfold_prefix_eq hpre l₁ (lt_trans hlr₁.1 hu) (lt_trans hlr₁.1 hu'),
          H.unfold_prefix_eq hpre l₂ hlr₂.1 (lt_trans hlr₂.1 hlen)]
        exact hl)
      have hr_eq : r₁ = r₂ := hms r₁ r₂ (lt_trans hlr₁.2 hu) hlr₂.2 (by
        rw [H.unfold_prefix_eq hpre r₁ (lt_trans hlr₁.2 hu) (lt_trans hlr₁.2 hu'),
          H.unfold_prefix_eq hpre r₂ hlr₂.2 (lt_trans hlr₂.2 hlen)]
        exact hr)
      subst hl_eq hr_eq; exact hne hnode

/-- Hash-consing node allocation: reuses an existing equal vertex if present, otherwise appends
`nd` to `H`. -/
def TermHeap.hashCons {α : Type u} [DecidableEq α] (H : TermHeap α) (nd : DagNode α)
    (hnd : nd.ChildrenLt H.len) : TermHeap α × ℕ :=
  match H.findNode nd with
  | some idx => (H, idx.1)
  | none => (H.push nd hnd, H.len)

/-- `hashCons` extends the heap, places an equal node at the returned index, and preserves
maximal sharing. -/
theorem TermHeap.hashCons_spec {α : Type u} [DecidableEq α] (H : TermHeap α) (nd : DagNode α)
    (hnd : nd.ChildrenLt H.len) (hms : H.IsMaxShared) :
    let res := H.hashCons nd hnd
    H.Prefix res.1 ∧
    ∃ hr : res.2 < res.1.len,
      res.1.nodes[res.2]'hr = nd ∧ res.1.IsMaxShared := by
  dsimp only [TermHeap.hashCons]
  cases hf : H.findNode nd with
  | some idx =>
    exact ⟨TermHeap.Prefix.refl H, idx.2, H.findNode_some hf, hms⟩
  | none =>
    dsimp only
    have hpre := H.prefix_push nd hnd
    refine ⟨hpre, H.lt_len_push nd hnd, H.getElem_push_self nd hnd, ?_⟩
    intro u₁ u₂ hu₁ hu₂ hunf
    have hlen_eq : (H.push nd hnd).len = H.len + 1 := H.len_push nd hnd
    by_cases h1 : u₁ < H.len
    · by_cases h2 : u₂ < H.len
      · have heq : H.unfold u₁ h1 = H.unfold u₂ h2 := by
          rw [H.unfold_prefix_eq hpre u₁ h1 hu₁, H.unfold_prefix_eq hpre u₂ h2 hu₂]
          exact hunf
        exact hms u₁ u₂ h1 h2 heq
      · have hu2_eq : u₂ = H.len := by omega
        subst hu2_eq
        exact absurd hunf (unfold_ne_pushed_of_lt hnd hms (H.findNode_none hf) h1)
    · by_cases h2 : u₂ < H.len
      · have hu1_eq : u₁ = H.len := by omega
        subst hu1_eq
        exact absurd hunf.symm (unfold_ne_pushed_of_lt hnd hms (H.findNode_none hf) h2)
      · omega

/-- Result bundle for allocating a `TermTree` into a `TermHeap`, carrying its prefix witness. -/
structure AllocResult {α : Type u} (H : TermHeap α) : Type u where
  /-- Resulting extended heap. -/
  heap : TermHeap α
  /-- Root index of the newly allocated tree. -/
  root : ℕ
  /-- The root index is valid in `heap`. -/
  root_lt : root < heap.len
  /-- The original heap is a prefix of `heap`. -/
  isPrefix : H.Prefix heap

private def TermHeap.hashConsRes {α : Type u} [DecidableEq α] (H : TermHeap α) (nd : DagNode α)
    (hnd : nd.ChildrenLt H.len) : AllocResult H :=
  match H.findNode nd with
  | some idx => ⟨H, idx.1, idx.2, TermHeap.Prefix.refl H⟩
  | none => ⟨H.push nd hnd, H.len, H.lt_len_push nd hnd, H.prefix_push nd hnd⟩

/-- Bottom-up hash-consing allocation of a `TermTree` into a `TermHeap`. -/
def TermHeap.allocCompressed {α : Type u} [DecidableEq α] (H : TermHeap α) :
    TermTree α → AllocResult H
  | .leaf a => H.hashConsRes (.leaf a) trivial
  | .unary a c =>
    let res := H.allocCompressed c
    let r := res.heap.hashConsRes (.unary a res.root) res.root_lt
    ⟨r.heap, r.root, r.root_lt, res.isPrefix.trans r.isPrefix⟩
  | .binary a l r =>
    let res₁ := H.allocCompressed l
    let res₂ := res₁.heap.allocCompressed r
    let hlt₁ : res₁.root < res₂.heap.len := lt_of_lt_of_le res₁.root_lt res₂.isPrefix.1
    let r' := res₂.heap.hashConsRes (.binary a res₁.root res₂.root) ⟨hlt₁, res₂.root_lt⟩
    ⟨r'.heap, r'.root, r'.root_lt, (res₁.isPrefix.trans res₂.isPrefix).trans r'.isPrefix⟩

private theorem hashConsRes_spec {α : Type u} [DecidableEq α] (H : TermHeap α) (nd : DagNode α)
    (hnd : nd.ChildrenLt H.len) (hms : H.IsMaxShared) :
    let res := H.hashConsRes nd hnd
    res.heap.nodes[res.root]'res.root_lt = nd ∧ res.heap.IsMaxShared := by
  have h := H.hashCons_spec nd hnd hms
  dsimp only [TermHeap.hashConsRes, TermHeap.hashCons] at h ⊢
  cases hf : H.findNode nd with
  | some idx =>
    simp only [hf] at h
    exact ⟨h.2.choose_spec.1, h.2.choose_spec.2⟩
  | none =>
    simp only [hf] at h
    exact ⟨h.2.choose_spec.1, h.2.choose_spec.2⟩

/-- Specification of `allocCompressed`: preserves maximal sharing and exact unfolding. -/
theorem TermHeap.allocCompressed_spec {α : Type u} [DecidableEq α] :
    ∀ (t : TermTree α) (H : TermHeap α), H.IsMaxShared →
      let res := H.allocCompressed t
      res.heap.IsMaxShared ∧ res.heap.unfold res.root res.root_lt = t := by
  intro t
  induction t with
  | leaf a =>
    intro H hms
    obtain ⟨hnd, hms'⟩ := hashConsRes_spec H (.leaf a) trivial hms
    exact ⟨hms', (H.hashConsRes (.leaf a) trivial).heap.unfold_leaf hnd⟩
  | unary a c ihc =>
    intro H hms
    obtain ⟨hms1, hunf1⟩ := ihc H hms
    set res1 := H.allocCompressed c
    obtain ⟨hnd, hms2⟩ := hashConsRes_spec res1.heap (.unary a res1.root) res1.root_lt hms1
    set r := res1.heap.hashConsRes (.unary a res1.root) res1.root_lt
    have hc_lt : res1.root < r.heap.len := lt_of_lt_of_le res1.root_lt r.isPrefix.1
    refine ⟨hms2, ?_⟩
    change r.heap.unfold r.root r.root_lt = .unary a c
    rw [r.heap.unfold_unary hnd hc_lt,
      ← res1.heap.unfold_prefix_eq r.isPrefix res1.root res1.root_lt hc_lt, hunf1]
  | binary a l r ihl ihr =>
    intro H hms
    obtain ⟨hms1, hunf1⟩ := ihl H hms
    set res1 := H.allocCompressed l
    obtain ⟨hms2, hunf2⟩ := ihr res1.heap hms1
    set res2 := res1.heap.allocCompressed r
    have hlt1 : res1.root < res2.heap.len := lt_of_lt_of_le res1.root_lt res2.isPrefix.1
    obtain ⟨hnd, hms3⟩ :=
      hashConsRes_spec res2.heap (.binary a res1.root res2.root) ⟨hlt1, res2.root_lt⟩ hms2
    set r' := res2.heap.hashConsRes (.binary a res1.root res2.root) ⟨hlt1, res2.root_lt⟩
    have h1_lt : res1.root < r'.heap.len := lt_of_lt_of_le hlt1 r'.isPrefix.1
    have h2_lt : res2.root < r'.heap.len := lt_of_lt_of_le res2.root_lt r'.isPrefix.1
    refine ⟨hms3, ?_⟩
    change r'.heap.unfold r'.root r'.root_lt = .binary a l r
    rw [r'.heap.unfold_binary hnd h1_lt h2_lt,
      ← res2.heap.unfold_prefix_eq r'.isPrefix res1.root hlt1 h1_lt,
      ← res1.heap.unfold_prefix_eq res2.isPrefix res1.root res1.root_lt hlt1, hunf1,
      ← res2.heap.unfold_prefix_eq r'.isPrefix res2.root res2.root_lt h2_lt, hunf2]

/-- Compress any rooted `TermDag` into a bisimilar maximally shared DAG. -/
def TermDag.compress {α : Type u} [DecidableEq α] (d : TermDag α) : TermDag α :=
  let res := (TermHeap.empty α).allocCompressed d.unfold
  ⟨res.heap, res.root, res.root_lt⟩

/-- `TermDag.compress` preserves the unfolded `TermTree`. -/
theorem TermDag.compress_unfold {α : Type u} [DecidableEq α] (d : TermDag α) :
    d.compress.unfold = d.unfold := by
  have hms0 : (TermHeap.empty α).IsMaxShared := fun _ _ h₁ _ _ ↦ absurd h₁ (Nat.not_lt_zero _)
  exact ((TermHeap.empty α).allocCompressed_spec d.unfold hms0).2

/-- `TermDag.compress` produces a bisimilar DAG. -/
theorem TermDag.compress_bisim {α : Type u} [DecidableEq α] (d : TermDag α) :
    d.compress.Bisim d :=
  (TermDag.bisim_iff_unfold_eq d.compress d).mpr d.compress_unfold

/-- `TermDag.compress` produces a maximally shared (compressed) DAG. -/
theorem TermDag.compress_isCompressed {α : Type u} [DecidableEq α] (d : TermDag α) :
    d.compress.IsCompressed := by
  have hms0 : (TermHeap.empty α).IsMaxShared := fun _ _ h₁ _ _ ↦ absurd h₁ (Nat.not_lt_zero _)
  have hms := ((TermHeap.empty α).allocCompressed_spec d.unfold hms0).1
  intro u₁ hu₁ u₂ hu₂ heq
  exact hms u₁ u₂ _ _ heq

/-- `TermDag.compress` attains vertex count equal to `d.unfold.compressedSize`. -/
theorem TermDag.compress_size {α : Type u} [DecidableEq α] (d : TermDag α) :
    d.compress.size = d.unfold.compressedSize := by
  rw [d.compress.size_eq_compressedSize_of_isCompressed d.compress_isCompressed, d.compress_unfold]

/-- Optimality of hash-consing compression: `d.compress` attains the minimum reachable vertex
count among all DAGs bisimilar to `d`. -/
theorem TermDag.compress_isLeast {α : Type u} [DecidableEq α] (d : TermDag α) :
    ∀ d' : TermDag α, d'.Bisim d → d.compress.size ≤ d'.size := by
  intro d' hbis
  rw [d.compress_size, ← (TermDag.bisim_iff_unfold_eq d' d).mp hbis]
  exact d'.compressedSize_le_size

/-- Unshared tree allocation of a `TermTree` into a `TermHeap` (allocating fresh vertices for
every node). -/
def TermHeap.allocTree {α : Type u} (H : TermHeap α) : TermTree α → AllocResult H
  | .leaf a =>
    ⟨H.push (.leaf a) trivial, H.len, H.lt_len_push (.leaf a) trivial,
      H.prefix_push (.leaf a) trivial⟩
  | .unary a c =>
    let res := H.allocTree c
    let nd : DagNode α := .unary a res.root
    let hnd : nd.ChildrenLt res.heap.len := res.root_lt
    ⟨res.heap.push nd hnd, res.heap.len, res.heap.lt_len_push nd hnd,
      res.isPrefix.trans (res.heap.prefix_push nd hnd)⟩
  | .binary a l r =>
    let res₁ := H.allocTree l
    let res₂ := res₁.heap.allocTree r
    let hlt₁ : res₁.root < res₂.heap.len := lt_of_lt_of_le res₁.root_lt res₂.isPrefix.1
    let nd : DagNode α := .binary a res₁.root res₂.root
    let hnd : nd.ChildrenLt res₂.heap.len := ⟨hlt₁, res₂.root_lt⟩
    ⟨res₂.heap.push nd hnd, res₂.heap.len, res₂.heap.lt_len_push nd hnd,
      (res₁.isPrefix.trans res₂.isPrefix).trans (res₂.heap.prefix_push nd hnd)⟩

/-- Specification of `allocTree`: exact unfolding, disjoint fresh vertex range, and exact
reachable vertex count `t.size`. -/
theorem TermHeap.allocTree_spec {α : Type u} :
    ∀ (t : TermTree α) (H : TermHeap α),
      let res := H.allocTree t
      res.heap.unfold res.root res.root_lt = t ∧
      (∀ v ∈ res.heap.reach res.root, H.len ≤ v) ∧
      (res.heap.reach res.root).card = t.size := by
  intro t
  induction t with
  | leaf a =>
    intro H
    have hlt := H.lt_len_push (.leaf a) trivial
    have hnd := H.getElem_push_self (.leaf a) trivial
    refine ⟨(H.push (.leaf a) trivial).unfold_leaf hnd, ?_, ?_⟩
    · intro v hv
      change v ∈ (H.push (.leaf a) trivial).reach H.len at hv
      rw [(H.push (.leaf a) trivial).reach_leaf hlt hnd, Finset.mem_singleton] at hv
      exact hv ▸ le_refl H.len
    · change ((H.push (.leaf a) trivial).reach H.len).card = (TermTree.leaf a).size
      rw [(H.push (.leaf a) trivial).reach_leaf hlt hnd]
      simp [TermTree.size]
  | unary a c ihc =>
    intro H
    obtain ⟨hunf1, hge1, hcard1⟩ := ihc H
    set res1 := H.allocTree c
    let nd : DagNode α := .unary a res1.root
    let hnd_lt : nd.ChildrenLt res1.heap.len := res1.root_lt
    let H2 := res1.heap.push nd hnd_lt
    have hpre2 := res1.heap.prefix_push nd hnd_lt
    have hlt2 := res1.heap.lt_len_push nd hnd_lt
    have hnd := res1.heap.getElem_push_self nd hnd_lt
    have hreach : H2.reach res1.heap.len = insert res1.heap.len (res1.heap.reach res1.root) := by
      rw [H2.reach_unary hlt2 hnd,
        ← res1.heap.reach_prefix_eq hpre2 res1.root res1.root_lt]
    have hnotmem : res1.heap.len ∉ res1.heap.reach res1.root := fun hm ↦ by
      have := res1.heap.reach_le hm; have := res1.root_lt; omega
    refine ⟨?_, ?_, ?_⟩
    · have hc_lt : res1.root < H2.len := lt_of_lt_of_le res1.root_lt hpre2.1
      change H2.unfold res1.heap.len hlt2 = .unary a c
      rw [H2.unfold_unary hnd hc_lt,
        ← res1.heap.unfold_prefix_eq hpre2 res1.root res1.root_lt hc_lt, hunf1]
    · intro v hv
      change v ∈ H2.reach res1.heap.len at hv
      rw [hreach, Finset.mem_insert] at hv
      rcases hv with rfl | hv1
      · exact res1.isPrefix.1
      · exact hge1 v hv1
    · change (H2.reach res1.heap.len).card = (TermTree.unary a c).size
      rw [hreach, Finset.card_insert_of_notMem hnotmem, hcard1]
      simp [TermTree.size]; omega
  | binary a l r ihl ihr =>
    intro H
    obtain ⟨hunf1, hge1, hcard1⟩ := ihl H
    set res1 := H.allocTree l
    obtain ⟨hunf2, hge2, hcard2⟩ := ihr res1.heap
    set res2 := res1.heap.allocTree r
    have hlt1 : res1.root < res2.heap.len := lt_of_lt_of_le res1.root_lt res2.isPrefix.1
    let nd : DagNode α := .binary a res1.root res2.root
    let hnd_lt : nd.ChildrenLt res2.heap.len := ⟨hlt1, res2.root_lt⟩
    let H3 := res2.heap.push nd hnd_lt
    have hpre3 := res2.heap.prefix_push nd hnd_lt
    have hlt3 := res2.heap.lt_len_push nd hnd_lt
    have hnd := res2.heap.getElem_push_self nd hnd_lt
    have hreach : H3.reach res2.heap.len =
        insert res2.heap.len (res1.heap.reach res1.root ∪ res2.heap.reach res2.root) := by
      rw [H3.reach_binary hlt3 hnd,
        ← res2.heap.reach_prefix_eq hpre3 res1.root hlt1,
        ← res1.heap.reach_prefix_eq res2.isPrefix res1.root res1.root_lt,
        ← res2.heap.reach_prefix_eq hpre3 res2.root res2.root_lt]
    have hdisj : Disjoint (res1.heap.reach res1.root) (res2.heap.reach res2.root) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 : v < res1.heap.len := lt_of_le_of_lt (res1.heap.reach_le hv1) res1.root_lt
      have h2 : res1.heap.len ≤ v := hge2 v hv2
      omega
    have hnotmem : res2.heap.len ∉ (res1.heap.reach res1.root ∪ res2.heap.reach res2.root) := by
      simp only [Finset.mem_union, not_or]
      constructor
      · intro hm
        have := res1.heap.reach_le hm; have := res1.root_lt; have := res2.isPrefix.1; omega
      · intro hm
        have := res2.heap.reach_le hm; have := res2.root_lt; omega
    refine ⟨?_, ?_, ?_⟩
    · have h1_lt : res1.root < H3.len := lt_of_lt_of_le hlt1 hpre3.1
      have h2_lt : res2.root < H3.len := lt_of_lt_of_le res2.root_lt hpre3.1
      change H3.unfold res2.heap.len hlt3 = .binary a l r
      rw [H3.unfold_binary hnd h1_lt h2_lt,
        ← res2.heap.unfold_prefix_eq hpre3 res1.root hlt1 h1_lt,
        ← res1.heap.unfold_prefix_eq res2.isPrefix res1.root res1.root_lt hlt1, hunf1,
        ← res2.heap.unfold_prefix_eq hpre3 res2.root res2.root_lt h2_lt, hunf2]
    · intro v hv
      change v ∈ H3.reach res2.heap.len at hv
      rw [hreach, Finset.mem_insert, Finset.mem_union] at hv
      rcases hv with rfl | hv1 | hv2
      · exact le_trans res1.isPrefix.1 res2.isPrefix.1
      · exact hge1 v hv1
      · exact le_trans res1.isPrefix.1 (hge2 v hv2)
    · change (H3.reach res2.heap.len).card = (TermTree.binary a l r).size
      rw [hreach, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj,
        hcard1, hcard2]
      simp [TermTree.size]; omega

/-- Expand any rooted `TermDag` into a bisimilar unshared tree-structured DAG. -/
def TermDag.expand {α : Type u} (d : TermDag α) : TermDag α :=
  let res := (TermHeap.empty α).allocTree d.unfold
  ⟨res.heap, res.root, res.root_lt⟩

/-- `TermDag.expand` preserves the unfolded `TermTree`. -/
theorem TermDag.expand_unfold {α : Type u} (d : TermDag α) :
    d.expand.unfold = d.unfold :=
  ((TermHeap.empty α).allocTree_spec d.unfold).1

/-- `TermDag.expand` produces a bisimilar DAG. -/
theorem TermDag.expand_bisim {α : Type u} (d : TermDag α) :
    d.expand.Bisim d :=
  (TermDag.bisim_iff_unfold_eq d.expand d).mpr d.expand_unfold

/-- `TermDag.expand` attains vertex count equal to `d.unfold.size`. -/
theorem TermDag.expand_size {α : Type u} (d : TermDag α) :
    d.expand.size = d.unfold.size :=
  ((TermHeap.empty α).allocTree_spec d.unfold).2.2

/-- Maximality of tree expansion: `d.expand` attains the maximum reachable vertex count among all
DAGs bisimilar to `d`. -/
theorem TermDag.expand_isGreatest {α : Type u} (d : TermDag α) :
    ∀ d' : TermDag α, d'.Bisim d → d'.size ≤ d.expand.size := by
  intro d' hbis
  rw [d.expand_size, ← (TermDag.bisim_iff_unfold_eq d' d).mp hbis]
  exact d'.size_le_treeSize

end CslibFrontier.DataStructure
