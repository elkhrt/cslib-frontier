module

public import CslibFrontier.Computability.Circuit.NNF.Basic
public import CslibFrontier.Computability.Communication.FoolingSet
public import CslibFrontier.Computability.Communication.Functions

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Structured DNNFs, V-Trees, Rectangle Covers, and Communication Lower Bounds

A *v-tree* (`VTree ι`) over a finite variable set `ι` is a full rooted binary tree whose leaves are
in bijection with `ι`. A negation normal form circuit (`Cslib.Circuits.NNF ι N`) is *structured* by
a v-tree `T` (`IsStructuredBy`) when every conjunction gate respects some internal node of `T`,
placing the variables of its two children in the left and right subtrees of that node. Every
structured NNF is automatically decomposable (`IsStructuredBy.isDecomposable`), forming an
**SDNNF**; a deterministic structured NNF is a **d-SDNNF** (`IsDSDNNF`).

At any node `u` of the structuring v-tree `T`, splitting `ι` into `X = leavesAt u` and `ι \ X`:
* Every SDNNF `C` structured by `T` induces a monochromatic rectangle cover of `C.toFun⁻¹(true)`
  indexed by the nodes of `C` (`sdnnf_exists_rectangle_cover`), hence of size at most `C.size`.
* Every d-SDNNF `C` structured by `T` induces a pairwise disjoint monochromatic rectangle partition
  of `C.toFun⁻¹(true)` indexed by the nodes of `C` (`dsdnnf_exists_disjoint_rectangle_cover`).

Combining these decompositions with communication-complexity lower bounds yields exponential size
lower bounds for structured circuits respecting a separating v-tree:
* Any disjoint rectangle partition of `setIntersection n` has at least `2 ^ n - 1` rectangles via
  linear independence of the disjointness matrix over `ℚ`
  (`two_pow_sub_one_le_of_disjoint_rectangle_partition_setIntersection`), giving
  `2 ^ n - 1 ≤ C.size` for any separating d-SDNNF (`dsdnnf_setIntersection_size_ge`).
* Any rectangle cover of `dualSetDisj n` has at least `2 ^ n` rectangles via the fooling set for
  disjointness (`two_pow_le_of_rectangle_cover_dualSetDisj`), giving `2 ^ n ≤ C.size` for any
  separating SDNNF (`sdnnf_dualSetDisj_size_ge`).

## Main definitions

* `CslibFrontier.Circuits.NNF.VTreeBin`, `CslibFrontier.Circuits.NNF.VTree`: full binary trees and
  v-trees over a variable type `ι`.
* `CslibFrontier.Circuits.NNF.IsStructuredBy`, `CslibFrontier.Circuits.NNF.IsDSDNNF`: structured
  and deterministic structured NNF predicates on `Cslib.Circuits.NNF`.
* `CslibFrontier.Circuits.NNF.setIntersection`, `CslibFrontier.Circuits.NNF.dualSetDisj`: the set
  intersection and dual set disjunction communication functions.

## Main results

* `CslibFrontier.Circuits.NNF.IsStructuredBy.isDecomposable`: structured NNF circuits are
  decomposable.
* `CslibFrontier.Circuits.NNF.sdnnf_exists_rectangle_cover`: rectangle cover at any v-tree node
  for structured NNFs.
* `CslibFrontier.Circuits.NNF.dsdnnf_exists_disjoint_rectangle_cover`: pairwise disjoint rectangle
  partition at any v-tree node for deterministic structured NNFs.
* `CslibFrontier.Circuits.NNF.dsdnnf_setIntersection_size_ge`: `2 ^ n - 1` size lower bound for
  d-SDNNFs computing set intersection under a separating v-tree.
* `CslibFrontier.Circuits.NNF.sdnnf_dualSetDisj_size_ge`: `2 ^ n` size lower bound for SDNNFs
  computing dual set disjunction under a separating v-tree.
-/

public section

namespace CslibFrontier.Circuits.NNF

open Cslib.Circuits

/-! ### Binary Trees and V-Trees -/

section VTree

/-- A full rooted ordered binary tree with leaves labeled in `ι`. -/
inductive VTreeBin (ι : Type*) where
  /-- A leaf carrying variable label `i`. -/
  | leaf (i : ι)
  /-- An internal node with left and right subtrees. -/
  | node (left right : VTreeBin ι)
  deriving DecidableEq, Repr

namespace VTreeBin

variable {ι : Type*}

/-- Left-to-right list of leaf labels of a `VTreeBin`. -/
def leavesList : VTreeBin ι → List ι
  | .leaf i => [i]
  | .node l r => l.leavesList ++ r.leavesList

/-- Leaf list of a leaf node. -/
@[simp]
theorem leavesList_leaf (i : ι) : (VTreeBin.leaf i).leavesList = [i] := by rfl

/-- Leaf list of an internal node. -/
@[simp]
theorem leavesList_node (l r : VTreeBin ι) :
    (VTreeBin.node l r).leavesList = l.leavesList ++ r.leavesList := by rfl

/-- Finite set of leaf labels of a `VTreeBin`. -/
def leaves [DecidableEq ι] (T : VTreeBin ι) : Finset ι :=
  T.leavesList.toFinset

/-- Membership in `T.leaves` matches membership in `T.leavesList`. -/
@[simp]
theorem mem_leaves_iff [DecidableEq ι] {T : VTreeBin ι} {i : ι} :
    i ∈ T.leaves ↔ i ∈ T.leavesList :=
  List.mem_toFinset

/-- Leaf set of a leaf node. -/
@[simp]
theorem leaves_leaf [DecidableEq ι] (i : ι) : (VTreeBin.leaf i).leaves = {i} := by
  simp [leaves, leavesList]

/-- Leaf set of an internal node. -/
@[simp]
theorem leaves_node [DecidableEq ι] (l r : VTreeBin ι) :
    (VTreeBin.node l r).leaves = l.leaves ∪ r.leaves := by
  simp [leaves, leavesList]

/-- Node address inside a `VTreeBin`. -/
inductive Pos : VTreeBin ι → Type _ where
  /-- The root position. -/
  | here {T : VTreeBin ι} : Pos T
  /-- A position in the left child subtree. -/
  | left {l r : VTreeBin ι} (p : Pos l) : Pos (.node l r)
  /-- A position in the right child subtree. -/
  | right {l r : VTreeBin ι} (p : Pos r) : Pos (.node l r)
  deriving DecidableEq

/-- Subtree rooted at position `p`. -/
def subtreeAt : {T : VTreeBin ι} → Pos T → VTreeBin ι
  | T, .here => T
  | .node _ _, .left p => subtreeAt p
  | .node _ _, .right p => subtreeAt p

/-- Subtree at `.here`. -/
@[simp]
theorem subtreeAt_here (T : VTreeBin ι) : subtreeAt (Pos.here (T := T)) = T := by rfl

/-- Subtree at `.left p`. -/
@[simp]
theorem subtreeAt_left {l r : VTreeBin ι} (p : Pos l) :
    subtreeAt (Pos.left (r := r) p) = subtreeAt p := by rfl

/-- Subtree at `.right p`. -/
@[simp]
theorem subtreeAt_right {l r : VTreeBin ι} (p : Pos r) :
    subtreeAt (Pos.right (l := l) p) = subtreeAt p := by rfl

/-- Leaf set of the subtree rooted at position `p`. -/
def leavesAt [DecidableEq ι] {T : VTreeBin ι} (p : Pos T) : Finset ι :=
  (subtreeAt p).leaves

/-- Definitional relation between `leavesAt` and `subtreeAt`. -/
theorem leavesAt_eq_leaves_subtreeAt [DecidableEq ι] {T : VTreeBin ι} (p : Pos T) :
    leavesAt p = (subtreeAt p).leaves := by rfl

/-- Leaf set at `.here`. -/
@[simp]
theorem leavesAt_here [DecidableEq ι] (T : VTreeBin ι) :
    leavesAt (Pos.here (T := T)) = T.leaves := by rfl

/-- Leaf set at `.left p`. -/
@[simp]
theorem leavesAt_left [DecidableEq ι] {l r : VTreeBin ι} (p : Pos l) :
    leavesAt (Pos.left (r := r) p) = leavesAt p := by rfl

/-- Leaf set at `.right p`. -/
@[simp]
theorem leavesAt_right [DecidableEq ι] {l r : VTreeBin ι} (p : Pos r) :
    leavesAt (Pos.right (l := l) p) = leavesAt p := by rfl

/-- Leaves of any subtree are contained in the leaves of the full tree. -/
theorem leavesAt_subset_leaves [DecidableEq ι] :
    ∀ {T : VTreeBin ι} (p : Pos T), leavesAt p ⊆ T.leaves
  | _, .here => subset_rfl
  | .node l r, .left p => by
    rw [leavesAt_left, leaves_node]
    exact (leavesAt_subset_leaves p).trans Finset.subset_union_left
  | .node l r, .right p => by
    rw [leavesAt_right, leaves_node]
    exact (leavesAt_subset_leaves p).trans Finset.subset_union_right

/-- Descend to the left child of a position whose subtree is `.node l r`. -/
def Pos.goLeft : {T : VTreeBin ι} → (p : Pos T) → {l r : VTreeBin ι} →
    subtreeAt p = .node l r → Pos T
  | .leaf _, .here, _, _, h => by cases h
  | .node _ _, .here, _, _, _ => .left .here
  | .node _ _, .left p, _, _, h => .left (p.goLeft h)
  | .node _ _, .right p, _, _, h => .right (p.goLeft h)

/-- Descend to the right child of a position whose subtree is `.node l r`. -/
def Pos.goRight : {T : VTreeBin ι} → (p : Pos T) → {l r : VTreeBin ι} →
    subtreeAt p = .node l r → Pos T
  | .leaf _, .here, _, _, h => by cases h
  | .node _ _, .here, _, _, _ => .right .here
  | .node _ _, .left p, _, _, h => .left (p.goRight h)
  | .node _ _, .right p, _, _, h => .right (p.goRight h)

/-- Subtree at `p.goLeft h` equals `l`. -/
@[simp]
theorem subtreeAt_goLeft :
    ∀ {T : VTreeBin ι} (p : Pos T) {l r : VTreeBin ι} (h : subtreeAt p = .node l r),
      subtreeAt (p.goLeft h) = l
  | .leaf _, .here, _, _, h => by cases h
  | .node _ _, .here, _, _, h => by cases h; rfl
  | .node _ _, .left p, _, _, h => subtreeAt_goLeft p h
  | .node _ _, .right p, _, _, h => subtreeAt_goLeft p h

/-- Subtree at `p.goRight h` equals `r`. -/
@[simp]
theorem subtreeAt_goRight :
    ∀ {T : VTreeBin ι} (p : Pos T) {l r : VTreeBin ι} (h : subtreeAt p = .node l r),
      subtreeAt (p.goRight h) = r
  | .leaf _, .here, _, _, h => by cases h
  | .node _ _, .here, _, _, h => by cases h; rfl
  | .node _ _, .left p, _, _, h => subtreeAt_goRight p h
  | .node _ _, .right p, _, _, h => subtreeAt_goRight p h

/-- In a duplicate-free binary tree, the two subtrees of any internal node have disjoint leaves. -/
theorem disjoint_leaves_of_subtreeAt_eq_node [DecidableEq ι] :
    ∀ {T : VTreeBin ι} (_ : T.leavesList.Nodup) {p : Pos T} {l r : VTreeBin ι},
      subtreeAt p = .node l r → Disjoint l.leaves r.leaves
  | .leaf _, _, .here, _, _, h => by cases h
  | .node l' r', hnd, .here, l, r, h => by
    cases h
    rw [leavesList_node, List.nodup_append] at hnd
    exact Finset.disjoint_left.mpr fun x hxl hxr ↦
      hnd.2.2 x (mem_leaves_iff.mp hxl) x (mem_leaves_iff.mp hxr) rfl
  | .node l' r', hnd, .left p, l, r, h => by
    rw [leavesList_node, List.nodup_append] at hnd
    exact disjoint_leaves_of_subtreeAt_eq_node hnd.1 h
  | .node l' r', hnd, .right p, l, r, h => by
    rw [leavesList_node, List.nodup_append] at hnd
    exact disjoint_leaves_of_subtreeAt_eq_node hnd.2.1 h

/-- Any two positions in a duplicate-free binary tree have nested or disjoint leaf sets. -/
theorem leavesAt_subset_or_disjoint [DecidableEq ι] :
    ∀ {T : VTreeBin ι} (_ : T.leavesList.Nodup) (p q : Pos T),
      leavesAt p ⊆ leavesAt q ∨ leavesAt q ⊆ leavesAt p ∨ Disjoint (leavesAt p) (leavesAt q)
  | _, _, .here, q => by rw [leavesAt_here]; exact Or.inr (Or.inl (leavesAt_subset_leaves q))
  | _, _, p, .here => by rw [leavesAt_here]; exact Or.inl (leavesAt_subset_leaves p)
  | .node l r, hnd, .left p, .left q => by
    simp only [leavesAt_left]
    rw [leavesList_node] at hnd
    exact leavesAt_subset_or_disjoint (List.nodup_append.mp hnd).1 p q
  | .node l r, hnd, .right p, .right q => by
    simp only [leavesAt_right]
    rw [leavesList_node] at hnd
    exact leavesAt_subset_or_disjoint (List.nodup_append.mp hnd).2.1 p q
  | .node l r, hnd, .left p, .right q => by
    right; right
    simp only [leavesAt_left, leavesAt_right]
    have hdisj := disjoint_leaves_of_subtreeAt_eq_node (p := .here) hnd (subtreeAt_here _)
    exact hdisj.mono (leavesAt_subset_leaves p) (leavesAt_subset_leaves q)
  | .node l r, hnd, .right p, .left q => by
    right; right
    simp only [leavesAt_left, leavesAt_right]
    have hdisj := (disjoint_leaves_of_subtreeAt_eq_node (p := .here) hnd (subtreeAt_here _)).symm
    exact hdisj.mono (leavesAt_subset_leaves p) (leavesAt_subset_leaves q)

end VTreeBin

/-- A *v-tree* over a variable type `ι`: a full binary tree whose leaves appear in bijection with
`ι`. -/
@[ext]
structure VTree (ι : Type*) where
  /-- Underlying binary tree. -/
  tree : VTreeBin ι
  /-- Leaf labels are pairwise distinct. -/
  nodup_leaves : tree.leavesList.Nodup
  /-- Every variable appears as a leaf label. -/
  mem_leaves : ∀ i : ι, i ∈ tree.leavesList

/-- Disjointness of child leaf sets at an internal node of a `VTree`. -/
theorem VTree.disjoint_leaves_of_node {ι : Type*} [DecidableEq ι] (T : VTree ι)
    {p : VTreeBin.Pos T.tree} {l r : VTreeBin ι} (h : VTreeBin.subtreeAt p = .node l r) :
    Disjoint l.leaves r.leaves :=
  VTreeBin.disjoint_leaves_of_subtreeAt_eq_node T.nodup_leaves h

end VTree

/-! ### Structured and Deterministic Structured NNF Circuits -/

section StructuredNNF

variable {ι N : Type*} [DecidableEq ι]

/-- An NNF circuit `C` is *structured* by a v-tree `T` (an **SDNNF**) when every conjunction gate
places its two children's variable sets into the two distinct subtrees of some internal node of
`T`. -/
def IsStructuredBy (C : NNF ι N) (T : VTree ι) : Prop :=
  ∀ v l r, C.gate v = .and l r →
    ∃ (p : VTreeBin.Pos T.tree) (tl tr : VTreeBin ι),
      VTreeBin.subtreeAt p = .node tl tr ∧
      ((C.vars l ⊆ tl.leaves ∧ C.vars r ⊆ tr.leaves) ∨
        (C.vars l ⊆ tr.leaves ∧ C.vars r ⊆ tl.leaves))

/-- Characterization of `IsStructuredBy`. -/
theorem isStructuredBy_iff (C : NNF ι N) (T : VTree ι) :
    IsStructuredBy C T ↔
      ∀ v l r, C.gate v = .and l r →
        ∃ (p : VTreeBin.Pos T.tree) (tl tr : VTreeBin ι),
          VTreeBin.subtreeAt p = .node tl tr ∧
          ((C.vars l ⊆ tl.leaves ∧ C.vars r ⊆ tr.leaves) ∨
            (C.vars l ⊆ tr.leaves ∧ C.vars r ⊆ tl.leaves)) :=
  Iff.rfl

/-- Every structured NNF circuit is decomposable (a DNNF). -/
theorem IsStructuredBy.isDecomposable {C : NNF ι N} {T : VTree ι} (hS : IsStructuredBy C T) :
    C.IsDecomposable := by
  intro v l r hg
  obtain ⟨p, tl, tr, hp, hsep⟩ := hS v l r hg
  have hdisj := T.disjoint_leaves_of_node hp
  rcases hsep with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact hdisj.mono hl hr
  · exact hdisj.symm.mono hr hl

/-- A circuit is a **d-SDNNF** structured by `T` when it is both structured by `T` and
deterministic. -/
def IsDSDNNF (C : NNF ι N) (T : VTree ι) : Prop :=
  IsStructuredBy C T ∧ C.IsDeterministic

/-- Characterization of `IsDSDNNF`. -/
theorem isDSDNNF_iff (C : NNF ι N) (T : VTree ι) :
    IsDSDNNF C T ↔ IsStructuredBy C T ∧ C.IsDeterministic :=
  Iff.rfl

end StructuredNNF

/-! ### Rectangle Covers and Disjoint Partitions at V-Tree Nodes -/

section RectangleDecompositions

variable {ι N : Type*} [DecidableEq ι]

private def isLeftPure (C : NNF ι N) (X : Finset ι) (v : N) : Prop :=
  C.vars v ⊆ X

private def isRightPure (C : NNF ι N) (X : Finset ι) (v : N) : Prop :=
  Disjoint (C.vars v) X

private def isMixed (C : NNF ι N) (X : Finset ι) (v : N) : Prop :=
  ¬isLeftPure C X v ∧ ¬isRightPure C X v

private lemma not_isMixed_of_card_vars_le_one {C : NNF ι N} {X : Finset ι} {v : N}
    (hcard : (C.vars v).card ≤ 1) : ¬isMixed C X v := by
  intro ⟨hnl, hnr⟩
  rcases (C.vars v).eq_empty_or_nonempty with hemp | ⟨i, hi⟩
  · exact hnl (by simp [isLeftPure, hemp])
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr ⟨i, hi⟩))
    have hij : i = j := Finset.mem_singleton.mp (hj ▸ hi)
    have hsing : C.vars v = {i} := hij ▸ hj
    by_cases hmem : i ∈ X
    · exact hnl (by rw [isLeftPure, hsing]; simpa)
    · exact hnr (by rw [isRightPure, hsing]; simpa)

private lemma exists_rightPure_child_of_mixed_and {C : NNF ι N} {T : VTree ι}
    (hS : IsStructuredBy C T) (u : VTreeBin.Pos T.tree) {v l r : N}
    (hg : C.gate v = .and l r) (hmix : isMixed C (VTreeBin.leavesAt u) v) :
    isRightPure C (VTreeBin.leavesAt u) l ∨ isRightPure C (VTreeBin.leavesAt u) r := by
  let X := VTreeBin.leavesAt u
  obtain ⟨p, tl, tr, hp, hsep⟩ := hS v l r hg
  have hvars_sub : C.vars v ⊆ VTreeBin.leavesAt p := by
    rw [NNF.vars_and hg, VTreeBin.leavesAt_eq_leaves_subtreeAt, hp, VTreeBin.leaves_node]
    rcases hsep with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · exact Finset.union_subset_union hl hr
    · rw [Finset.union_comm]; exact Finset.union_subset_union hl hr
  have hdisj_one : Disjoint tl.leaves X ∨ Disjoint tr.leaves X := by
    have hdisj_lr := T.disjoint_leaves_of_node hp
    have hL : VTreeBin.leavesAt (p.goLeft hp) = tl.leaves := by
      rw [VTreeBin.leavesAt_eq_leaves_subtreeAt, VTreeBin.subtreeAt_goLeft]
    have hR : VTreeBin.leavesAt (p.goRight hp) = tr.leaves := by
      rw [VTreeBin.leavesAt_eq_leaves_subtreeAt, VTreeBin.subtreeAt_goRight]
    rcases VTreeBin.leavesAt_subset_or_disjoint T.nodup_leaves (p.goLeft hp) u with h1 | h2 | h3
    · rcases VTreeBin.leavesAt_subset_or_disjoint T.nodup_leaves (p.goRight hp) u with
        hr1 | hr2 | hr3
      · exfalso
        apply hmix.1
        refine hvars_sub.trans ?_
        rw [VTreeBin.leavesAt_eq_leaves_subtreeAt, hp, VTreeBin.leaves_node]
        rw [hL] at h1; rw [hR] at hr1
        exact Finset.union_subset h1 hr1
      · rw [hR] at hr2; exact Or.inl (hdisj_lr.mono_right hr2)
      · rw [hR] at hr3; exact Or.inr hr3
    · rw [hL] at h2; exact Or.inr (hdisj_lr.symm.mono_right h2)
    · rw [hL] at h3; exact Or.inl h3
  rcases hsep with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · rcases hdisj_one with hdl | hdr
    · exact Or.inl (hdl.mono_left hl)
    · exact Or.inr (hdr.mono_left hr)
  · rcases hdisj_one with hdl | hdr
    · exact Or.inr (hdl.mono_left hl)
    · exact Or.inl (hdr.mono_left hr)

private noncomputable def mainAndChild {C : NNF ι N} {T : VTree ι}
    (_hS : IsStructuredBy C T) (u : VTreeBin.Pos T.tree) (v : N) : N :=
  match C.gate v with
  | .and l r => @ite N (isRightPure C (VTreeBin.leavesAt u) l) (Classical.propDecidable _) r l
  | _ => v

private lemma mainAndChild_spec {C : NNF ι N} {T : VTree ι} (hS : IsStructuredBy C T)
    (u : VTreeBin.Pos T.tree) {v l r : N} (hg : C.gate v = .and l r)
    (hmix : isMixed C (VTreeBin.leavesAt u) v) :
    (mainAndChild hS u v = l ∧ isRightPure C (VTreeBin.leavesAt u) r) ∨
    (mainAndChild hS u v = r ∧ isRightPure C (VTreeBin.leavesAt u) l) := by
  simp only [mainAndChild, hg]
  split_ifs with hrl
  · exact Or.inr ⟨rfl, hrl⟩
  · exact Or.inl ⟨rfl, (exists_rightPure_child_of_mixed_and hS u hg hmix).resolve_left hrl⟩

private inductive MixedPath {C : NNF ι N} {T : VTree ι} (hS : IsStructuredBy C T)
    (u : VTreeBin.Pos T.tree) (x : ι → Bool) : N → Prop
  | root : C.toFun x = true → MixedPath hS u x C.root
  | orStep {v l r c : N} : MixedPath hS u x v → isMixed C (VTreeBin.leavesAt u) v →
      C.gate v = .or l r → (c = l ∨ c = r) → C.eval x c = true → MixedPath hS u x c
  | andStep {v l r : N} : MixedPath hS u x v → isMixed C (VTreeBin.leavesAt u) v →
      C.gate v = .and l r → MixedPath hS u x (mainAndChild hS u v)

private lemma MixedPath.eval_eq_true {C : NNF ι N} {T : VTree ι} {hS : IsStructuredBy C T}
    {u : VTreeBin.Pos T.tree} {x : ι → Bool} {v : N} (hp : MixedPath hS u x v) :
    C.eval x v = true := by
  induction hp with
  | root h => exact h
  | orStep _ _ _ _ h => exact h
  | @andStep v l r _ hmix hg ih =>
    have hboth := Bool.and_eq_true _ _ |>.mp (NNF.eval_and hg ▸ ih)
    rcases mainAndChild_spec hS u hg hmix with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; exact hboth.1
    · rw [heq]; exact hboth.2

private lemma exists_stop_of_mixedPath {C : NNF ι N} {T : VTree ι} {hS : IsStructuredBy C T}
    {u : VTreeBin.Pos T.tree} {x : ι → Bool} {v : N} (hp : MixedPath hS u x v) :
    ∃ w : N, MixedPath hS u x w ∧ ¬isMixed C (VTreeBin.leavesAt u) w := by
  induction v using C.induction_on with
  | h v ih =>
    by_cases hmix : isMixed C (VTreeBin.leavesAt u) v
    · cases hg : C.gate v with
      | lit i b =>
        exact (not_isMixed_of_card_vars_le_one (by simp [NNF.vars_lit hg]) hmix).elim
      | const b =>
        exact (not_isMixed_of_card_vars_le_one (by simp [NNF.vars_const hg]) hmix).elim
      | or l r =>
        rcases Bool.or_eq_true _ _ |>.mp (NNF.eval_or hg ▸ hp.eval_eq_true) with hl | hr
        · exact ih l (C.or_lt v l r hg).1 (.orStep hp hmix hg (Or.inl rfl) hl)
        · exact ih r (C.or_lt v l r hg).2 (.orStep hp hmix hg (Or.inr rfl) hr)
      | and l r =>
        have hlt : C.rank (mainAndChild hS u v) < C.rank v := by
          rcases mainAndChild_spec hS u hg hmix with ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq]; exact (C.and_lt v l r hg).1
          · rw [heq]; exact (C.and_lt v l r hg).2
        exact ih (mainAndChild hS u v) hlt (.andStep hp hmix hg)
    · exact ⟨v, hp, hmix⟩

private lemma MixedPath.subst_right {C : NNF ι N} {T : VTree ι} {hS : IsStructuredBy C T}
    {u : VTreeBin.Pos T.tree} {y z : ι → Bool} {v : N} (hp : MixedPath hS u y v)
    (hagree : ∀ i ∉ VTreeBin.leavesAt u, z i = y i) (hz : C.eval z v = true) :
    C.toFun z = true ∧ MixedPath hS u z v := by
  induction hp with
  | root _ => exact ⟨hz, .root hz⟩
  | @orStep v l r c _ hmix hg hc _ ih =>
    have hzv : C.eval z v = true := by
      rw [NNF.eval_or hg, Bool.or_eq_true]
      rcases hc with rfl | rfl
      · exact Or.inl hz
      · exact Or.inr hz
    obtain ⟨hcap, hmp⟩ := ih hzv
    exact ⟨hcap, .orStep hmp hmix hg hc hz⟩
  | @andStep v l r hpv hmix hg ih =>
    have hboth := Bool.and_eq_true _ _ |>.mp (NNF.eval_and hg ▸ hpv.eval_eq_true)
    have hzv : C.eval z v = true := by
      rw [NNF.eval_and hg, Bool.and_eq_true]
      rcases mainAndChild_spec hS u hg hmix with ⟨heq, hrp⟩ | ⟨heq, hrp⟩
      · rw [heq] at hz
        refine ⟨hz, ?_⟩
        rw [C.eval_congr r fun i hi ↦ hagree i (Finset.disjoint_left.mp hrp hi)]
        exact hboth.2
      · rw [heq] at hz
        refine ⟨?_, hz⟩
        rw [C.eval_congr l fun i hi ↦ hagree i (Finset.disjoint_left.mp hrp hi)]
        exact hboth.1
    obtain ⟨hcap, hmp⟩ := ih hzv
    exact ⟨hcap, .andStep hmp hmix hg⟩

/-- **SDNNF rectangle cover**: for any NNF circuit `C` structured by a v-tree `T` and any node `u`
of `T`, `C.toFun⁻¹(true)` is covered by rectangles indexed by `N` under the variable partition
`(leavesAt u, ι \ leavesAt u)`. -/
theorem sdnnf_exists_rectangle_cover {C : NNF ι N} {T : VTree ι} (hS : IsStructuredBy C T)
    (u : VTreeBin.Pos T.tree) :
    ∃ (A : N → Set (VTreeBin.leavesAt u → Bool))
      (B : N → Set ({i : ι // i ∉ VTreeBin.leavesAt u} → Bool)),
      ∀ x : ι → Bool,
        C.toFun x = true ↔ ∃ w : N,
          (fun a : VTreeBin.leavesAt u ↦ x a.1) ∈ A w ∧
          (fun b : {i : ι // i ∉ VTreeBin.leavesAt u} ↦ x b.1) ∈ B w := by
  classical
  let X := VTreeBin.leavesAt u
  let combine : (X → Bool) → ({i : ι // i ∉ X} → Bool) → (ι → Bool) := fun a b i ↦
    if hi : i ∈ X then a ⟨i, hi⟩ else b ⟨i, hi⟩
  let A : N → Set (X → Bool) := fun w ↦
    if isLeftPure C X w then {a | ∀ b, C.eval (combine a b) w = true} else Set.univ
  let B : N → Set ({i : ι // i ∉ X} → Bool) := fun w ↦
    {b | ¬isMixed C X w ∧ ∃ y : ι → Bool,
      MixedPath hS u y w ∧ ∀ i (hi : i ∉ X), y i = b ⟨i, hi⟩}
  refine ⟨A, B, fun x ↦ ⟨fun htrue ↦ ?_, fun ⟨w, hAw, hBw⟩ ↦ ?_⟩⟩
  · obtain ⟨w, hmp, hnm⟩ := exists_stop_of_mixedPath (MixedPath.root (hS := hS) (u := u) htrue)
    refine ⟨w, ?_, hnm, x, hmp, fun _ _ ↦ rfl⟩
    dsimp only [A]
    split_ifs with hlp
    · intro b
      rw [C.eval_congr (y := x) w fun i hi ↦ by simp [combine, hlp hi]]
      exact hmp.eval_eq_true
    · trivial
  · obtain ⟨hnm, y, hmp, hyb⟩ := hBw
    have hagree : ∀ i ∉ X, x i = y i := fun i hi ↦ (hyb i hi).symm
    have hzw : C.eval x w = true := by
      by_cases hlp : isLeftPure C X w
      · simp only [A, hlp, ↓reduceIte] at hAw
        have hcomb : combine (fun a : X ↦ x a.1) (fun b : {i : ι // i ∉ X} ↦ x b.1) = x := by
          funext i; by_cases hi : i ∈ X <;> simp [combine, hi]
        have := hAw (fun b : {i : ι // i ∉ X} ↦ x b.1)
        rwa [hcomb] at this
      · have hrp : isRightPure C X w := by by_contra hnr; exact hnm ⟨hlp, hnr⟩
        rw [C.eval_congr w fun i hi ↦ hagree i (Finset.disjoint_left.mp hrp hi)]
        exact hmp.eval_eq_true
    exact (hmp.subst_right hagree hzw).1

/-- **d-SDNNF disjoint rectangle partition**: for any deterministic structured NNF `C` on v-tree
`T` and any node `u` of `T`, `C.toFun⁻¹(true)` admits a pairwise disjoint rectangle partition
indexed by `N`. -/
theorem dsdnnf_exists_disjoint_rectangle_cover {C : NNF ι N} {T : VTree ι}
    (hDS : IsDSDNNF C T) (u : VTreeBin.Pos T.tree) :
    ∃ (A : N → Set (VTreeBin.leavesAt u → Bool))
      (B : N → Set ({i : ι // i ∉ VTreeBin.leavesAt u} → Bool)),
      (∀ x : ι → Bool,
        C.toFun x = true ↔ ∃ w : N,
          (fun a : VTreeBin.leavesAt u ↦ x a.1) ∈ A w ∧
          (fun b : {i : ι // i ∉ VTreeBin.leavesAt u} ↦ x b.1) ∈ B w) ∧
      (∀ x : ι → Bool, ∀ w₁ w₂ : N,
        (fun a : VTreeBin.leavesAt u ↦ x a.1) ∈ A w₁ →
        (fun b : {i : ι // i ∉ VTreeBin.leavesAt u} ↦ x b.1) ∈ B w₁ →
        (fun a : VTreeBin.leavesAt u ↦ x a.1) ∈ A w₂ →
        (fun b : {i : ι // i ∉ VTreeBin.leavesAt u} ↦ x b.1) ∈ B w₂ →
        w₁ = w₂) := by
  classical
  let X := VTreeBin.leavesAt u
  obtain ⟨hS, hDet⟩ := hDS
  let stepOf (x : ι → Bool) (v : N) : Option {v' : N // C.rank v' < C.rank v} :=
    if hmix : isMixed C X v then
      match hg : C.gate v with
      | .and l r =>
        some ⟨mainAndChild hS u v, by
          rcases mainAndChild_spec hS u hg hmix with ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq]; exact (C.and_lt v l r hg).1
          · rw [heq]; exact (C.and_lt v l r hg).2⟩
      | .or l r =>
        if C.eval x l = true then some ⟨l, (C.or_lt v l r hg).1⟩
        else if C.eval x r = true then some ⟨r, (C.or_lt v l r hg).2⟩
        else none
      | .lit _ _ => none
      | .const _ => none
    else none
  let detStopBelow : (x : ι → Bool) → (k : ℕ) → (v : N) → C.rank v < k → N :=
    fun x ↦ Nat.rec (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      (fun k ih v h ↦
        match stepOf x v with
        | none => v
        | some ⟨v', hlt⟩ => ih v' (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ h)))
  have hdet_congr : ∀ (x : ι → Bool) (k k' : ℕ) (v : N) (h : C.rank v < k) (h' : C.rank v < k'),
      detStopBelow x k v h = detStopBelow x k' v h' := by
    intro x k
    induction k with
    | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro k' v h h'
      cases k' with
      | zero => exact absurd h' (Nat.not_lt_zero _)
      | succ k' =>
        dsimp only [detStopBelow]
        cases stepOf x v with
        | none => rfl
        | some s => exact ih k' s.1 _ _
  let detStop (x : ι → Bool) (v : N) : N :=
    detStopBelow x (C.rank v + 1) v (Nat.lt_succ_self _)
  have hdet_unfold : ∀ (x : ι → Bool) (v : N),
      detStop x v = match stepOf x v with | none => v | some ⟨v', _⟩ => detStop x v' := by
    intro x v
    dsimp only [detStop, detStopBelow]
    cases stepOf x v with
    | none => rfl
    | some s => exact hdet_congr x (C.rank v) (C.rank s.1 + 1) s.1 _ (Nat.lt_succ_self _)
  have hdet_stop_eq : ∀ (x : ι → Bool) {w : N},
      MixedPath hS u x w → ¬isMixed C X w → detStop x C.root = w := by
    intro x w hmp hnm
    have haux : ∀ {v : N}, MixedPath hS u x v → detStop x C.root = detStop x v := by
      intro v hv
      induction hv with
      | root _ => rfl
      | @orStep v l r c _ hmix hg hc hev ih =>
        rw [ih, hdet_unfold]
        have hmix' : isMixed C X v := hmix
        rcases hc with rfl | rfl
        · have hst : stepOf x v = some ⟨c, (C.or_lt v c r hg).1⟩ := by
            dsimp only [stepOf]; simp only [hmix', ↓reduceDIte]
            split <;> rename_i heq <;> rw [hg] at heq <;> cases heq
            simp [hev]
          rw [hst]
        · have hnl : C.eval x l ≠ true := fun hl ↦ hDet v l c hg x ⟨hl, hev⟩
          have hst : stepOf x v = some ⟨c, (C.or_lt v l c hg).2⟩ := by
            dsimp only [stepOf]; simp only [hmix', ↓reduceDIte]
            split <;> rename_i heq <;> rw [hg] at heq <;> cases heq
            simp [hnl, hev]
          rw [hst]
      | @andStep v l r _ hmix hg ih =>
        rw [ih, hdet_unfold]
        have hmix' : isMixed C X v := hmix
        have hst : stepOf x v = some ⟨mainAndChild hS u v, by
            rcases mainAndChild_spec hS u hg hmix with ⟨heq, _⟩ | ⟨heq, _⟩
            · rw [heq]; exact (C.and_lt v l r hg).1
            · rw [heq]; exact (C.and_lt v l r hg).2⟩ := by
          dsimp only [stepOf]; simp only [hmix', ↓reduceDIte]
          split <;> rename_i heq <;> rw [hg] at heq <;> cases heq
        rw [hst]
    rw [haux hmp, hdet_unfold]
    simp [stepOf, hnm]
  let combine : (X → Bool) → ({i : ι // i ∉ X} → Bool) → (ι → Bool) := fun a b i ↦
    if hi : i ∈ X then a ⟨i, hi⟩ else b ⟨i, hi⟩
  let A : N → Set (X → Bool) := fun w ↦
    if isLeftPure C X w then {a | ∀ b, C.eval (combine a b) w = true} else Set.univ
  let B : N → Set ({i : ι // i ∉ X} → Bool) := fun w ↦
    {b | ¬isMixed C X w ∧ ∃ y : ι → Bool,
      MixedPath hS u y w ∧ ∀ i (hi : i ∉ X), y i = b ⟨i, hi⟩}
  have hmem_imp_mp : ∀ (x : ι → Bool) (w : N),
      (fun a : X ↦ x a.1) ∈ A w → (fun b : {i : ι // i ∉ X} ↦ x b.1) ∈ B w →
      C.toFun x = true ∧ MixedPath hS u x w ∧ ¬isMixed C X w := by
    intro x w hAw hBw
    obtain ⟨hnm, y, hmp, hyb⟩ := hBw
    have hagree : ∀ i ∉ X, x i = y i := fun i hi ↦ (hyb i hi).symm
    have hzw : C.eval x w = true := by
      by_cases hlp : isLeftPure C X w
      · simp only [A, hlp, ↓reduceIte] at hAw
        have hcomb : combine (fun a : X ↦ x a.1) (fun b : {i : ι // i ∉ X} ↦ x b.1) = x := by
          funext i; by_cases hi : i ∈ X <;> simp [combine, hi]
        have := hAw (fun b : {i : ι // i ∉ X} ↦ x b.1)
        rwa [hcomb] at this
      · have hrp : isRightPure C X w := by by_contra hnr; exact hnm ⟨hlp, hnr⟩
        rw [C.eval_congr w fun i hi ↦ hagree i (Finset.disjoint_left.mp hrp hi)]
        exact hmp.eval_eq_true
    obtain ⟨hcap', hmp'⟩ := hmp.subst_right hagree hzw
    exact ⟨hcap', hmp', hnm⟩
  refine ⟨A, B, fun x ↦ ⟨fun htrue ↦ ?_, fun ⟨w, hAw, hBw⟩ ↦ ?_⟩,
    fun x w₁ w₂ hA1 hB1 hA2 hB2 ↦ ?_⟩
  · obtain ⟨w, hmp, hnm⟩ := exists_stop_of_mixedPath (MixedPath.root (hS := hS) (u := u) htrue)
    refine ⟨w, ?_, hnm, x, hmp, fun _ _ ↦ rfl⟩
    dsimp only [A]
    split_ifs with hlp
    · intro b
      rw [C.eval_congr (y := x) w fun i hi ↦ by simp [combine, hlp hi]]
      exact hmp.eval_eq_true
    · trivial
  · exact (hmem_imp_mp x w hAw hBw).1
  · obtain ⟨_, hmp1, hnm1⟩ := hmem_imp_mp x w₁ hA1 hB1
    obtain ⟨_, hmp2, hnm2⟩ := hmem_imp_mp x w₂ hA2 hB2
    exact (hdet_stop_eq x hmp1 hnm1).symm.trans (hdet_stop_eq x hmp2 hnm2)

end RectangleDecompositions

/-! ### Communication Functions and Exponential Size Lower Bounds -/

section CommunicationLowerBounds

/-- Set intersection function `⋁_i (x_i ∧ y_i)`. -/
def setIntersection (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, x i = true ∧ y i = true)

/-- Dual set disjunction function `⋀_i (x_i ∨ y_i)`. -/
def dualSetDisj (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, x i = true ∨ y i = true)

/-- Characterization of `setIntersection`. -/
theorem setIntersection_eq_true_iff {n : ℕ} {x y : Fin n → Bool} :
    setIntersection n x y = true ↔ ∃ i : Fin n, x i = true ∧ y i = true := by
  simp [setIntersection]

/-- Characterization of `dualSetDisj`. -/
theorem dualSetDisj_eq_true_iff {n : ℕ} {x y : Fin n → Bool} :
    dualSetDisj n x y = true ↔ ∀ i : Fin n, x i = true ∨ y i = true := by
  simp [dualSetDisj]

/-- `setIntersection` is the negation of `Cslib.Communication.disjointness`. -/
theorem setIntersection_eq_not_disjointness {n : ℕ} (x y : Fin n → Bool) :
    setIntersection n x y = !Cslib.Communication.disjointness x y := by
  apply Bool.eq_iff_iff.mpr
  rw [setIntersection_eq_true_iff]
  simp only [Cslib.Communication.disjointness, Bool.not_eq_true', decide_eq_false_iff_not,
    not_forall]
  constructor
  · rintro ⟨i, hx, hy⟩; exact ⟨i, by simp [hx, hy]⟩
  · rintro ⟨i, hi⟩
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi
    exact ⟨i, hx, hy⟩

/-- `dualSetDisj` on negated inputs equals `Cslib.Communication.disjointness`. -/
theorem dualSetDisj_not_eq_disjointness {n : ℕ} (x y : Fin n → Bool) :
    dualSetDisj n (fun i ↦ !x i) (fun i ↦ !y i) = Cslib.Communication.disjointness x y := by
  apply Bool.eq_iff_iff.mpr
  rw [dualSetDisj_eq_true_iff]
  simp only [Cslib.Communication.disjointness, decide_eq_true_eq]
  exact forall_congr' fun i ↦ by cases x i <;> cases y i <;> decide

/-- Rank lower bound over `ℚ`: any disjoint rectangle partition of `setIntersection n` uses at
least `2 ^ n - 1` rectangles. -/
theorem two_pow_sub_one_le_of_disjoint_rectangle_partition_setIntersection
    {κ : Type*} [Fintype κ] {n : ℕ}
    (A : κ → Set (Fin n → Bool)) (B : κ → Set (Fin n → Bool))
    (hcov : ∀ x y : Fin n → Bool, setIntersection n x y = true ↔ ∃ w : κ, x ∈ A w ∧ y ∈ B w)
    (hdisj : ∀ x y : Fin n → Bool, ∀ w₁ w₂ : κ,
      x ∈ A w₁ → y ∈ B w₁ → x ∈ A w₂ → y ∈ B w₂ → w₁ = w₂) :
    2 ^ n - 1 ≤ Fintype.card κ := by
  classical
  let rowDisj : (Fin n → Bool) → (Fin n → Bool) → ℚ := fun x y ↦
    if Cslib.Communication.disjointness x y then 1 else 0
  have hlin : LinearIndependent ℚ rowDisj := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hweight : ∀ (k : ℕ) (x : Fin n → Bool),
        (Finset.univ.filter fun i : Fin n ↦ x i = true).card = k → c x = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro x hkx
        have heval := congrFun hc (fun i ↦ !x i)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
        have hterm : ∀ x' : Fin n → Bool, x' ≠ x → c x' * rowDisj x' (fun i ↦ !x i) = 0 := by
          intro x' hne
          by_cases hdj : Cslib.Communication.disjointness x' (fun i ↦ !x i) = true
          · have hsub : (Finset.univ.filter fun i ↦ x' i = true) ⊂
                (Finset.univ.filter fun i ↦ x i = true) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun i hi ↦ ?_, fun heq ↦ hne ?_⟩
              · have h1 := (Finset.mem_filter.mp hi).2
                simp only [Cslib.Communication.disjointness, decide_eq_true_eq] at hdj
                have h2 := hdj i
                cases hx : x i
                · simp [h1, hx] at h2
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩
              · funext i
                have : x' i = true ↔ x i = true := by simpa using Finset.ext_iff.mp heq i
                cases h1 : x' i <;> cases h2 : x i <;> simp_all
            have hlt : (Finset.univ.filter fun i ↦ x' i = true).card < k :=
              hkx ▸ Finset.card_lt_card hsub
            rw [ih _ hlt x' rfl, zero_mul]
          · simp [rowDisj, hdj]
        rw [Finset.sum_eq_single x (fun x' _ hne ↦ hterm x' hne)
          (fun h ↦ (h (Finset.mem_univ x)).elim)] at heval
        have hself : rowDisj x (fun i ↦ !x i) = 1 := by
          have hd : Cslib.Communication.disjointness x (fun i ↦ !x i) = true := by
            simp only [Cslib.Communication.disjointness, decide_eq_true_eq]
            intro i; cases x i <;> decide
          simp [rowDisj, hd]
        simpa [hself] using heval
    intro x
    exact hweight _ x rfl
  let gen : Option κ → (Fin n → Bool) → ℚ
    | none => fun _ ↦ 1
    | some w => fun y ↦ if y ∈ B w then 1 else 0
  let S : Submodule ℚ ((Fin n → Bool) → ℚ) := Submodule.span ℚ (Set.range gen)
  have hmemS : ∀ x : Fin n → Bool, rowDisj x ∈ S := by
    intro x
    have hdecomp : rowDisj x =
        gen none - ∑ w : κ, (if x ∈ A w then (1 : ℚ) else 0) • gen (some w) := by
      funext y
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen]
      have hsum : (∑ w : κ, (if x ∈ A w then (1 : ℚ) else 0) * (if y ∈ B w then 1 else 0)) =
          if setIntersection n x y then 1 else 0 := by
        by_cases hsi : setIntersection n x y = true
        · obtain ⟨w₀, hx0, hy0⟩ := (hcov x y).mp hsi
          rw [Finset.sum_eq_single w₀]
          · simp [hx0, hy0, hsi]
          · intro w _ hne
            by_cases hxw : x ∈ A w
            · by_cases hyw : y ∈ B w
              · exact (hne (hdisj x y w w₀ hxw hyw hx0 hy0)).elim
              · simp [hyw]
            · simp [hxw]
          · intro h; exact (h (Finset.mem_univ w₀)).elim
        · simp only [hsi, Bool.false_eq_true, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro w _
          by_cases hxw : x ∈ A w
          · by_cases hyw : y ∈ B w
            · exact (hsi ((hcov x y).mpr ⟨w, hxw, hyw⟩)).elim
            · simp [hyw]
          · simp [hxw]
      rw [hsum, setIntersection_eq_not_disjointness]
      cases hdj : Cslib.Communication.disjointness x y <;> simp [rowDisj, hdj]
    rw [hdecomp]
    exact S.sub_mem (Submodule.subset_span ⟨none, rfl⟩)
      (S.sum_mem fun w _ ↦ S.smul_mem _ (Submodule.subset_span ⟨some w, rfl⟩))
  let rowSub : (Fin n → Bool) → S := fun x ↦ ⟨rowDisj x, hmemS x⟩
  have hlinSub : LinearIndependent ℚ rowSub := LinearIndependent.of_comp S.subtype hlin
  have hle_finrank : Fintype.card (Fin n → Bool) ≤ Module.finrank ℚ S :=
    LinearIndependent.fintype_card_le_finrank hlinSub
  have hfinrank_le : Module.finrank ℚ S ≤ Fintype.card (Option κ) := by
    have h1' : Module.finrank ℚ S ≤ (Set.range gen).toFinset.card := by
      simpa [S, Set.toFinset_card] using finrank_span_le_card (R := ℚ) (s := Set.range gen)
    have h2 : (Set.range gen).toFinset.card ≤ Fintype.card (Option κ) := by
      calc (Set.range gen).toFinset.card
          = (Finset.univ.image gen).card := by congr 1; ext; simp
        _ ≤ (Finset.univ : Finset (Option κ)).card := Finset.card_image_le
        _ = Fintype.card (Option κ) := Finset.card_univ
    exact h1'.trans h2
  have hcard_bool : Fintype.card (Fin n → Bool) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcard_opt : Fintype.card (Option κ) = Fintype.card κ + 1 := Fintype.card_option
  omega

/-- Exponential size lower bound for d-SDNNFs computing `setIntersection n` under any v-tree that
separates the left and right variable halves at some node `u`. -/
theorem dsdnnf_setIntersection_size_ge {N : Type*} [Fintype N] {n : ℕ}
    {C : NNF (Fin n ⊕ Fin n) N} {T : VTree (Fin n ⊕ Fin n)}
    (hDS : IsDSDNNF C T)
    (hfun : ∀ xy, C.toFun xy = setIntersection n (xy ∘ Sum.inl) (xy ∘ Sum.inr))
    (u : VTreeBin.Pos T.tree)
    (hX : ∀ i : Fin n, Sum.inl i ∈ VTreeBin.leavesAt u)
    (hY : ∀ i : Fin n, Sum.inr i ∉ VTreeBin.leavesAt u) :
    2 ^ n - 1 ≤ C.size := by
  obtain ⟨A, B, hcov, hdisj⟩ := dsdnnf_exists_disjoint_rectangle_cover hDS u
  let toL : (Fin n → Bool) → (VTreeBin.leavesAt u → Bool) := fun x v ↦
    match hv : v.1 with
    | .inl i => x i
    | .inr i => (hY i (hv ▸ v.2)).elim
  let toR : (Fin n → Bool) → ({v : Fin n ⊕ Fin n // v ∉ VTreeBin.leavesAt u} → Bool) := fun y v ↦
    match hv : v.1 with
    | .inl i => (v.2 (hv.symm ▸ hX i)).elim
    | .inr i => y i
  have hcomb : ∀ x y : Fin n → Bool,
      (fun v : VTreeBin.leavesAt u ↦ Sum.elim x y v.1) = toL x ∧
      (fun v : {v : Fin n ⊕ Fin n // v ∉ VTreeBin.leavesAt u} ↦ Sum.elim x y v.1) = toR y := by
    intro x y
    constructor
    · funext ⟨v, hv⟩; cases v with
      | inl i => rfl
      | inr i => exact (hY i hv).elim
    · funext ⟨v, hv⟩; cases v with
      | inl i => exact (hv (hX i)).elim
      | inr i => rfl
  change 2 ^ n - 1 ≤ Fintype.card N
  refine two_pow_sub_one_le_of_disjoint_rectangle_partition_setIntersection
    (fun w ↦ {x | toL x ∈ A w}) (fun w ↦ {y | toR y ∈ B w}) ?_ ?_
  · intro x y
    have h := hcov (Sum.elim x y)
    rw [hfun, (hcomb x y).1, (hcomb x y).2] at h
    exact h
  · intro x y w₁ w₂ hx1 hy1 hx2 hy2
    exact hdisj (Sum.elim x y) w₁ w₂
      ((hcomb x y).1.symm ▸ hx1) ((hcomb x y).2.symm ▸ hy1)
      ((hcomb x y).1.symm ▸ hx2) ((hcomb x y).2.symm ▸ hy2)

/-- Fooling-set lower bound: any rectangle cover of `dualSetDisj n` uses at least `2 ^ n`
rectangles. -/
theorem two_pow_le_of_rectangle_cover_dualSetDisj {κ : Type*} [Fintype κ] {n : ℕ}
    (A : κ → Set (Fin n → Bool)) (B : κ → Set (Fin n → Bool))
    (hcov : ∀ x y : Fin n → Bool, dualSetDisj n x y = true ↔ ∃ w : κ, x ∈ A w ∧ y ∈ B w) :
    2 ^ n ≤ Fintype.card κ := by
  classical
  let S : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
    (Finset.univ : Finset (Fin n → Bool)).image fun x ↦ (x, fun i ↦ !x i)
  have hfool : Cslib.Communication.IsFoolingSet (Cslib.Communication.disjointness (ι := Fin n))
      true S :=
    Cslib.Communication.isFoolingSet_disjointness Finset.univ
  have hScard : S.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ congrArg Prod.fst h), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hScard]
  refine hfool.card_le_cover
    (fun w ↦ {x | (fun i ↦ !x i) ∈ A w}) (fun w ↦ {y | (fun i ↦ !y i) ∈ B w}) ?_ ?_
  · intro w x hx y hy
    rw [← dualSetDisj_not_eq_disjointness]
    exact (hcov _ _).mpr ⟨w, hx, hy⟩
  · intro q hq
    have hd : dualSetDisj n (fun i ↦ !q.1 i) (fun i ↦ !q.2 i) = true := by
      rw [dualSetDisj_not_eq_disjointness]
      exact hfool.1 q hq
    exact (hcov _ _).mp hd

/-- Exponential size lower bound for SDNNFs (even non-deterministic) computing `dualSetDisj n`
under any v-tree that separates the left and right variable halves at some node `u`. -/
theorem sdnnf_dualSetDisj_size_ge {N : Type*} [Fintype N] {n : ℕ}
    {C : NNF (Fin n ⊕ Fin n) N} {T : VTree (Fin n ⊕ Fin n)}
    (hS : IsStructuredBy C T)
    (hfun : ∀ xy, C.toFun xy = dualSetDisj n (xy ∘ Sum.inl) (xy ∘ Sum.inr))
    (u : VTreeBin.Pos T.tree)
    (hX : ∀ i : Fin n, Sum.inl i ∈ VTreeBin.leavesAt u)
    (hY : ∀ i : Fin n, Sum.inr i ∉ VTreeBin.leavesAt u) :
    2 ^ n ≤ C.size := by
  obtain ⟨A, B, hcov⟩ := sdnnf_exists_rectangle_cover hS u
  let toL : (Fin n → Bool) → (VTreeBin.leavesAt u → Bool) := fun x v ↦
    match hv : v.1 with
    | .inl i => x i
    | .inr i => (hY i (hv ▸ v.2)).elim
  let toR : (Fin n → Bool) → ({v : Fin n ⊕ Fin n // v ∉ VTreeBin.leavesAt u} → Bool) := fun y v ↦
    match hv : v.1 with
    | .inl i => (v.2 (hv.symm ▸ hX i)).elim
    | .inr i => y i
  have hcomb : ∀ x y : Fin n → Bool,
      (fun v : VTreeBin.leavesAt u ↦ Sum.elim x y v.1) = toL x ∧
      (fun v : {v : Fin n ⊕ Fin n // v ∉ VTreeBin.leavesAt u} ↦ Sum.elim x y v.1) = toR y := by
    intro x y
    constructor
    · funext ⟨v, hv⟩; cases v with
      | inl i => rfl
      | inr i => exact (hY i hv).elim
    · funext ⟨v, hv⟩; cases v with
      | inl i => exact (hv (hX i)).elim
      | inr i => rfl
  change 2 ^ n ≤ Fintype.card N
  refine two_pow_le_of_rectangle_cover_dualSetDisj
    (fun w ↦ {x | toL x ∈ A w}) (fun w ↦ {y | toR y ∈ B w}) ?_
  intro x y
  have h := hcov (Sum.elim x y)
  rw [hfun, (hcomb x y).1, (hcomb x y).2] at h
  exact h

end CommunicationLowerBounds

end CslibFrontier.Circuits.NNF
