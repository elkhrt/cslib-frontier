/-
Copyright (c) 2026 The CslibFrontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The CslibFrontier contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Graph.VertexColors
public import CslibFrontier.Computability.Complexity.Reduction

import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card

/-!
# The `k`-Subcoloring Graph Decision Problem

A *subcoloring* of a simple graph `G` is a
partition of its vertex set into `k` color classes, each of which induces a cluster graph (a
disjoint union of cliques, equivalently a `P₃`-free graph). For `k = 1`, `1`-subcolorable graphs
are precisely cluster graphs; for `k ≥ 2`, `k`-Subcoloring is `NP`-complete even on restricted
geometric and structural graph classes.

## Main definitions

* `Cslib.Complexity.IsSubcoloringOn`: predicate that `c : {v // v ∈ G.vertices} → α` induces
  `P₃`-free color classes on `G.induced`.
* `Cslib.Complexity.KSubcoloring`: the `k`-Subcoloring decision problem on `Graph` under `encGraph`.
* `Cslib.Complexity.checkKSubcoloring`: polynomial-time Boolean verifier for `k`-subcolorings.
* `Cslib.Complexity.triangleFreeCheck`, `Cslib.Complexity.TriangleFreeTwoSubcoloring`:
  polynomial-time triangle-freeness syntax guard and `2`-Subcoloring restricted to triangle-free
  graphs.

## Main results

* `Cslib.Complexity.computableInPolyTime_checkKSubcoloring`: native multi-tape Turing machine
  polynomial-time certificate for `checkKSubcoloring k`.
* `Cslib.Complexity.KSubcoloring.mem_NP`: `KSubcoloring k ∈ NP encGraph` for every `k : ℕ`.
* `Cslib.Complexity.computableInPolyTime_triangleFreeCheck`,
  `Cslib.Complexity.TriangleFreeTwoSubcoloring.mem_NP`: `NP` membership of `2`-Subcoloring on
  triangle-free graphs.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- A vertex labeling `c : {v // v ∈ G.vertices} → α` is a *subcoloring* of `G.induced` if no
color class contains an induced path on three vertices (`P₃`): whenever `c u = c v = c w` with
`G.induced.Adj u v`, `G.induced.Adj v w`, and `u ≠ w`, we also have `G.induced.Adj u w`. -/
@[expose]
def IsSubcoloringOn (G : Graph) {α : Type*} (c : {v // v ∈ G.vertices} → α) : Prop :=
  ∀ ⦃u v w : {x // x ∈ G.vertices}⦄,
    c u = c v → c v = c w → G.induced.Adj u v → G.induced.Adj v w → u ≠ w → G.induced.Adj u w

/-- The **`k`-Subcoloring** decision problem on finite listed graphs: `G ∈ KSubcoloring k` iff
`G.induced` admits a subcoloring with at most `k` colors (`Fin k`). -/
@[expose]
def KSubcoloring (k : ℕ) : Set Graph :=
  {G : Graph | ∃ c : {v // v ∈ G.vertices} → Fin k, IsSubcoloringOn G c}

/-- Boolean verifier checking whether `cs : List ℕ` encodes a valid `k`-subcoloring of `G` via
`colorOf`: every vertex receives a color `< k` and no three vertices of the same color form an
induced `P₃`. -/
def checkKSubcoloring (k : ℕ) (p : Graph × List ℕ) : Bool :=
  (p.1.vertices.all fun v ↦ decide (colorOf p.1 p.2 v < k)) &&
    (p.1.vertices.all fun u ↦
      p.1.vertices.all fun v ↦
        p.1.vertices.all fun w ↦
          !(decide (colorOf p.1 p.2 u = colorOf p.1 p.2 v) &&
            decide (colorOf p.1 p.2 v = colorOf p.1 p.2 w) &&
            p.1.adjBool u v && p.1.adjBool v w && decide (u ≠ w)) ||
            p.1.adjBool u w)

/-- Logical characterization of `checkKSubcoloring k (G, cs) = true`. -/
theorem checkKSubcoloring_eq_true_iff {k : ℕ} {G : Graph} {cs : List ℕ} :
    checkKSubcoloring k (G, cs) = true ↔
      (∀ v ∈ G.vertices, colorOf G cs v < k) ∧
        IsSubcoloringOn G (fun u ↦ colorOf G cs u.1) := by
  simp only [checkKSubcoloring, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not,
    Graph.adjBool_eq_true_iff, Graph.adjBool_eq_false_iff, IsSubcoloringOn, Graph.induced_adj]
  refine ⟨fun ⟨hbd, hsub⟩ ↦ ⟨hbd, fun u v w h1 h2 huv hvw hne ↦ ?_⟩,
    fun ⟨hbd, hsub⟩ ↦ ⟨hbd, fun u hu v hv w hw ↦ ?_⟩⟩
  · have hne' : u.1 ≠ w.1 := fun h ↦ hne (Subtype.ext h)
    rcases hsub u.1 u.2 v.1 v.2 w.1 w.2 with hleft | hright
    · exfalso
      rcases hleft with (((h1_f | h2_f) | huv_f) | hvw_f) | hne_f
      · exact h1_f h1
      · exact h2_f h2
      · exact huv_f huv
      · exact hvw_f hvw
      · exact hne_f hne'
    · exact hright
  · by_cases hcheck : colorOf G cs u = colorOf G cs v ∧ colorOf G cs v = colorOf G cs w ∧
        G.toSimpleGraph.Adj u v ∧ G.toSimpleGraph.Adj v w ∧ u ≠ w
    · obtain ⟨h1, h2, huv, hvw, hne⟩ := hcheck
      exact Or.inr (hsub (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) h1 h2 huv hvw
        fun h ↦ hne (congrArg Subtype.val h))
    · left
      by_cases hne : u ≠ w
      · left
        by_cases hvw : G.toSimpleGraph.Adj v w
        · left
          by_cases huv : G.toSimpleGraph.Adj u v
          · left
            by_cases h2 : colorOf G cs v = colorOf G cs w
            · exact Or.inl fun h1 ↦ hcheck ⟨h1, h2, huv, hvw, hne⟩
            · exact Or.inr h2
          · exact Or.inr huv
        · exact Or.inr hvw
      · exact Or.inr hne

/-- Native multi-tape Turing machine polynomial-time computability of `checkKSubcoloring k`. -/
@[fun_prop]
theorem computableInPolyTime_checkKSubcoloring (k : ℕ) :
    ComputableInPolyTime (checkKSubcoloring k) (encPair encGraph (encList encNat)) encBool := by
  unfold checkKSubcoloring
  fun_prop

/-- For every `k : ℕ`, `KSubcoloring k` belongs to `NP` under `encGraph`. -/
theorem KSubcoloring.mem_NP (k : ℕ) : KSubcoloring k ∈ NP encGraph := by
  refine mem_NP_of_colorOf id (computableInPolyTime_checkKSubcoloring k)
    (fun G ↦ G.length_vertices_le_encGraph)
    (fun G cs hcs ↦ ?_) (fun G hG ↦ ?_)
  · obtain ⟨hbd, hsub⟩ := checkKSubcoloring_eq_true_iff.mp hcs
    refine ⟨fun u ↦ ⟨colorOf G cs u.1, hbd u.1 u.2⟩, fun u v w h1 h2 huv hvw hne ↦ ?_⟩
    exact hsub (congrArg Fin.val h1) (congrArg Fin.val h2) huv hvw hne
  · classical
    obtain ⟨f, hf⟩ := hG
    let used : List (Fin k) :=
      (List.finRange k).filter fun a ↦ decide (∃ u : {v // v ∈ G.vertices}, f u = a)
    have hnodup : used.Nodup := (List.nodup_finRange k).filter _
    have hlen_used_k : used.length ≤ k :=
      (List.length_filter_le _ _).trans List.length_finRange.le
    have hlen_used_V : used.length ≤ G.vertices.length := by
      have hcard : used.toFinset.card = used.length := List.toFinset_card_of_nodup hnodup
      have hsub_fin : used.toFinset ⊆ (G.vertices.attach.map f).toFinset := by
        intro a ha
        rw [List.mem_toFinset] at ha ⊢
        simp only [used, List.mem_filter, decide_eq_true_eq] at ha
        obtain ⟨_, u, rfl⟩ := ha
        exact List.mem_map_of_mem (List.mem_attach _ u)
      calc used.length = used.toFinset.card := hcard.symm
        _ ≤ (G.vertices.attach.map f).toFinset.card := Finset.card_le_card hsub_fin
        _ ≤ (G.vertices.attach.map f).length := List.toFinset_card_le _
        _ = G.vertices.length := by simp
    let g : ℕ → ℕ := fun v ↦ if hv : v ∈ G.vertices then used.idxOf (f ⟨v, hv⟩) else 0
    have hmem_used : ∀ u : {v // v ∈ G.vertices}, f u ∈ used := by
      intro u
      simp only [used, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨u, rfl⟩
    refine ⟨g, fun v hv ↦ ?_, ?_⟩
    · dsimp only [id] at hv ⊢
      have hlt : used.idxOf (f ⟨v, hv⟩) < used.length := List.idxOf_lt_length_iff.mpr (hmem_used _)
      dsimp [g]
      rw [dite_eq_left hv]
      omega
    · dsimp only [id]
      rw [checkKSubcoloring_eq_true_iff]
      refine ⟨fun v hv ↦ ?_, fun u v w h1 h2 huv hvw hne ↦ ?_⟩
      · rw [colorOf_map hv]
        have hlt : used.idxOf (f ⟨v, hv⟩) < used.length :=
          List.idxOf_lt_length_iff.mpr (hmem_used _)
        dsimp [g]
        rw [dite_eq_left hv]
        omega
      · dsimp only at h1 h2
        rw [colorOf_map u.2, colorOf_map v.2] at h1
        rw [colorOf_map v.2, colorOf_map w.2] at h2
        dsimp [g] at h1 h2
        rw [dite_eq_left u.2, dite_eq_left v.2] at h1
        rw [dite_eq_left v.2, dite_eq_left w.2] at h2
        have hfu : used.idxOf (f u) < used.length := List.idxOf_lt_length_iff.mpr (hmem_used u)
        have hfv : used.idxOf (f v) < used.length := List.idxOf_lt_length_iff.mpr (hmem_used v)
        have hfw : used.idxOf (f w) < used.length := List.idxOf_lt_length_iff.mpr (hmem_used w)
        have heq1 : f u = f v := by
          have hget : used[used.idxOf (f u)]'hfu = used[used.idxOf (f v)]'hfv := by simp [h1]
          simpa [List.getElem_idxOf] using hget
        have heq2 : f v = f w := by
          have hget : used[used.idxOf (f v)]'hfv = used[used.idxOf (f w)]'hfw := by simp [h2]
          simpa [List.getElem_idxOf] using hget
        exact hf heq1 heq2 huv hvw hne

/-- Polynomial-time Boolean check that `G.induced` is triangle-free (`K₃`-free). -/
def triangleFreeCheck (G : Graph) : Bool :=
  G.vertices.all fun u ↦
    G.vertices.all fun v ↦
      G.vertices.all fun w ↦
        !(G.adjBool u v && G.adjBool v w && G.adjBool u w)

/-- `triangleFreeCheck G = true` iff no three declared vertices form a triangle in `G.induced`. -/
theorem triangleFreeCheck_eq_true_iff (G : Graph) :
    triangleFreeCheck G = true ↔
      ∀ ⦃u v w : {x // x ∈ G.vertices}⦄,
        G.induced.Adj u v → G.induced.Adj v w → ¬ G.induced.Adj u w := by
  simp only [triangleFreeCheck, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Graph.adjBool_eq_false_iff, Graph.induced_adj]
  refine ⟨fun h u v w huv hvw huw ↦ ?_, fun h u hu v hv w hw ↦ ?_⟩
  · rcases h u.1 u.2 v.1 v.2 w.1 w.2 with (h1 | h2) | h3
    · exact h1 huv
    · exact h2 hvw
    · exact h3 huw
  · by_cases huv : G.toSimpleGraph.Adj u v
    · by_cases hvw : G.toSimpleGraph.Adj v w
      · exact Or.inr (h (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) huv hvw)
      · exact Or.inl (Or.inr hvw)
    · exact Or.inl (Or.inl huv)

/-- Native polynomial-time computability of `triangleFreeCheck`. -/
@[fun_prop]
theorem computableInPolyTime_triangleFreeCheck :
    ComputableInPolyTime triangleFreeCheck encGraph encBool := by
  unfold triangleFreeCheck
  fun_prop

/-- `2`-Subcoloring restricted to triangle-free graphs (where each color class is a matching plus
isolated vertices). -/
@[expose]
def TriangleFreeTwoSubcoloring : Set Graph :=
  {G : Graph | triangleFreeCheck G = true ∧ G ∈ KSubcoloring 2}

/-- `TriangleFreeTwoSubcoloring` belongs to `NP` under `encGraph`. -/
theorem TriangleFreeTwoSubcoloring.mem_NP : TriangleFreeTwoSubcoloring ∈ NP encGraph :=
  mem_NP_of_guard computableInPolyTime_triangleFreeCheck (KSubcoloring.mem_NP 2)
    (fun _ ↦ Iff.rfl)

end Cslib.Complexity
