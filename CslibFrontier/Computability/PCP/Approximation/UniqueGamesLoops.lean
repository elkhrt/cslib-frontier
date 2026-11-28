module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.LabelCover
public import CslibFrontier.Foundations.Data.List.SelectDistinct

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import Mathlib.Data.List.GetD

/-!
# Self-Loop Elimination for Unique Games

Partitions the edges of an encoded Unique Game (`Cslib.PCP.Encoded.Graph (Fin L → Fin L)`) into
non-loops and self-loops:

* When more than half the edges are self-loops, `bestLoopSat` computes the exact maximum number of
  simultaneously satisfiable self-loops in polynomial time.
* Otherwise `dropLoops` discards self-loops to produce a nonempty loopless Unique Game while losing
  at most a factor of `2` in unsatisfiability (`unsatVal_dropLoops_le`) and satisfaction value
  (`one_sub_unsatVal_dropLoops_le`).
-/

public section

namespace CslibFrontier.PCP

open Cslib Cslib.PCP Cslib.PCP.Encoded Cslib.Complexity Finset
open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-- Computable inverse of a function `Fin L → Fin L` (exact inverse when `f` is bijective). -/
def invFinFun {L : ℕ} (hL : 0 < L) (f : Fin L → Fin L) (y : Fin L) : Fin L :=
  match (List.finRange L).find? fun x => decide (f x = y) with
  | some x => x
  | none => ⟨0, hL⟩

theorem invFinFun_apply_self {L : ℕ} (hL : 0 < L) {f : Fin L → Fin L} (hf : Function.Bijective f)
    (x : Fin L) : invFinFun hL f (f x) = x := by
  unfold invFinFun
  cases hfind : (List.finRange L).find? fun z => decide (f z = f x) with
  | none =>
    have hnone := List.find?_eq_none.1 hfind x (List.mem_finRange x)
    simp at hnone
  | some z =>
    have hsome := List.find?_some hfind
    simp only [decide_eq_true_eq] at hsome
    exact hf.1 hsome

theorem apply_invFinFun {L : ℕ} (hL : 0 < L) {f : Fin L → Fin L} (hf : Function.Bijective f)
    (y : Fin L) : f (invFinFun hL f y) = y := by
  obtain ⟨x, rfl⟩ := hf.2 y
  rw [invFinFun_apply_self hL hf x]

theorem bijective_invFinFun {L : ℕ} (hL : 0 < L) {f : Fin L → Fin L} (hf : Function.Bijective f) :
    Function.Bijective (invFinFun hL f) :=
  ⟨fun y₁ y₂ h => by rw [← apply_invFinFun hL hf y₁, ← apply_invFinFun hL hf y₂, h],
   fun x => ⟨f x, invFinFun_apply_self hL hf x⟩⟩

/-- Canonical fallback constraint `id : Fin L → Fin L`. -/
def idEdge (L : ℕ) : Edge (Fin L → Fin L) := ⟨0, 0, id⟩

/-- Encoding of an `Encoded.Graph (Fin L → Fin L)` matching `UniqueGamesConjecture`. -/
noncomputable abbrev encUG (L : ℕ) : Encoded.Graph (Fin L → Fin L) ↪ List Bool :=
  Encoded.Graph.encoding (encPi (encFinEnum (Fin L)))

/-- Encoding of an edge of a `Fin L`-alphabet Unique Game. -/
noncomputable abbrev encUGEdge (L : ℕ) : Edge (Fin L → Fin L) ↪ List Bool :=
  Edge.encoding (encPi (encFinEnum (Fin L)))

/-! ### Self-Loop Elimination -/

/-- Non-loop edges of an encoded Unique Game. -/
def nonLoopEdges {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) : List (Edge (Fin L → Fin L)) :=
  g.edges.filter fun e => decide (e.src ≠ e.dst)

/-- Self-loop edges of an encoded Unique Game. -/
def loopEdges {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) : List (Edge (Fin L → Fin L)) :=
  g.edges.filter fun e => decide (e.src = e.dst)

/-- The loopless graph obtained by discarding self-loops. -/
def dropLoops {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) : Encoded.Graph (Fin L → Fin L) :=
  ⟨g.vertices, nonLoopEdges g⟩

@[simp]
theorem edges_dropLoops {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) :
    (dropLoops g).edges = nonLoopEdges g := by rfl

theorem isUniqueGame_dropLoops {L : ℕ} {g : Encoded.Graph (Fin L → Fin L)}
    (hg : IsUniqueGame g) : IsUniqueGame (dropLoops g) := fun d hd =>
  hg d (List.mem_of_mem_filter hd)

theorem dropLoops_loopless {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) :
    ∀ e ∈ (dropLoops g).edges, e.src ≠ e.dst := fun e he => by
  have := (List.mem_filter.1 he).2
  simpa using this

/-- Maximum number of self-loops at vertex `v` satisfiable by a single label `ℓ : Fin L`. -/
def bestLoopAt {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (v : ℕ) : ℕ :=
  (List.finRange L).foldl
    (fun acc ℓ =>
      max acc ((loopEdges g).filter
        fun e => decide (e.src = v) && decide (e.constraint ℓ = ℓ)).length)
    0

/-- Deduplicated list of vertices carrying at least one self-loop. -/
def loopVertices {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) : List ℕ :=
  let vs := (loopEdges g).map Edge.src
  selectDistinct vs (List.replicate vs.length true)

/-- Exact maximum number of self-loops in `g` simultaneously satisfiable by any labeling. -/
def bestLoopSat {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) : ℕ :=
  ((loopVertices g).map (bestLoopAt g)).sum

private theorem foldl_max_ge {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init ∧
      ∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init (f a))
    refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx'

private theorem foldl_max_exists {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ)
    (hl : l ≠ []) (hinit : init = 0) :
    ∃ x ∈ l, l.foldl (fun acc x => max acc (f x)) init = f x := by
  subst hinit
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    suffices h : ∀ (l' : List α) (y : α),
        (∃ z ∈ y :: l', l'.foldl (fun acc x => max acc (f x)) (f y) = f z) by
      simpa [List.foldl_cons, Nat.zero_max] using h t a
    intro l'
    induction l' with
    | nil => intro y; exact ⟨y, List.mem_cons_self, rfl⟩
    | cons b r ih =>
      intro y
      simp only [List.foldl_cons]
      rcases le_total (f y) (f b) with hle | hle
      · rw [max_eq_right hle]
        obtain ⟨z, hz, hEq⟩ := ih b
        exact ⟨z, List.mem_cons_of_mem y hz, hEq⟩
      · rw [max_eq_left hle]
        obtain ⟨z, hz, hEq⟩ := ih y
        rcases List.mem_cons.1 hz with rfl | hz'
        · exact ⟨z, List.mem_cons_self, hEq⟩
        · exact ⟨z, List.mem_cons_of_mem y (List.mem_cons_of_mem b hz'), hEq⟩

theorem bestLoopAt_le {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (v : ℕ) (ℓ : Fin L) :
    ((loopEdges g).filter fun e => decide (e.src = v) && decide (e.constraint ℓ = ℓ)).length ≤
      bestLoopAt g v := by
  unfold bestLoopAt
  exact (foldl_max_ge (List.finRange L)
    (fun ℓ' => ((loopEdges g).filter
      fun e => decide (e.src = v) && decide (e.constraint ℓ' = ℓ')).length) 0).2
    ℓ (List.mem_finRange ℓ)

theorem exists_label_bestLoopAt {L : ℕ} (hL : 0 < L) (g : Encoded.Graph (Fin L → Fin L)) (v : ℕ) :
    ∃ ℓ : Fin L, bestLoopAt g v =
      ((loopEdges g).filter
        fun e => decide (e.src = v) && decide (e.constraint ℓ = ℓ)).length := by
  have hne : List.finRange L ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  obtain ⟨ℓ, -, hEq⟩ := foldl_max_exists (List.finRange L) _ 0 hne rfl
  exact ⟨ℓ, hEq⟩

/-- Number of edges of `g` satisfied by a labeling `σ`. -/
def satEdgeCount {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (σ : ℕ → Fin L) : ℕ :=
  (g.edges.filter fun e => decide (e.constraint (σ e.src) = σ e.dst)).length

theorem satEdgeCount_eq_card_compl_unsatEdges {L : ℕ} (g : Encoded.Graph (Fin L → Fin L))
    (σ : ℕ → Fin L) :
    satEdgeCount g σ + #((g.toGraph permutationEval).unsatEdges σ) = g.edges.length := by
  classical
  have hsat : satEdgeCount g σ =
      #(Finset.univ.filter fun i : Fin g.edges.length =>
        (g.toGraph permutationEval).Satisfies σ i) := by
    unfold satEdgeCount
    have hmap : g.edges = (List.finRange g.edges.length).map fun i => g.edges[i] := by
      refine List.ext_getElem (by simp) fun n h1 h2 => by simp
    conv_lhs => rw [hmap, List.filter_map, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1
    ext i
    simp [Graph.toGraph, ConstraintGraph.Satisfies, permutationEval]
  rw [hsat]
  have hcompl :
      #(Finset.univ.filter fun i : Fin g.edges.length =>
        (g.toGraph permutationEval).Satisfies σ i) +
      #(Finset.univ.filter fun i : Fin g.edges.length =>
        ¬ (g.toGraph permutationEval).Satisfies σ i) =
      #(Finset.univ : Finset (Fin g.edges.length)) :=
    Finset.card_filter_add_card_filter_not _
  simpa [ConstraintGraph.unsatEdges, Fintype.card_fin] using hcompl

theorem one_sub_unsatFrac_eq {L : ℕ} (g : Encoded.Graph (Fin L → Fin L)) (hm : 0 < g.edges.length)
    (σ : ℕ → Fin L) :
    1 - (g.toGraph permutationEval).unsatFrac σ = (satEdgeCount g σ : ℝ) / g.edges.length := by
  have hsum := satEdgeCount_eq_card_compl_unsatEdges g σ
  have hsumR : (satEdgeCount g σ : ℝ) + #((g.toGraph permutationEval).unsatEdges σ) =
      g.edges.length := by exact_mod_cast hsum
  have hmR : (g.edges.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [ConstraintGraph.unsatFrac, Fintype.card_fin]
  field_simp
  linarith

private theorem length_filter_or_of_disjoint {α : Type*} (l : List α) (p q : α → Bool)
    (hdisj : ∀ a ∈ l, !(p a && q a)) :
    (l.filter fun a => p a || q a).length = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hdisj a List.mem_cons_self
    have ht := ih fun x hx => hdisj x (List.mem_cons_of_mem a hx)
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

private theorem filter_mem_cons_length {L : ℕ} (σ : ℕ → Fin L) (v : ℕ) (rest : List ℕ)
    (hv_not : v ∉ rest) (l : List (Edge (Fin L → Fin L))) :
    (l.filter fun e =>
        decide (e.src ∈ v :: rest) && decide (e.constraint (σ e.src) = σ e.src)).length =
    (l.filter fun e => decide (e.src = v) && decide (e.constraint (σ v) = σ v)).length +
    (l.filter fun e =>
        decide (e.src ∈ rest) && decide (e.constraint (σ e.src) = σ e.src)).length := by
  have hdisj : ∀ e ∈ l, !((decide (e.src = v) && decide (e.constraint (σ v) = σ v)) &&
      (decide (e.src ∈ rest) && decide (e.constraint (σ e.src) = σ e.src))) := by
    intro e _
    by_cases h : e.src = v
    · subst h; simp [hv_not]
    · simp [h]
  rw [← length_filter_or_of_disjoint l _ _ hdisj]
  congr 1
  refine List.filter_congr fun e _ => ?_
  by_cases h1 : e.src = v
  · subst h1; simp [hv_not]
  · simp [h1]

/-- There exists a labeling of `g` satisfying at least `bestLoopSat g` edges. -/
theorem bestLoopSat_le_maxSat {L : ℕ} (hL : 0 < L) (g : Encoded.Graph (Fin L → Fin L)) :
    ∃ σ : ℕ → Fin L, bestLoopSat g ≤ satEdgeCount g σ := by
  classical
  let σ : ℕ → Fin L := fun v => Classical.choose (exists_label_bestLoopAt hL g v)
  refine ⟨σ, ?_⟩
  have hσ (v : ℕ) : bestLoopAt g v =
      ((loopEdges g).filter
        fun e => decide (e.src = v) && decide (e.constraint (σ v) = σ v)).length :=
    Classical.choose_spec (exists_label_bestLoopAt hL g v)
  have hnodup : (loopVertices g).Nodup := nodup_selectDistinct _ _
  have hsum_le : ∀ (vs : List ℕ), vs.Nodup →
      (vs.map fun v =>
        ((loopEdges g).filter fun e =>
          decide (e.src = v) && decide (e.constraint (σ v) = σ v)).length).sum ≤
      ((loopEdges g).filter fun e =>
          decide (e.src ∈ vs) && decide (e.constraint (σ e.src) = σ e.src)).length := by
    intro vs hnd
    induction vs with
    | nil => simp
    | cons v rest ih =>
      obtain ⟨hv_not, hrest_nd⟩ := List.nodup_cons.1 hnd
      simp only [List.map_cons, List.sum_cons]
      rw [filter_mem_cons_length σ v rest hv_not (loopEdges g)]
      exact Nat.add_le_add_left (ih hrest_nd) _
  have h1 := hsum_le (loopVertices g) hnodup
  have h2 : bestLoopSat g = (loopVertices g |>.map fun v =>
      ((loopEdges g).filter fun e =>
        decide (e.src = v) && decide (e.constraint (σ v) = σ v)).length).sum := by
    unfold bestLoopSat
    congr 1
    exact List.map_congr_left fun v _ => hσ v
  rw [h2]
  refine h1.trans ?_
  unfold loopEdges satEdgeCount
  rw [List.filter_filter]
  have hlen_le : ∀ (l : List (Edge (Fin L → Fin L))) (p q : Edge (Fin L → Fin L) → Bool),
      (∀ e, p e = true → q e = true) → (l.filter p).length ≤ (l.filter q).length := by
    intro l p q hpq
    induction l with
    | nil => simp
    | cons a t iht =>
      simp only [List.filter_cons]
      cases hpa : p a
      · cases hqa : q a <;> simp <;> omega
      · rw [hpq a hpa]; simp; omega
  refine hlen_le g.edges _ _ fun e he => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he ⊢
  rw [← he.2]
  exact he.1.2

/-- Every labeling of `g` satisfies at most `bestLoopSat g + (nonLoopEdges g).length` edges. -/
theorem satEdgeCount_le_bestLoopSat_add_nonLoops {L : ℕ} (g : Encoded.Graph (Fin L → Fin L))
    (σ : ℕ → Fin L) :
    satEdgeCount g σ ≤ bestLoopSat g + (nonLoopEdges g).length := by
  have hpart : satEdgeCount g σ =
      ((loopEdges g).filter fun e => decide (e.constraint (σ e.src) = σ e.dst)).length +
      ((nonLoopEdges g).filter fun e => decide (e.constraint (σ e.src) = σ e.dst)).length := by
    unfold satEdgeCount loopEdges nonLoopEdges
    rw [List.filter_filter, List.filter_filter]
    have hdisj : ∀ e ∈ g.edges,
        !((decide (e.constraint (σ e.src) = σ e.dst) && decide (e.src = e.dst)) &&
          (decide (e.constraint (σ e.src) = σ e.dst) && decide (e.src ≠ e.dst))) := by
      intro e _
      by_cases h : e.src = e.dst <;> simp [h]
    rw [← length_filter_or_of_disjoint g.edges _ _ hdisj]
    congr 1
    refine List.filter_congr fun e _ => ?_
    by_cases h : e.src = e.dst <;> simp [h]
  rw [hpart]
  refine Nat.add_le_add ?_ (List.length_filter_le _ _)
  have hnodup : (loopVertices g).Nodup := nodup_selectDistinct _ _
  have hmem_lv : ∀ e ∈ loopEdges g, e.src ∈ loopVertices g := fun e he => by
    unfold loopVertices
    rw [mem_selectDistinct_replicate]
    exact List.mem_map.2 ⟨e, he, rfl⟩
  have hsum_eq : ∀ (vs : List ℕ), vs.Nodup →
      ((loopEdges g).filter fun e =>
          decide (e.src ∈ vs) && decide (e.constraint (σ e.src) = σ e.src)).length =
      (vs.map fun v =>
        ((loopEdges g).filter fun e =>
          decide (e.src = v) && decide (e.constraint (σ v) = σ v)).length).sum := by
    intro vs hnd
    induction vs with
    | nil => simp
    | cons v rest ih =>
      obtain ⟨hv_not, hrest_nd⟩ := List.nodup_cons.1 hnd
      simp only [List.map_cons, List.sum_cons, ← ih hrest_nd]
      exact filter_mem_cons_length σ v rest hv_not (loopEdges g)
  have hfilt_eq :
      ((loopEdges g).filter fun e => decide (e.constraint (σ e.src) = σ e.dst)).length =
      ((loopEdges g).filter fun e =>
          decide (e.src ∈ loopVertices g) && decide (e.constraint (σ e.src) = σ e.src)).length := by
    congr 1
    refine List.filter_congr fun e he => ?_
    have hsd : e.src = e.dst := by
      have := (List.mem_filter.1 he).2
      simpa using this
    have hmem : e.src ∈ loopVertices g := hmem_lv e he
    simp [← hsd, hmem]
  rw [hfilt_eq, hsum_eq (loopVertices g) hnodup]
  unfold bestLoopSat
  clear hpart hfilt_eq hsum_eq hnodup hmem_lv
  induction (loopVertices g) with
  | nil => simp
  | cons v rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (bestLoopAt_le g v (σ v)) ih

/-- Dropping self-loops increases unsatisfiability by at most factor `2` when
`2 * |nonLoops| ≥ |E|`. -/
theorem unsatVal_dropLoops_le {L : ℕ} {g : Encoded.Graph (Fin L → Fin L)}
    (hm : 0 < g.edges.length) (hhalf : g.edges.length ≤ 2 * (nonLoopEdges g).length) :
    ((dropLoops g).toGraph permutationEval).unsatVal ≤
      2 * (g.toGraph permutationEval).unsatVal := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have : IsEmpty (ℕ → Fin 0) := ⟨fun f => (f 0).elim0⟩
    simp [ConstraintGraph.unsatVal]
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  obtain ⟨σ, hσ⟩ := (g.toGraph permutationEval).exists_unsatFrac_eq_unsatVal
  rw [← hσ]
  refine (((dropLoops g).toGraph permutationEval).unsatVal_le σ).trans ?_
  have hnon_pos : 0 < (nonLoopEdges g).length := by omega
  rw [ConstraintGraph.unsatFrac, ConstraintGraph.unsatFrac, Fintype.card_fin, Fintype.card_fin]
  have hunsat_le : #(((dropLoops g).toGraph permutationEval).unsatEdges σ) ≤
      #((g.toGraph permutationEval).unsatEdges σ) := by
    have h1 := satEdgeCount_eq_card_compl_unsatEdges (dropLoops g) σ
    have h2 := satEdgeCount_eq_card_compl_unsatEdges g σ
    have hdiff : (dropLoops g).edges.length - satEdgeCount (dropLoops g) σ ≤
        g.edges.length - satEdgeCount g σ := by
      have : ∀ (l : List (Edge (Fin L → Fin L))),
          (l.filter (fun e => decide (e.src ≠ e.dst))).length -
            ((l.filter (fun e => decide (e.src ≠ e.dst))).filter
              (fun e => decide (e.constraint (σ e.src) = σ e.dst))).length ≤
          l.length - (l.filter (fun e => decide (e.constraint (σ e.src) = σ e.dst))).length := by
        intro l
        induction l with
        | nil => simp
        | cons e es ih =>
          have hle1 : (es.filter (fun e : Edge (Fin L → Fin L) =>
              decide (e.constraint (σ e.src) = σ e.dst))).length ≤ es.length :=
            List.length_filter_le _ _
          have hle2 : ((es.filter (fun e : Edge (Fin L → Fin L) => decide (e.src ≠ e.dst))).filter
              (fun e : Edge (Fin L → Fin L) => decide (e.constraint (σ e.src) = σ e.dst))).length ≤
              (es.filter (fun e : Edge (Fin L → Fin L) => decide (e.src ≠ e.dst))).length :=
            List.length_filter_le _ _
          simp only [List.filter_cons, List.length_cons]
          cases hne : decide (e.src ≠ e.dst) <;>
            cases hc : decide (e.constraint (σ e.src) = σ e.dst)
          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · simp only [↓reduceIte, List.filter_cons, hc, Bool.false_eq_true, List.length_cons]
            omega
          · simp only [↓reduceIte, List.filter_cons, hc, List.length_cons]; omega
      simpa [dropLoops, nonLoopEdges, satEdgeCount] using this g.edges
    omega
  have h1 : (#(((dropLoops g).toGraph permutationEval).unsatEdges σ) : ℝ) ≤
      #((g.toGraph permutationEval).unsatEdges σ) := by exact_mod_cast hunsat_le
  have h2 : (g.edges.length : ℝ) ≤ 2 * ((dropLoops g).edges.length : ℝ) := by
    simpa [dropLoops] using
      (by exact_mod_cast hhalf : (g.edges.length : ℝ) ≤ 2 * (nonLoopEdges g).length)
  have hmR : (0 : ℝ) < g.edges.length := Nat.cast_pos.2 hm
  have hm'R : (0 : ℝ) < (dropLoops g).edges.length := Nat.cast_pos.2 hnon_pos
  rw [mul_div_assoc', div_le_div_iff₀ hm'R hmR]
  nlinarith

/-- Dropping self-loops multiplies satisfaction value by at most `2` when
`2 * |nonLoops| ≥ |E|`. -/
theorem one_sub_unsatVal_dropLoops_le {L : ℕ} {g : Encoded.Graph (Fin L → Fin L)}
    (hm : 0 < g.edges.length) (hhalf : g.edges.length ≤ 2 * (nonLoopEdges g).length) :
    1 - ((dropLoops g).toGraph permutationEval).unsatVal ≤
      2 * (1 - (g.toGraph permutationEval).unsatVal) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have : IsEmpty (ℕ → Fin 0) := ⟨fun f => (f 0).elim0⟩
    simp [ConstraintGraph.unsatVal]
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hnon_pos : 0 < (nonLoopEdges g).length := by omega
  obtain ⟨σ, hσ⟩ := ((dropLoops g).toGraph permutationEval).exists_unsatFrac_eq_unsatVal
  rw [← hσ, one_sub_unsatFrac_eq (dropLoops g) hnon_pos σ]
  have hval_le : 1 - (g.toGraph permutationEval).unsatFrac σ ≤
      1 - (g.toGraph permutationEval).unsatVal :=
    sub_le_sub_left ((g.toGraph permutationEval).unsatVal_le σ) 1
  rw [one_sub_unsatFrac_eq g hm σ] at hval_le
  have hsat_le : satEdgeCount (dropLoops g) σ ≤ satEdgeCount g σ := by
    unfold satEdgeCount dropLoops nonLoopEdges
    rw [List.filter_filter]
    have hlen : ∀ (l : List (Edge (Fin L → Fin L))) (p q : Edge (Fin L → Fin L) → Bool),
        (∀ e, p e = true → q e = true) → (l.filter p).length ≤ (l.filter q).length := by
      intro l p q hpq
      induction l with
      | nil => simp
      | cons a t iht =>
        simp only [List.filter_cons]
        cases hpa : p a
        · cases hqa : q a <;> simp <;> omega
        · rw [hpq a hpa]; simp; omega
    exact hlen g.edges _ _ fun e he => (Bool.and_eq_true_iff.1 he).1
  have hsatR : (satEdgeCount (dropLoops g) σ : ℝ) ≤ satEdgeCount g σ := by exact_mod_cast hsat_le
  have h2 : (g.edges.length : ℝ) ≤ 2 * ((dropLoops g).edges.length : ℝ) := by
    simpa [dropLoops] using
      (by exact_mod_cast hhalf : (g.edges.length : ℝ) ≤ 2 * (nonLoopEdges g).length)
  have hmR : (0 : ℝ) < g.edges.length := Nat.cast_pos.2 hm
  have hm'R : (0 : ℝ) < (dropLoops g).edges.length := Nat.cast_pos.2 hnon_pos
  have hstep : (satEdgeCount (dropLoops g) σ : ℝ) / (dropLoops g).edges.length ≤
      2 * ((satEdgeCount g σ : ℝ) / g.edges.length) := by
    rw [mul_div_assoc', div_le_div_iff₀ hm'R hmR]
    nlinarith
  linarith

/-! ### Polynomial-Time Certificates for Self-Loop Preprocessing -/

theorem computableInPolyTime_nonLoopEdges (L : ℕ) :
    ComputableInPolyTime (nonLoopEdges (L := L)) (encUG L) (encList (encUGEdge L)) := by
  unfold nonLoopEdges
  have hedges : ComputableInPolyTime (fun g : Encoded.Graph (Fin L → Fin L) => g.edges)
      (encUG L) (encList (encUGEdge L)) := Encoded.Graph.isPolyTime_edges id'
  have hsrc : ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × Edge (Fin L → Fin L) =>
      p.2.src) (encPair (encUG L) (encUGEdge L)) encUnary :=
    Edge.isPolyTime_src (snd _ _)
  have hdst : ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × Edge (Fin L → Fin L) =>
      p.2.dst) (encPair (encUG L) (encUGEdge L)) encUnary :=
    Edge.isPolyTime_dst (snd _ _)
  exact filterWithInput (test := fun _ e => decide (e.src ≠ e.dst)) hedges
    (decide_not (decide_eq' hsrc hdst))

theorem computableInPolyTime_loopEdges (L : ℕ) :
    ComputableInPolyTime (loopEdges (L := L)) (encUG L) (encList (encUGEdge L)) := by
  unfold loopEdges
  have hedges : ComputableInPolyTime (fun g : Encoded.Graph (Fin L → Fin L) => g.edges)
      (encUG L) (encList (encUGEdge L)) := Encoded.Graph.isPolyTime_edges id'
  have hsrc : ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × Edge (Fin L → Fin L) =>
      p.2.src) (encPair (encUG L) (encUGEdge L)) encUnary :=
    Edge.isPolyTime_src (snd _ _)
  have hdst : ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × Edge (Fin L → Fin L) =>
      p.2.dst) (encPair (encUG L) (encUGEdge L)) encUnary :=
    Edge.isPolyTime_dst (snd _ _)
  exact filterWithInput (test := fun _ e => decide (e.src = e.dst)) hedges (decide_eq' hsrc hdst)

theorem computableInPolyTime_dropLoops (L : ℕ) :
    ComputableInPolyTime (dropLoops (L := L)) (encUG L) (encUG L) :=
  Encoded.Graph.isPolyTime_mk (Encoded.Graph.isPolyTime_vertices id')
    (computableInPolyTime_nonLoopEdges L)

private theorem computableInPolyTime_bestLoopAt (L : ℕ) :
    ComputableInPolyTime (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => bestLoopAt p.1 p.2)
      (encPair (encUG L) encUnary) encUnary := by
  unfold bestLoopAt
  have hloop_count (ℓ : Fin L) :
      ComputableInPolyTime
        (fun p : Encoded.Graph (Fin L → Fin L) × ℕ =>
          ((loopEdges p.1).filter
            fun e => decide (e.src = p.2) && decide (e.constraint ℓ = ℓ)).length)
        (encPair (encUG L) encUnary) encUnary := by
    have hle : ComputableInPolyTime
        (fun p : Encoded.Graph (Fin L → Fin L) × ℕ => loopEdges p.1)
        (encPair (encUG L) encUnary) (encList (encUGEdge L)) :=
      (computableInPolyTime_loopEdges L).comp' (fst _ _)
    have he_src : ComputableInPolyTime
        (fun q : (Encoded.Graph (Fin L → Fin L) × ℕ) × Edge (Fin L → Fin L) => q.2.src)
        (encPair (encPair (encUG L) encUnary) (encUGEdge L)) encUnary :=
      Edge.isPolyTime_src (snd _ _)
    have hv : ComputableInPolyTime
        (fun q : (Encoded.Graph (Fin L → Fin L) × ℕ) × Edge (Fin L → Fin L) => q.1.2)
        (encPair (encPair (encUG L) encUnary) (encUGEdge L)) encUnary :=
      (snd _ _).comp' (fst _ _)
    have hc : ComputableInPolyTime
        (fun q : (Encoded.Graph (Fin L → Fin L) × ℕ) × Edge (Fin L → Fin L) => q.2.constraint)
        (encPair (encPair (encUG L) encUnary) (encUGEdge L)) (encPi (encFinEnum (Fin L))) :=
      Edge.isPolyTime_constraint (snd _ _)
    have hfix : ComputableInPolyTime
        (fun q : (Encoded.Graph (Fin L → Fin L) × ℕ) × Edge (Fin L → Fin L) =>
          decide (q.2.constraint ℓ = ℓ))
        (encPair (encPair (encUG L) encUnary) (encUGEdge L)) encBool :=
      (ComputableInPolyTime.of_finite (encIn := encPi (encFinEnum (Fin L))) (encOut := encBool)
        (fun f : Fin L → Fin L => decide (f ℓ = ℓ))).comp' hc
    have hfilt : ComputableInPolyTime
        (fun p : Encoded.Graph (Fin L → Fin L) × ℕ =>
          (loopEdges p.1).filter fun e => decide (e.src = p.2) && decide (e.constraint ℓ = ℓ))
        (encPair (encUG L) encUnary) (encList (encUGEdge L)) :=
      filterWithInput (test := fun p e => decide (e.src = p.2) && decide (e.constraint ℓ = ℓ))
        hle (bool_and' (decide_eq' he_src hv) hfix)
    exact (length_list (encUGEdge L)).comp' hfilt
  suffices hgen : ∀ (ls : List (Fin L)) (init : Encoded.Graph (Fin L → Fin L) × ℕ → ℕ),
      ComputableInPolyTime init (encPair (encUG L) encUnary) encUnary →
      ComputableInPolyTime
        (fun p => ls.foldl
          (fun acc ℓ =>
            max acc ((loopEdges p.1).filter fun e =>
              decide (e.src = p.2) && decide (e.constraint ℓ = ℓ)).length)
          (init p))
        (encPair (encUG L) encUnary) encUnary from
    hgen (List.finRange L) (fun _ => 0) (const 0)
  intro ls
  induction ls with
  | nil => intro init hinit; exact hinit
  | cons ℓ rest ih =>
    intro init hinit
    have hmax : ComputableInPolyTime
        (fun p : Encoded.Graph (Fin L → Fin L) × ℕ =>
          max (init p) ((loopEdges p.1).filter fun e =>
            decide (e.src = p.2) && decide (e.constraint ℓ = ℓ)).length)
        (encPair (encUG L) encUnary) encUnary := by
      have hcnt := hloop_count ℓ
      have hite := ite_decide (condition := fun p => init p ≤
          ((loopEdges p.1).filter fun e =>
            decide (e.src = p.2) && decide (e.constraint ℓ = ℓ)).length)
        (unary_le' hinit hcnt) hcnt hinit
      exact hite
    exact ih _ hmax

theorem computableInPolyTime_bestLoopSat (L : ℕ) :
    ComputableInPolyTime (bestLoopSat (L := L)) (encUG L) encUnary := by
  unfold bestLoopSat
  have hvs : ComputableInPolyTime
      (fun g : Encoded.Graph (Fin L → Fin L) => (loopEdges g).map Edge.src)
      (encUG L) (encList encUnary) :=
    mapWithInput (f := fun _ e => e.src) (computableInPolyTime_loopEdges L)
      (Edge.isPolyTime_src (snd _ _))
  have hlv : ComputableInPolyTime (loopVertices (L := L)) (encUG L) (encList encUnary) := by
    unfold loopVertices
    have hrep : ComputableInPolyTime
        (fun g : Encoded.Graph (Fin L → Fin L) =>
          List.replicate ((loopEdges g).map Edge.src).length true)
        (encUG L) encBits := by
      have h1 : ComputableInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits := by
        fun_prop
      exact h1.comp' ((length_list encUnary).comp' hvs)
    exact (computableInPolyTime_selectDistinct encUnary).comp' (hvs.prod hrep)
  have hvals : ComputableInPolyTime
      (fun g : Encoded.Graph (Fin L → Fin L) => (loopVertices g).map (bestLoopAt g))
      (encUG L) (encList encUnary) :=
    mapWithInput (f := fun g v => bestLoopAt g v) hlv (computableInPolyTime_bestLoopAt L)
  have hsum : ComputableInPolyTime (fun l : List ℕ => l.sum) (encList encUnary) encUnary := by
    have hfold : ComputableInPolyTime
        (fun l : List ℕ => l.foldl (fun acc x => acc + x) 0) (encList encUnary) encUnary := by
      have hB : PolyBounded (fun l : List ℕ => (encList encUnary l).length)
          (fun l : List ℕ => (encList encUnary l).length) := PolyBounded.self
      have hstep : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.2 + q.2)
          (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary :=
        unary_add' ((snd _ _).comp' (fst _ _)) (snd _ _)
      refine foldlWith (par := fun l => l) id' id' (const 0) hstep hB fun l i hi => ?_
      have hsum_le : ∀ (xs : List ℕ) (a : ℕ), xs.foldl (· + ·) a = a + xs.sum := by
        intro xs; induction xs with
        | nil => intro a; simp
        | cons x t iht => intro a; simp only [List.foldl_cons, List.sum_cons, iht]; omega
      rw [hsum_le, zero_add]
      have hsub : (l.take i).sum ≤ l.sum := by
        have h1 := List.take_append_drop i l
        have h2 := congrArg List.sum h1
        rw [List.sum_append] at h2
        omega
      have hlen_sum : ∀ xs : List ℕ, xs.sum ≤ (encList encUnary xs).length := by
        intro xs
        induction xs with
        | nil => simp
        | cons x t iht =>
          have hcons : (encList encUnary (x :: t)).length =
              2 * x + 1 + (encList encUnary t).length := by
            simp only [encList_cons, List.length_append, Turing.MultiTapeTM.length_frame,
              encUnary_apply, List.length_replicate]
          simp only [List.sum_cons]
          omega
      simpa only [encUnary_apply, List.length_replicate] using hsub.trans (hlen_sum l)
    convert hfold using 1
    funext l
    have : ∀ (xs : List ℕ) (a : ℕ), xs.foldl (· + ·) a = a + xs.sum := by
      intro xs; induction xs with
      | nil => intro a; simp
      | cons x t iht => intro a; simp only [List.foldl_cons, List.sum_cons, iht]; omega
    simp [this]
  exact hsum.comp' hvals

end CslibFrontier.PCP
