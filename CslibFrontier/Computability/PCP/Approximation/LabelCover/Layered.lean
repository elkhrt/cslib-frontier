/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Positivity

/-!
# Layered Label Cover and Uniform-Pair Gap Reductions

This module formalizes `T`-Layered Label Cover (`LayeredGraph`, `GapLayeredLabelCover`, and
`GapUniformLayeredLabelCover`) for constant layer counts `T ≥ 2`, and establishes polynomial-time
NP-hardness reductions from small-soundness bipartite Label Cover to both variants for every
soundness threshold `δ ∈ (0, 1)`.

## Main definitions

* `LayeredGraph`: `T`-layered projection constraint graph with per-layer vertex count `vertices`
  and directed projection constraints `(i, j, e)` between layers.
* `GapLayeredLabelCover`: promise gap problem requiring every pair of layers `i < j` to satisfy at
  least a `c` fraction of constraints on yes-instances and at most `s` on no-instances.
* `GapUniformLayeredLabelCover`: restriction to instances whose layer pairs `i < j` all have the
  same positive number of edges (`LayeredGraph.HasUniformPairs`).

## Main results

* `GapLayeredLabelCover_npHard`: NP-hardness of `GapLayeredLabelCover T hT _ 1 δ` for every
  `2 ≤ T` and `0 < δ < 1`.
* `GapUniformLayeredLabelCover_npHard`: NP-hardness of `GapUniformLayeredLabelCover T hT _ 1 δ`
  for every `2 ≤ T` and `0 < δ < 1`.
-/

@[expose] public section

namespace CslibFrontier.Computability.PCP.Approximation.LabelCover

open Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

/-- Default left alphabet for parallel-repeated bipartite Label Cover. -/
abbrev LabelCoverLeft (k : ℕ) : Type :=
  Fin k → (Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool))

/-- Default right alphabet for parallel-repeated bipartite Label Cover. -/
abbrev LabelCoverRight (k : ℕ) : Type :=
  Fin k → Bool × (Fin 6 → Bool)

/-- Canonical encoding for `LabelCoverLeft k`. -/
noncomputable def encLabelCoverLeft (k : ℕ) : LabelCoverLeft k ↪ List Bool :=
  encPi (encPair (encPair encBool (encPi encBool)) (encPair encBool (encPi encBool)))

/-- Canonical encoding for `LabelCoverRight k`. -/
noncomputable def encLabelCoverRight (k : ℕ) : LabelCoverRight k ↪ List Bool :=
  encPi (encPair encBool (encPi encBool))

/-- For every soundness `δ ∈ (0, 1)`, there is `k > 0` such that `GapLabelCover` with
completeness `1` and soundness `δ` is NP-hard. -/
theorem LabelCover_npHard {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ k : ℕ, 0 < k ∧ PromiseProblem.NPHard
      (Graph.encoding (encPi (encLabelCoverRight k)))
      (GapLabelCover (LabelCoverLeft k) (LabelCoverRight k) 1 δ) :=
  exists_GapLabelCover_npHard hδ hδ1

/-- A `T`-Layered Label Cover instance with vertex count `vertices` per layer and finite
label alphabet `α`, storing projection constraints `(i, j, e)` between layers `i < j`. -/
@[ext] structure LayeredGraph (T : ℕ) (α : Type) where
  /-- Number of vertices in each layer. -/
  vertices : ℕ
  /-- List of projection edges `(i, j, e)` from vertex `e.src` in layer `i` to `e.dst` in `j`. -/
  edges : List (Fin T × Fin T × Edge (α → α))

namespace LayeredGraph

/-- Encoding of a `LayeredGraph T α` for fixed `T` and finite alphabet `α`. -/
noncomputable def encoding (T : ℕ) {α : Type} [Fintype α]
    (encA : α ↪ List Bool) :
    LayeredGraph T α ↪ List Bool :=
  ⟨fun H => encPair encUnary
      (encList (encPair (encFinEnum (Fin T)) (encPair (encFinEnum (Fin T))
        (Edge.encoding (encPi encA)))))
      (H.vertices, H.edges),
    fun H₁ H₂ h => by
      have h' := (encPair encUnary
        (encList (encPair (encFinEnum (Fin T)) (encPair (encFinEnum (Fin T))
          (Edge.encoding (encPi encA)))))).injective h
      exact LayeredGraph.ext (congrArg Prod.fst h') (congrArg Prod.snd h')⟩

/-- Assemble a computed vertex count and edge list into a `LayeredGraph`. -/
theorem isPolyTime_mk {T : ℕ} {α Input : Type} [Fintype α]
    {input : Input ↪ List Bool} {encA : α ↪ List Bool}
    {vertices : Input → ℕ} {edges : Input → List (Fin T × Fin T × Edge (α → α))}
    (hvertices : ComputableInPolyTime vertices input encUnary)
    (hedges : ComputableInPolyTime edges input
      (encList (encPair (encFinEnum (Fin T)) (encPair (encFinEnum (Fin T))
        (Edge.encoding (encPi encA)))))) :
    ComputableInPolyTime (fun x => (⟨vertices x, edges x⟩ : LayeredGraph T α))
      input (LayeredGraph.encoding T encA) :=
  (hvertices.prod hedges).of_enc_eq fun _ => rfl

/-- A `LayeredGraph T α` is well-formed when every edge satisfies `i < j` and both endpoints
are below `H.vertices`. -/
def IsWellFormed {T : ℕ} {α : Type} (H : LayeredGraph T α) : Prop :=
  ∀ e ∈ H.edges, e.1 < e.2.1 ∧ e.2.2.src < H.vertices ∧ e.2.2.dst < H.vertices

/-- The list of projection constraints between layer `i` and layer `j`. -/
def pairEdges {T : ℕ} {α : Type} (H : LayeredGraph T α) (i j : Fin T) :
    List (Edge (α → α)) :=
  (H.edges.filter fun e => decide (e.1 = i ∧ e.2.1 = j)).map fun e => e.2.2

/-- Number of satisfied constraints between layer `i` and layer `j` under labeling `σ`. -/
def pairSatisfiedCount {T : ℕ} {α : Type} [DecidableEq α]
    (H : LayeredGraph T α) (i j : Fin T) (σ : Fin T → ℕ → α) : ℕ :=
  (H.pairEdges i j).countP fun e => decide (e.constraint (σ i e.src) = σ j e.dst)

/-- Fraction of satisfied constraints between layer `i` and layer `j` under `σ`
(defined as `1` when empty). -/
noncomputable def pairSatVal {T : ℕ} {α : Type} [DecidableEq α]
    (H : LayeredGraph T α) (i j : Fin T) (σ : Fin T → ℕ → α) : ℝ :=
  if (H.pairEdges i j).isEmpty then 1
  else (H.pairSatisfiedCount i j σ : ℝ) / (H.pairEdges i j).length

/-- Every layer pair `(i, j)` with `i < j` has the same nonempty edge count. -/
def HasUniformPairs {T : ℕ} {α : Type} (H : LayeredGraph T α) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ i j : Fin T, i < j → (H.pairEdges i j).length = m

end LayeredGraph

/-- Gap problem for `T`-Layered Label Cover: yes-instances have a labeling satisfying at least a
`c` fraction of every layer pair `i < j`; no-instances satisfy at most an `s` fraction of every
layer pair `i < j` (with `s < c`), assuming `2 ≤ T`. -/
noncomputable def GapLayeredLabelCover (T : ℕ) (hT : 2 ≤ T)
    (α : Type) [DecidableEq α] (c s : ℝ) : PromiseProblem (LayeredGraph T α) where
  yes := {H | H.IsWellFormed ∧
    ∃ σ : Fin T → ℕ → α, ∀ i j : Fin T, i < j → c ≤ H.pairSatVal i j σ}
  no := {H | H.IsWellFormed ∧ s < c ∧
    ∀ i j : Fin T, i < j → ∀ σ : Fin T → ℕ → α, H.pairSatVal i j σ ≤ s}
  disjoint := Set.disjoint_left.2 fun H ⟨_, σ, hyes⟩ ⟨_, hsc, hno⟩ => by
    have h01 : (⟨0, by omega⟩ : Fin T) < ⟨1, hT⟩ := by simp [Fin.lt_def]
    exact (hyes _ _ h01).not_gt ((hno _ _ h01 σ).trans_lt hsc)

/-- Lift a bipartite projection into a projection on `LabelCoverLeft k` by duplicating the right
label into both halves of the pair. -/
def liftConstraint {k : ℕ} (π : LabelCoverLeft k → LabelCoverRight k) :
    LabelCoverLeft k → LabelCoverLeft k :=
  fun b i => (π b i, π b i)

/-- Every `(i, j)` pair (`i < j`) receives a disjoint bipartite copy of `g.edges`,
mapping `d.src ↦ 2 * d.src` in layer `i` and `d.dst ↦ 2 * d.dst + 1` in layer `j`. -/
def reduceToLayered (T k : ℕ) (g : Graph (LabelCoverLeft k → LabelCoverRight k)) :
    LayeredGraph T (LabelCoverLeft k) :=
  let maxEnd := g.edges.foldl (fun m d => max m (max d.src d.dst + 1)) g.vertices
  let layerPairs := (List.finRange T).flatMap fun i =>
    ((List.finRange T).filter fun j => decide (i < j)).map fun j => (i, j)
  let liftedEdges := layerPairs.flatMap fun ij =>
    g.edges.map fun d => (ij.1, ij.2, ⟨2 * d.src, 2 * d.dst + 1, liftConstraint d.constraint⟩)
  ⟨2 * maxEnd, liftedEdges⟩

private theorem pairEdges_map_fst_snd {T : ℕ} {α : Type}
    (pairs : List (Fin T × Fin T)) (hnodup : pairs.Nodup) (i j : Fin T) (hij : (i, j) ∈ pairs)
    (es : List (Edge (α → α))) :
    LayeredGraph.pairEdges
      ⟨0, pairs.flatMap fun ij => es.map fun e => (ij.1, ij.2, e)⟩ i j = es := by
  simp only [LayeredGraph.pairEdges]
  induction pairs with
  | nil => simp at hij
  | cons p ps ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hp_not, hps⟩
    simp only [List.flatMap_cons, List.filter_append, List.map_append]
    rcases List.mem_cons.mp hij with rfl | hij'
    · have h1 : (es.map fun e => (i, j, e)).filter (fun e => decide (e.1 = i ∧ e.2.1 = j)) =
          es.map fun e => (i, j, e) := by
        rw [List.filter_eq_self]
        intro x hx
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
        simp
      have h2 : (ps.flatMap fun ij => es.map fun e => (ij.1, ij.2, e)).filter
          (fun e => decide (e.1 = i ∧ e.2.1 = j)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨q, hq, hx'⟩ := List.mem_flatMap.mp hx
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx'
        simp only [decide_eq_true_eq]
        intro hEq
        exact hp_not (by cases q; simp only at hEq; cases hEq.1; cases hEq.2; exact hq)
      simp only [h1, h2, List.map_nil, List.append_nil, List.map_map, Function.comp_def]
      simp
    · have h1 : (es.map fun e => (p.1, p.2, e)).filter
          (fun e => decide (e.1 = i ∧ e.2.1 = j)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
        simp only [decide_eq_true_eq]
        intro hEq
        exact hp_not (by cases p; simp only at hEq; cases hEq.1; cases hEq.2; exact hij')
      simp only [h1, List.map_nil, List.nil_append]
      exact ih hps hij'

private theorem nodup_layerPairs (T : ℕ) :
    ((List.finRange T).flatMap fun i =>
      ((List.finRange T).filter fun j => decide (i < j)).map fun j => (i, j)).Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro i _
    exact (List.Nodup.filter _ (List.nodup_finRange T)).map fun a b h => by
      cases h; rfl
  · refine (List.nodup_finRange T).pairwise_of_forall_ne fun i _ j _ hij => ?_
    intro x hx₁ hx₂
    obtain ⟨b₁, _, hb₁⟩ := List.mem_map.mp hx₁
    obtain ⟨b₂, _, hb₂⟩ := List.mem_map.mp hx₂
    rw [← hb₁] at hb₂
    exact hij (Prod.ext_iff.mp hb₂).1.symm

/-- Every ordered pair `(i, j)` (`i < j`) has an exact lifted copy of `g.edges` in
`reduceToLayered T k g`. -/
theorem reduceToLayered_pairEdges (T k : ℕ) (g : Graph (LabelCoverLeft k → LabelCoverRight k))
    (i j : Fin T) (hij : i < j) :
    (reduceToLayered T k g).pairEdges i j =
      g.edges.map fun d => ⟨2 * d.src, 2 * d.dst + 1, liftConstraint d.constraint⟩ := by
  let pairs := (List.finRange T).flatMap fun a =>
    ((List.finRange T).filter fun b => decide (a < b)).map fun b => (a, b)
  let es : List (Edge (LabelCoverLeft k → LabelCoverLeft k)) :=
    g.edges.map fun d => ⟨2 * d.src, 2 * d.dst + 1, liftConstraint d.constraint⟩
  have hmem : (i, j) ∈ pairs := by
    refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
    exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij⟩, rfl⟩
  have h := pairEdges_map_fst_snd pairs (nodup_layerPairs T) i j hmem es
  have hmap :
      (pairs.flatMap fun ij =>
        g.edges.map fun d =>
          (ij.1, ij.2, (⟨2 * d.src, 2 * d.dst + 1, liftConstraint d.constraint⟩ :
            Edge (LabelCoverLeft k → LabelCoverLeft k)))) =
      (pairs.flatMap fun ij => es.map fun e => (ij.1, ij.2, e)) := by
    simp only [es, List.map_map, Function.comp_def]
  change ((reduceToLayered T k g).edges.filter fun e => decide (e.1 = i ∧ e.2.1 = j)).map
    (fun e => e.2.2) = es
  dsimp only [reduceToLayered]
  rw [hmap]
  exact h

private theorem foldl_max_ge {C : Type} (l : List (Edge C)) (init : ℕ) :
    init ≤ l.foldl (fun m d => max m (max d.src d.dst + 1)) init ∧
      ∀ d ∈ l, max d.src d.dst + 1 ≤ l.foldl (fun m d => max m (max d.src d.dst + 1)) init := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    obtain ⟨h1, h2⟩ := ih (max init (max a.src a.dst + 1))
    refine ⟨(le_max_left _ _).trans h1, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact (le_max_right _ _).trans h1
    · exact h2 d hd

/-- `reduceToLayered T k g` is always well-formed. -/
theorem reduceToLayered_wellFormed (T k : ℕ) (g : Graph (LabelCoverLeft k → LabelCoverRight k)) :
    (reduceToLayered T k g).IsWellFormed := by
  intro e he
  dsimp only [reduceToLayered] at he ⊢
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, decide_eq_true_eq] at he
  rcases he with ⟨⟨i, j⟩, ⟨a, -, b, ⟨-, hab⟩, hp⟩, d, hd, rfl⟩
  cases hp
  have hbd := (foldl_max_ge g.edges g.vertices).2 d hd
  refine ⟨hab, ?_, ?_⟩ <;> dsimp only <;> omega

/-- Completeness preservation for `reduceToLayered`. -/
theorem reduceToLayered_yes {T k : ℕ} (hT : 2 ≤ T) {δ : ℝ}
    (g : Graph (LabelCoverLeft k → LabelCoverRight k))
    (hg : g ∈ (GapLabelCover (LabelCoverLeft k) (LabelCoverRight k) 1 δ).yes) :
    reduceToLayered T k g ∈ (GapLayeredLabelCover T hT (LabelCoverLeft k) 1 δ).yes := by
  refine ⟨reduceToLayered_wellFormed T k g, ?_⟩
  rw [GapLabelCover, PromiseProblem.mem_yes_gapMax] at hg
  have hunsat : (g.toGraph projectionEval).unsatVal = 0 :=
    le_antisymm (by linarith) (g.toGraph projectionEval).unsatVal_nonneg
  obtain ⟨ℓ, r, hsat⟩ := (satisfiable_toGraph_projectionEval_iff g).1
    (((g.toGraph projectionEval).unsatVal_eq_zero_iff).1 hunsat)
  let σ : Fin T → ℕ → LabelCoverLeft k := fun _ v =>
    if Even v then ℓ (v / 2) else fun m => (r ((v - 1) / 2) m, r ((v - 1) / 2) m)
  refine ⟨σ, fun i j hij => ?_⟩
  have hpe := reduceToLayered_pairEdges T k g i j hij
  rw [LayeredGraph.pairSatVal]
  split_ifs with hempty
  · exact le_rfl
  · have hcount : (reduceToLayered T k g).pairSatisfiedCount i j σ =
        ((reduceToLayered T k g).pairEdges i j).length := by
      rw [LayeredGraph.pairSatisfiedCount, List.countP_eq_length]
      intro e he
      rw [hpe, List.mem_map] at he
      rcases he with ⟨d, hd, rfl⟩
      simp only [decide_eq_true_eq]
      have hev : Even (2 * d.src) := even_two_mul d.src
      have hodd : ¬ Even (2 * d.dst + 1) := by
        intro h
        obtain ⟨t, ht⟩ := h
        omega
      simp only [σ, hev, ↓reduceIte, hodd, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
        Nat.add_sub_cancel]
      ext m <;> simp [liftConstraint, hsat d hd]
    have hpos : (0 : ℝ) < ((reduceToLayered T k g).pairEdges i j).length := by
      rw [List.isEmpty_iff] at hempty
      exact_mod_cast List.length_pos_iff.mpr hempty
    rw [hcount, div_self hpos.ne']

/-- Every `reduceToLayered T k g` coming from a no-instance with `δ < 1` has uniform positive
edge count across all layer pairs `i < j`. -/
theorem reduceToLayered_hasUniformPairs_of_no {T k : ℕ} {δ : ℝ}
    (g : Graph (LabelCoverLeft k → LabelCoverRight k))
    (hg : g ∈ (GapLabelCover (LabelCoverLeft k) (LabelCoverRight k) 1 δ).no) :
    (reduceToLayered T k g).HasUniformPairs := by
  rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hg
  have hne : g.edges ≠ [] := by
    intro hemp
    have : IsEmpty (Fin g.edges.length) := by rw [hemp]; exact Fin.isEmpty
    have h0 : (g.toGraph projectionEval).unsatVal = 0 :=
      (g.toGraph projectionEval).unsatVal_of_isEmpty
    linarith [hg.1, hg.2]
  refine ⟨g.edges.length, List.length_pos_iff.mpr hne, fun i j hij => ?_⟩
  rw [reduceToLayered_pairEdges T k g i j hij, List.length_map]

/-- Soundness preservation for `reduceToLayered`. -/
theorem reduceToLayered_no {T k : ℕ} (hT : 2 ≤ T) {δ : ℝ}
    (g : Graph (LabelCoverLeft k → LabelCoverRight k))
    (hg : g ∈ (GapLabelCover (LabelCoverLeft k) (LabelCoverRight k) 1 δ).no) :
    reduceToLayered T k g ∈ (GapLayeredLabelCover T hT (LabelCoverLeft k) 1 δ).no := by
  rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hg
  refine ⟨reduceToLayered_wellFormed T k g, hg.2, fun i j hij σ => ?_⟩
  have hne : g.edges ≠ [] := by
    intro hemp
    have : IsEmpty (Fin g.edges.length) := by rw [hemp]; exact Fin.isEmpty
    have h0 : (g.toGraph projectionEval).unsatVal = 0 :=
      (g.toGraph projectionEval).unsatVal_of_isEmpty
    linarith [hg.1, hg.2]
  have hpe := reduceToLayered_pairEdges T k g i j hij
  let τ : ℕ → LabelCoverLeft k × LabelCoverRight k :=
    fun w => (σ i (2 * w), fun m => (σ j (2 * w + 1) m).1)
  have hlen : ((reduceToLayered T k g).pairEdges i j).length = g.edges.length := by
    rw [hpe, List.length_map]
  have hnotEmpty : (reduceToLayered T k g).pairEdges i j ≠ [] := by
    intro hemp
    have := congrArg List.length hemp
    rw [hlen] at this
    exact hne (List.length_eq_zero_iff.mp this)
  let satBool : Fin g.edges.length → Bool :=
    fun idx => projectionEval (g.edges.get idx).constraint
      (τ (g.edges.get idx).src) (τ (g.edges.get idx).dst)
  have hsatBool_iff : ∀ idx, satBool idx = true ↔ (g.toGraph projectionEval).Satisfies τ idx :=
    fun _ => Iff.rfl
  have himp : ∀ idx : Fin g.edges.length,
      (liftConstraint (g.edges.get idx).constraint (σ i (2 * (g.edges.get idx).src)) =
        σ j (2 * (g.edges.get idx).dst + 1)) → satBool idx = true := by
    intro idx hsat
    rw [hsatBool_iff, satisfies_toGraph_projectionEval_iff]
    funext m
    exact congrArg (fun f : LabelCoverLeft k => (f m).1) hsat
  have hcount : (reduceToLayered T k g).pairSatisfiedCount i j σ ≤
      g.edges.length - ((g.toGraph projectionEval).unsatEdges τ).card := by
    rw [LayeredGraph.pairSatisfiedCount, hpe, List.countP_map]
    have hcard_compl : g.edges.length - ((g.toGraph projectionEval).unsatEdges τ).card =
        (Finset.univ.filter fun idx : Fin g.edges.length => satBool idx = true).card := by
      have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun idx : Fin g.edges.length => satBool idx = true)
      have hcard_univ : (Finset.univ : Finset (Fin g.edges.length)).card = g.edges.length :=
        Finset.card_fin _
      have hunsat : ((g.toGraph projectionEval).unsatEdges τ).card =
          (Finset.univ.filter fun idx : Fin g.edges.length => ¬ satBool idx = true).card := by
        congr 1
        ext idx
        simp [ConstraintGraph.mem_unsatEdges, hsatBool_iff]
      omega
    rw [hcard_compl]
    have hmap_fin : g.edges = (List.finRange g.edges.length).map g.edges.get := by
      apply List.ext_getElem
      · simp
      · intro n hn₁ hn₂
        simp
    conv_lhs => rw [hmap_fin, List.countP_map]
    have hle_countP :
        (List.finRange g.edges.length).countP (fun idx =>
          decide (liftConstraint (g.edges.get idx).constraint (σ i (2 * (g.edges.get idx).src)) =
            σ j (2 * (g.edges.get idx).dst + 1))) ≤
        (List.finRange g.edges.length).countP satBool := by
      have hsub : ∀ l : List (Fin g.edges.length),
          ∀ (p q : Fin g.edges.length → Bool), (∀ x, p x = true → q x = true) →
            l.countP p ≤ l.countP q := by
        intro l p q hpq
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.countP_cons]
          cases hx : p x
          · simp; omega
          · simp [hpq x hx]; omega
      exact hsub (List.finRange g.edges.length) _ _ (fun idx hx =>
        himp idx (of_decide_eq_true hx))
    refine hle_countP.trans_eq ?_
    have hnodup : (List.finRange g.edges.length).Nodup := List.nodup_finRange _
    rw [List.countP_eq_length_filter]
    have htoFinset : ((List.finRange g.edges.length).filter satBool).toFinset =
        Finset.univ.filter fun idx : Fin g.edges.length => satBool idx = true := by
      ext idx
      simp
    rw [← htoFinset, List.toFinset_card_of_nodup (hnodup.filter _)]
  have hpos : (0 : ℝ) < g.edges.length := by
    exact_mod_cast List.length_pos_iff.mpr hne
  have hnotEmptyBool : ((reduceToLayered T k g).pairEdges i j).isEmpty = false := by
    simp [hnotEmpty]
  have hfrac : (reduceToLayered T k g).pairSatVal i j σ ≤
      1 - (g.toGraph projectionEval).unsatFrac τ := by
    simp only [LayeredGraph.pairSatVal, hnotEmptyBool, Bool.false_eq_true, ↓reduceIte, hlen]
    have hle_card : ((g.toGraph projectionEval).unsatEdges τ).card ≤ g.edges.length := by
      simpa using (g.toGraph projectionEval).card_unsatEdges_le τ
    have hsub_le : ((g.edges.length - ((g.toGraph projectionEval).unsatEdges τ).card : ℕ) : ℝ) =
        (g.edges.length : ℝ) - ((g.toGraph projectionEval).unsatEdges τ).card := by
      rw [Nat.cast_sub hle_card]
    have hle_real : ((reduceToLayered T k g).pairSatisfiedCount i j σ : ℝ) ≤
        (g.edges.length : ℝ) - ((g.toGraph projectionEval).unsatEdges τ).card := by
      rw [← hsub_le]
      exact_mod_cast hcount
    rw [ConstraintGraph.unsatFrac, Fintype.card_fin]
    have hdiv : ((g.edges.length : ℝ) - ((g.toGraph projectionEval).unsatEdges τ).card) /
        (g.edges.length : ℝ) =
        1 - (((g.toGraph projectionEval).unsatEdges τ).card : ℝ) / g.edges.length := by
      field_simp [hpos.ne']
    rw [← hdiv]
    gcongr
  have hval : 1 - (g.toGraph projectionEval).unsatFrac τ ≤
      1 - (g.toGraph projectionEval).unsatVal := by
    linarith [(g.toGraph projectionEval).unsatVal_le τ]
  exact hfrac.trans (hval.trans hg.1)

private theorem poly_congr {α β : Type*} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ a, f a = g a) :
    ComputableInPolyTime g encA encB := by
  rwa [show g = f from funext fun a => (h a).symm]

private theorem max_le_edgeEncoding {C : Type} (enc : C ↪ List Bool) (e : Edge C) :
    e.src ≤ (Edge.encoding enc e).length ∧ e.dst ≤ (Edge.encoding enc e).length := by
  change e.src ≤ (encPair encUnary (encPair encUnary enc) (e.src, e.dst, e.constraint)).length ∧
    e.dst ≤ (encPair encUnary (encPair encUnary enc) (e.src, e.dst, e.constraint)).length
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  constructor <;> omega

private theorem foldl_max_le_bound {C : Type}
    (l : List (Edge C)) (init : ℕ) (B : ℕ)
    (hinit : init ≤ B) (hedges : ∀ e ∈ l, max e.src e.dst + 1 ≤ B) :
    l.foldl (fun m d => max m (max d.src d.dst + 1)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a as ih =>
    apply ih
    · exact max_le hinit (hedges a (List.mem_cons_self ..))
    · intro e he
      exact hedges e (List.mem_cons_of_mem _ he)

private theorem isPolyTime_reduceToLayered (T k : ℕ) :
    ComputableInPolyTime (reduceToLayered T k)
      (Graph.encoding (encPi (encLabelCoverRight k)))
      (LayeredGraph.encoding T (encLabelCoverLeft k)) := by
  let encEdge : Edge (LabelCoverLeft k → LabelCoverRight k) ↪ List Bool :=
    Edge.encoding (encPi (encLabelCoverRight k))
  let encG : Graph (LabelCoverLeft k → LabelCoverRight k) ↪ List Bool :=
    Graph.encoding (encPi (encLabelCoverRight k))
  let encLEdge : Fin T × Fin T × Edge (LabelCoverLeft k → LabelCoverLeft k) ↪ List Bool :=
    encPair (encFinEnum (Fin T))
      (encPair (encFinEnum (Fin T)) (Edge.encoding (encPi (encLabelCoverLeft k))))
  have hmaxStep : ComputableInPolyTime
      (fun p : ℕ × Edge (LabelCoverLeft k → LabelCoverRight k) =>
        max p.1 (max p.2.src p.2.dst + 1))
      (encPair encUnary encEdge) encUnary := by
    have hp1 : ComputableInPolyTime (fun p : ℕ × Edge (LabelCoverLeft k → LabelCoverRight k) =>
        p.1) (encPair encUnary encEdge) encUnary := .fst _ _
    have hp2 : ComputableInPolyTime (fun p : ℕ × Edge (LabelCoverLeft k → LabelCoverRight k) =>
        p.2) (encPair encUnary encEdge) encEdge := .snd _ _
    have hsrc : ComputableInPolyTime
        (fun p : ℕ × Edge (LabelCoverLeft k → LabelCoverRight k) => p.2.src)
        (encPair encUnary encEdge) encUnary := Edge.isPolyTime_src hp2
    have hdst : ComputableInPolyTime
        (fun p : ℕ × Edge (LabelCoverLeft k → LabelCoverRight k) => p.2.dst)
        (encPair encUnary encEdge) encUnary := Edge.isPolyTime_dst hp2
    have hinner := ComputableInPolyTime.unary_max.comp (hsrc.prod hdst)
    have hplus1 := ComputableInPolyTime.unary_add' hinner (.const 1)
    exact poly_congr (ComputableInPolyTime.unary_max.comp (hp1.prod hplus1)) fun _ => rfl
  have hB : PolyBounded (fun g : Graph (LabelCoverLeft k → LabelCoverRight k) =>
      (encG g).length) (fun g => g.vertices + (encList encEdge g.edges).length + 1) := by
    refine PolyBounded.of_forall_le 1 1 fun g => ?_
    have hlen : (encG g).length =
        2 * g.vertices + 1 + (encList encEdge g.edges).length := by
      change (encPair encUnary (encList encEdge) (g.vertices, g.edges)).length =
        2 * g.vertices + 1 + (encList encEdge g.edges).length
      simp
    simp only [one_mul, pow_one]
    omega
  have hmaxEnd : ComputableInPolyTime
      (fun g : Graph (LabelCoverLeft k → LabelCoverRight k) =>
        g.edges.foldl (fun m d => max m (max d.src d.dst + 1)) g.vertices)
      encG encUnary := by
    refine ComputableInPolyTime.foldl' (Graph.isPolyTime_edges .id')
      (Graph.isPolyTime_vertices .id') hmaxStep hB fun g i hi => ?_
    simp only [encUnary_apply, List.length_replicate]
    refine foldl_max_le_bound (g.edges.take i) g.vertices
      (g.vertices + (encList encEdge g.edges).length + 1) (by omega) fun e he => ?_
    have he' : e ∈ g.edges := List.mem_of_mem_take he
    have hmemLen : (encEdge e).length ≤ (encList encEdge g.edges).length :=
      (inferInstance : SizedListEncoding encEdge (encList encEdge)).length_elem_le g.edges e he'
    have hbd := max_le_edgeEncoding (encPi (encLabelCoverRight k)) e
    change e.src ≤ (encEdge e).length ∧ e.dst ≤ (encEdge e).length at hbd
    omega
  have hverts : ComputableInPolyTime
      (fun g : Graph (LabelCoverLeft k → LabelCoverRight k) => (reduceToLayered T k g).vertices)
      encG encUnary :=
    poly_congr (ComputableInPolyTime.unary_add' hmaxEnd hmaxEnd) fun g => by
      dsimp [reduceToLayered]; omega
  let layerPairs : List (Fin T × Fin T) := (List.finRange T).flatMap fun i =>
    ((List.finRange T).filter fun j => decide (i < j)).map fun j => (i, j)
  have hedges : ComputableInPolyTime
      (fun g : Graph (LabelCoverLeft k → LabelCoverRight k) => (reduceToLayered T k g).edges)
      encG (encList encLEdge) := by
    refine ComputableInPolyTime.flatMapConst layerPairs fun ij _ => ?_
    have hmap : ComputableInPolyTime
        (fun p : Graph (LabelCoverLeft k → LabelCoverRight k) ×
            Edge (LabelCoverLeft k → LabelCoverRight k) =>
          (ij.1, ij.2,
            (⟨2 * p.2.src, 2 * p.2.dst + 1, liftConstraint p.2.constraint⟩ :
              Edge (LabelCoverLeft k → LabelCoverLeft k))))
        (encPair encG encEdge) encLEdge := by
      have hp2 : ComputableInPolyTime
          (fun p : Graph (LabelCoverLeft k → LabelCoverRight k) ×
              Edge (LabelCoverLeft k → LabelCoverRight k) => p.2)
          (encPair encG encEdge) encEdge := .snd _ _
      have hsrc2 := ComputableInPolyTime.unary_add'
        (Edge.isPolyTime_src hp2) (Edge.isPolyTime_src hp2)
      have hdst2 := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (Edge.isPolyTime_dst hp2) (Edge.isPolyTime_dst hp2))
        (.const 1)
      have hlift : ComputableInPolyTime
          (fun p : Graph (LabelCoverLeft k → LabelCoverRight k) ×
              Edge (LabelCoverLeft k → LabelCoverRight k) => liftConstraint p.2.constraint)
          (encPair encG encEdge) (encPi (encLabelCoverLeft k)) :=
        (ComputableInPolyTime.of_finite (liftConstraint (k := k))).comp
          (Edge.isPolyTime_constraint hp2)
      have hedgeMk := Edge.isPolyTime_mk hsrc2 hdst2 hlift
      exact poly_congr ((ComputableInPolyTime.const ij.1).prod
        ((ComputableInPolyTime.const ij.2).prod hedgeMk)) fun p => by
          ext <;> simp <;> omega
    exact ComputableInPolyTime.mapWithInput (Graph.isPolyTime_edges .id') hmap
  exact poly_congr (LayeredGraph.isPolyTime_mk hverts hedges) fun g => by
    cases reduceToLayered T k g; rfl

/-- NP-hardness of `GapLayeredLabelCover`: for every constant `T ≥ 2` and every soundness
`δ ∈ (0, 1)`, there is an alphabet parameter `k > 0` such that `T`-Layered Label Cover with
completeness `1` and soundness `δ` is NP-hard. -/
theorem GapLayeredLabelCover_npHard {T : ℕ} (hT : 2 ≤ T) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ k : ℕ, 0 < k ∧ PromiseProblem.NPHard
      (LayeredGraph.encoding T (encLabelCoverLeft k))
      (GapLayeredLabelCover T hT (LabelCoverLeft k) 1 δ) := by
  obtain ⟨k, hk, hLC⟩ := LabelCover_npHard hδ hδ1
  refine ⟨k, hk, hLC.trans ?_⟩
  exact ⟨reduceToLayered T k, isPolyTime_reduceToLayered T k,
    fun g hg => reduceToLayered_yes hT g hg,
    fun g hg => reduceToLayered_no hT g hg⟩

/-- Variant of `GapLayeredLabelCover` restricted to instances whose layer pairs `(i, j)` with
`i < j` all have the same positive edge count. -/
noncomputable def GapUniformLayeredLabelCover (T : ℕ) (hT : 2 ≤ T)
    (α : Type) [DecidableEq α] (c s : ℝ) : PromiseProblem (LayeredGraph T α) :=
  (GapLayeredLabelCover T hT α c s).restrict {H | H.HasUniformPairs}

private def defaultLeft (k : ℕ) : LabelCoverLeft k :=
  fun _ => ((false, fun _ => false), (false, fun _ => false))

private def uniformDummyLayered (T k : ℕ) : LayeredGraph T (LabelCoverLeft k) :=
  let layerPairs := (List.finRange T).flatMap fun i =>
    ((List.finRange T).filter fun j => decide (i < j)).map fun j => (i, j)
  ⟨1, layerPairs.flatMap fun ij => [(ij.1, ij.2, ⟨0, 0, fun _ => defaultLeft k⟩)]⟩

private def reduceToUniformLayered (T k : ℕ)
    (g : Graph (LabelCoverLeft k → LabelCoverRight k)) : LayeredGraph T (LabelCoverLeft k) :=
  if g.edges.isEmpty then uniformDummyLayered T k else reduceToLayered T k g

/-- `GapUniformLayeredLabelCover` with completeness `1` and soundness `δ ∈ (0, 1)` is NP-hard
for every `T ≥ 2`. -/
theorem GapUniformLayeredLabelCover_npHard {T : ℕ} (hT : 2 ≤ T) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ k : ℕ, 0 < k ∧ PromiseProblem.NPHard
      (LayeredGraph.encoding T (encLabelCoverLeft k))
      (GapUniformLayeredLabelCover T hT (LabelCoverLeft k) 1 δ) := by
  obtain ⟨k, hk, hLC⟩ := LabelCover_npHard hδ hδ1
  refine ⟨k, hk, hLC.trans ⟨reduceToUniformLayered T k, ?_, fun g hg => ?_, fun g hg => ?_⟩⟩
  · have hcond : ComputableInPolyTime
        (fun g : Graph (LabelCoverLeft k → LabelCoverRight k) => g.edges.isEmpty)
        (Graph.encoding (encPi (encLabelCoverRight k))) encBool :=
      (ComputableInPolyTime.listIsEmpty' _).comp (Graph.isPolyTime_edges .id')
    exact ComputableInPolyTime.ite' hcond (.const (uniformDummyLayered T k))
      (isPolyTime_reduceToLayered T k)
  · by_cases hemp : g.edges.isEmpty = true
    · have hpair : ∀ i j : Fin T, i < j →
          (uniformDummyLayered T k).pairEdges i j = [⟨0, 0, fun _ => defaultLeft k⟩] := by
        intro i j hij
        let pairs := (List.finRange T).flatMap fun a =>
          ((List.finRange T).filter fun b => decide (a < b)).map fun b => (a, b)
        have hmem : (i, j) ∈ pairs := List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij⟩,
            rfl⟩⟩
        have h := pairEdges_map_fst_snd pairs (nodup_layerPairs T) i j hmem
          [⟨0, 0, fun _ => defaultLeft k⟩]
        change ((uniformDummyLayered T k).edges.filter fun e => decide (e.1 = i ∧ e.2.1 = j)).map
          (fun e => e.2.2) = _
        dsimp only [uniformDummyLayered]
        have hmap :
            (pairs.flatMap fun ij => [(ij.1, ij.2, ⟨0, 0, fun _ => defaultLeft k⟩)]) =
            (pairs.flatMap fun ij =>
              ([⟨0, 0, fun _ => defaultLeft k⟩] :
                List (Edge (LabelCoverLeft k → LabelCoverLeft k))).map
                fun e => (ij.1, ij.2, e)) := by
          simp
        rw [hmap]
        exact h
      simp only [reduceToUniformLayered, hemp, ↓reduceIte]
      refine ⟨⟨fun e he => ?_, ⟨fun _ _ => defaultLeft k, fun i j hij => ?_⟩⟩,
        ⟨1, Nat.one_pos, fun i j hij => by simp [hpair i j hij]⟩⟩
      · simp only [uniformDummyLayered, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_finRange, decide_eq_true_eq, List.mem_singleton] at he
        rcases he with ⟨⟨a, b⟩, ⟨_, -, _, ⟨-, hab⟩, hp⟩, rfl⟩
        cases hp
        exact ⟨hab, Nat.one_pos, Nat.one_pos⟩
      · simp [LayeredGraph.pairSatVal, LayeredGraph.pairSatisfiedCount, hpair i j hij]
    · have hg_ne : g.edges ≠ [] := fun h => hemp (List.isEmpty_iff.mpr h)
      have hemp' : g.edges.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [reduceToUniformLayered, hemp', Bool.false_eq_true, ↓reduceIte]
      refine ⟨reduceToLayered_yes hT g hg, g.edges.length, List.length_pos_iff.mpr hg_ne,
        fun i j hij => ?_⟩
      rw [reduceToLayered_pairEdges T k g i j hij, List.length_map]
  · have hg' := hg
    rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hg'
    have hg_ne : g.edges ≠ [] := by
      intro hemp
      have : IsEmpty (Fin g.edges.length) := by rw [hemp]; exact Fin.isEmpty
      have h0 : (g.toGraph projectionEval).unsatVal = 0 :=
        (g.toGraph projectionEval).unsatVal_of_isEmpty
      linarith [hg'.1, hg'.2]
    have hemp : g.edges.isEmpty = false := Bool.eq_false_iff.mpr (mt List.isEmpty_iff.mp hg_ne)
    simp only [reduceToUniformLayered, hemp, Bool.false_eq_true, ↓reduceIte]
    exact ⟨reduceToLayered_no hT g hg, reduceToLayered_hasUniformPairs_of_no g hg⟩

end CslibFrontier.Computability.PCP.Approximation.LabelCover
