/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.PCP.Approximation.LabelCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.PCP.Approximation.LabelCover.Incidence
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.Repetition
import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
import CslibFrontier.Computability.PCP.Approximation.MaxCSP
import CslibFrontier.Computability.PCP.Encoded.Count
import CslibFrontier.Computability.PCP.Encoded.Deloop
import CslibFrontier.Computability.PCP.Encoded.Size
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Label Cover with Arbitrarily Small Smoothness and Soundness

This module proves the NP-hardness of **Smooth Label Cover** with perfect completeness, arbitrarily
small smoothness parameter `η > 0`, and arbitrarily small soundness parameter `δ > 0`, directly
from `Cslib.Complexity.GapTwoCSP_npHard`, `Cslib.PCP.Encoded.LabelCoverIncidence`, and
`Cslib.PCP.Encoded.LabelCoverRepetition`.

The reduction composes four polynomial-time steps:
1. Loop removal (`Graph.deloop`) makes the binary CSP instance loopless without changing its value.
2. Left-2-regular incidence (`regReduce`) converts a loopless binary CSP into a Label Cover
   instance without parallel edges in which every active left vertex has degree exactly `2`,
   losing at most a factor of `2` in unsatisfied value.
3. `T`-tuple drop-1 smoothing (`smoothDropOne`) maps a left-2-regular Label Cover instance into a
   well-formed, parallel-edge-free Label Cover instance with smoothness `≤ 1 / T`, perfect
   completeness, and zero loss in unsatisfied value.
4. `k`-fold parallel repetition (`LabelCoverRepetition.pow k`) preserves smoothness `≤ 1 / T` and
   well-formedness while driving soundness below any `δ > 0`.

## Main definitions

* `IsSmooth`: smoothness condition for a Label Cover instance `g : Graph (β → γ)`.
* `SmoothGapLabelCover`: the gap promise problem for well-formed `η`-smooth Label Cover.

## Main results

* `isSmooth_pow`: parallel repetition preserves `IsSmooth η`.
* `exists_smoothLabelCover_npHard`: for all `η > 0` and `0 < δ < 1`, there exist finite alphabets
  `Fin L` and `Fin R` such that `SmoothGapLabelCover (Fin L) (Fin R) η 1 δ` is NP-hard.-/

public section

namespace CslibFrontier.Computability.PCP.Approximation.LabelCover

open Cslib Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

/-! ### Smooth Label Cover definition -/

/-- A Label Cover instance `g : Graph (β → γ)` is **`η`-smooth** if for every left vertex `u` and
every pair of distinct left labels `a ≠ b`, at most an `η`-fraction of the edges incident to `u`
project `a` and `b` to the same right label. -/
@[expose] def IsSmooth {β γ : Type} [DecidableEq γ] (η : ℝ) (g : Graph (β → γ)) : Prop :=
  ∀ u : ℕ, ∀ a b : β, a ≠ b →
    ((g.edges.filter fun d => decide (d.src = u ∧ d.constraint a = d.constraint b)).length : ℝ) ≤
      η * ((g.edges.filter fun d => decide (d.src = u)).length : ℝ)

/-- The gap promise problem of **Smooth Label Cover** with left alphabet `β`, right alphabet `γ`,
smoothness `η`, completeness `c`, and soundness `s`, restricted to well-formed `η`-smooth
instances. -/
@[expose] noncomputable def SmoothGapLabelCover (β γ : Type) [DecidableEq γ]
    (η c s : ℝ) : PromiseProblem (Graph (β → γ)) :=
  (GapLabelCover β γ c s).restrict {g | g.WellFormed ∧ IsSmooth η g}

theorem mem_smoothGapLabelCover_yes_iff {β γ : Type} [DecidableEq γ] {η c s : ℝ}
    {g : Graph (β → γ)} : g ∈ (SmoothGapLabelCover β γ η c s).yes ↔
      g ∈ (GapLabelCover β γ c s).yes ∧ g.WellFormed ∧ IsSmooth η g := Iff.rfl

theorem mem_smoothGapLabelCover_no_iff {β γ : Type} [DecidableEq γ] {η c s : ℝ}
    {g : Graph (β → γ)} : g ∈ (SmoothGapLabelCover β γ η c s).no ↔
      g ∈ (GapLabelCover β γ c s).no ∧ g.WellFormed ∧ IsSmooth η g := Iff.rfl

/-! ### Left-2-regular incidence reduction -/

section Helpers

private theorem list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    omega

private theorem list_filter_and_length_le {α : Type*} (l : List α) (p q : α → Bool) :
    (l.filter fun x => p x && q x).length ≤ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> cases q x <;> simp <;> omega

private theorem list_sum_map_ite_eq {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    {x₀ : α} (hx : x₀ ∈ l) (c : ℕ) : (l.map fun x => if x = x₀ then c else 0).sum = c := by
  induction l with
  | nil => simp at hx
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hxs
    · have h0 : (xs.map fun y => if y = x₀ then c else 0).sum = 0 := by
        rw [List.sum_eq_zero_iff]; intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        simp [show y ≠ x₀ from fun h => hnd.1 (h ▸ hy)]
      simp [h0]
    · simp [show x ≠ x₀ from fun h => hnd.1 (h ▸ hxs), ih hnd.2 hxs]

private theorem list_sum_map_ite_const {α : Type*} (l : List α) (p : α → Prop)
    [DecidablePred p] (c : ℕ) :
    (l.map fun x => if p x then c else 0).sum = (l.filter fun x => decide (p x)).length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hx : p x
    · simp only [hx, ↓reduceIte, decide_true, List.length_cons, ih]; ring
    · simp [hx, ih]

/-- Left-2-regular contradictory Label Cover instance with `NoParallelEdges` and
`unsatVal = 1 / 2`. -/
private def regContradiction {α : Type} (a b : α) : Graph (α × α → α) :=
  ⟨2, [⟨0, 0, fun _ => a⟩, ⟨0, 1, fun _ => a⟩, ⟨1, 0, fun _ => b⟩, ⟨1, 1, fun _ => b⟩]⟩

private theorem noParallelEdges_regContradiction {α : Type} (a b : α) :
    (regContradiction a b).NoParallelEdges := by
  simp [regContradiction, Graph.NoParallelEdges]

private theorem unsatVal_regContradiction {α : Type} [DecidableEq α] (a b : α) (hab : a ≠ b) :
    ((regContradiction a b).toGraph projectionEval).unsatVal = 1 / 2 := by
  let : Nonempty α := ⟨a⟩
  have hcount (τ : ℕ → (α × α) × α) :
      2 ≤ (regContradiction a b).edges.countP
        (fun d => !projectionEval d.constraint (τ d.src) (τ d.dst)) := by
    have hpair : ∀ v : α, (if a = v then 0 else 1) + (if b = v then 0 else 1) ≥ 1 := fun v => by
      by_cases ha : a = v <;> by_cases hb : b = v
      · exact absurd (ha.trans hb.symm) hab
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    have h0 := hpair (τ 0).2
    have h1 := hpair (τ 1).2
    have heval : (regContradiction a b).edges.countP
        (fun d => !projectionEval d.constraint (τ d.src) (τ d.dst)) =
        (if a = (τ 0).2 then 0 else 1) + (if a = (τ 1).2 then 0 else 1) +
        (if b = (τ 0).2 then 0 else 1) + (if b = (τ 1).2 then 0 else 1) := by
      simp only [regContradiction, List.countP_cons, List.countP_nil, projectionEval]
      have hterm : ∀ x y : α, (if (!decide (x = y)) = true then 1 else 0) =
          if x = y then 0 else 1 := fun x y => by by_cases h : x = y <;> simp [h]
      simp only [hterm]
      omega
    omega
  refine le_antisymm ?_ ((ConstraintGraph.le_unsatVal_iff _).2 fun τ => ?_)
  · have h := ((regContradiction a b).toGraph projectionEval).unsatVal_le fun _ => ((a, a), a)
    rw [Graph.unsatFrac_toGraph] at h
    have h4 : ((regContradiction a b).edges.length : ℝ) = 4 := by simp [regContradiction]
    have hc : ((regContradiction a b).edges.countP
        (fun d => !projectionEval d.constraint ((a, a), a) ((a, a), a)) : ℝ) = 2 := by
      simp [regContradiction, projectionEval, hab.symm]
    rw [h4, hc] at h
    linarith
  · have hlen : ((regContradiction a b).edges.length : ℝ) = 4 := by simp [regContradiction]
    rw [Graph.unsatFrac_toGraph, hlen]
    have hc : (2 : ℝ) ≤ ((regContradiction a b).edges.countP
        (fun d => !projectionEval d.constraint (τ d.src) (τ d.dst)) : ℝ) := by
      exact_mod_cast hcount τ
    linarith

/-- Left-2-regular incidence reduction from a binary CSP to Label Cover. -/
private def regReduce {α : Type} (pairs : List (α × α)) (a b : α)
    (g : Graph (α → α → Bool)) : Graph (α × α → α) :=
  if g.edges.any (fun d => !(pairs.any fun p => d.constraint p.1 p.2)) then
    regContradiction a b
  else LabelCoverIncidence.incidence pairs (a, a) g

/-- Number of active left vertices in `regReduce pairs a b g`. -/
private def regLeftCount {α : Type} (pairs : List (α × α))
    (g : Graph (α → α → Bool)) : ℕ :=
  if g.edges.any (fun d => !(pairs.any fun p => d.constraint p.1 p.2)) then
    2
  else g.edges.length

private theorem noParallelEdges_regReduce {α : Type} (pairs : List (α × α)) (a b : α)
    {g : Graph (α → α → Bool)} (hg : g.IsLoopless) :
    (regReduce pairs a b g).NoParallelEdges := by
  unfold regReduce
  split
  · exact noParallelEdges_regContradiction a b
  · exact LabelCoverIncidence.noParallelEdges_incidence pairs (a, a) hg

private theorem regReduce_src_lt {α : Type} (pairs : List (α × α)) (a b : α)
    (g : Graph (α → α → Bool)) {d : Edge (α × α → α)}
    (hd : d ∈ (regReduce pairs a b g).edges) :
    d.src < regLeftCount pairs g := by
  unfold regReduce at hd
  unfold regLeftCount
  split_ifs at hd ⊢
  · simp only [regContradiction, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp
  · simp only [LabelCoverIncidence.incidence, List.mem_flatMap] at hd
    obtain ⟨⟨e, i⟩, hi, hde⟩ := hd
    have hilt : i < g.edges.length := by
      have := List.mk_mem_zipIdx_iff_getElem?.mp hi
      exact (List.getElem?_eq_some_iff.mp this).1
    simp only [LabelCoverIncidence.block, List.mem_cons, List.not_mem_nil, or_false] at hde
    rcases hde with rfl | rfl <;> exact hilt

private theorem regReduce_left_deg {α : Type} (pairs : List (α × α)) (a b : α)
    (g : Graph (α → α → Bool)) {u : ℕ} (hu : u < regLeftCount pairs g) :
    ((regReduce pairs a b g).edges.filter fun d => decide (d.src = u)).length = 2 := by
  unfold regReduce
  unfold regLeftCount at hu
  split_ifs at hu ⊢
  · interval_cases u <;> simp [regContradiction]
  · simp only [LabelCoverIncidence.incidence, List.filter_flatMap, List.length_flatMap]
    have hmap : ((g.edges.zipIdx).map fun p =>
        ((LabelCoverIncidence.block pairs (a, a) p.1 p.2).filter
          fun d => decide (d.src = u)).length) =
        (g.edges.zipIdx).map fun p => if p.2 = u then 2 else 0 := by
      refine List.map_congr_left fun ⟨e, i⟩ _ => ?_
      by_cases hiu : i = u <;> simp [LabelCoverIncidence.block, hiu]
    rw [hmap]
    have h2 : ((g.edges.zipIdx).map fun p => if p.2 = u then 2 else 0) =
        (List.range g.edges.length).map fun i => if i = u then 2 else 0 := by
      have hzip : (g.edges.zipIdx).map Prod.snd = List.range g.edges.length := by
        simp [List.range_eq_range']
      rw [← hzip, List.map_map]; rfl
    rw [h2]
    exact list_sum_map_ite_eq (List.range g.edges.length) List.nodup_range (List.mem_range.mpr hu) 2

private theorem satisfiable_regReduce {α : Type} [DecidableEq α] (pairs : List (α × α))
    (hpairs : ∀ p, p ∈ pairs) (a b : α) {g : Graph (α → α → Bool)}
    (hg : (g.toGraph id).Satisfiable) :
    ((regReduce pairs a b g).toGraph projectionEval).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hg
  have hnone : g.edges.any (fun d => !(pairs.any fun p => d.constraint p.1 p.2)) = false :=
    List.any_eq_false.mpr fun d hd => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      have hany : (pairs.any fun p => g.edges[i].constraint p.1 p.2) = true :=
        List.any_eq_true.mpr ⟨(σ g.edges[i].src, σ g.edges[i].dst), hpairs _, hσ ⟨i, hi⟩⟩
      simp [hany]
  have hreg : regReduce pairs a b g = LabelCoverIncidence.incidence pairs (a, a) g := by
    dsimp only [regReduce]
    simp [hnone]
  rw [hreg]
  exact LabelCoverIncidence.satisfiable_incidence pairs (a, a) ⟨σ, hσ⟩

private theorem half_unsatVal_le_regReduce {α : Type} [DecidableEq α] (pairs : List (α × α))
    (a b : α) (hab : a ≠ b) (g : Graph (α → α → Bool)) :
    (g.toGraph id).unsatVal / 2 ≤ ((regReduce pairs a b g).toGraph projectionEval).unsatVal := by
  by_cases hnone : g.edges.any (fun d => !(pairs.any fun p => d.constraint p.1 p.2)) = true
  · have hreg : regReduce pairs a b g = regContradiction a b := by
      dsimp only [regReduce]; simp [hnone]
    rw [hreg, unsatVal_regContradiction a b hab]
    let : Nonempty α := ⟨a⟩
    exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).2
      (g.toGraph id).unsatVal_le_one
  · have hreg : regReduce pairs a b g = LabelCoverIncidence.incidence pairs (a, a) g := by
      dsimp only [regReduce]; simp [hnone]
    rw [hreg]
    exact LabelCoverIncidence.half_unsatVal_le_incidence pairs (a, a) g fun d hd => by
      simpa using List.any_eq_false.mp (Bool.eq_false_iff.mpr hnone) d hd

/-! ### `T`-tuple drop-1 smoothing construction -/

/-- Monotonicity of Cantor pairing `Nat.pair`. -/
private theorem pair_le_pair {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    Nat.pair a₁ b₁ ≤ Nat.pair a₂ b₂ := by
  unfold Nat.pair
  split_ifs with h1 h2 h2
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- Upper bound `maxEnd g` strictly exceeding all `src` and `dst` of `g.edges`. -/
private def maxEnd {C : Type} (g : Graph C) : ℕ :=
  g.edges.foldl (fun acc d => max acc (max d.src d.dst + 1)) 0

private theorem lt_maxEnd_of_mem {C : Type} {g : Graph C} {d : Edge C} (hd : d ∈ g.edges) :
    d.src < maxEnd g ∧ d.dst < maxEnd g := by
  have hfold : ∀ (l : List (Edge C)) (init : ℕ),
      init ≤ l.foldl (fun acc e => max acc (max e.src e.dst + 1)) init ∧
      ∀ e ∈ l, e.src < l.foldl (fun acc e => max acc (max e.src e.dst + 1)) init ∧
        e.dst < l.foldl (fun acc e => max acc (max e.src e.dst + 1)) init := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      obtain ⟨hle, hmem⟩ := ih (max init (max x.src x.dst + 1))
      refine ⟨(le_max_left _ _).trans hle, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | hxs
      · have hx : max e.src e.dst + 1 ≤
            xs.foldl (fun acc e => max acc (max e.src e.dst + 1))
              (max init (max e.src e.dst + 1)) :=
          (le_max_right _ _).trans hle
        dsimp only [List.foldl]
        constructor <;> omega
      · exact hmem e hxs
  exact (hfold g.edges 0).2 d hd

/-- One edge of the `(T' + 1)`-tuple drop-1 smoothing graph. -/
private def smoothEdge {β γ : Type} {T' : ℕ} (j : Fin (T' + 1)) (u_rest : Fin T' → ℕ)
    (d : Edge (β → γ)) : Edge ((Fin (T' + 1) → β) → (Fin T' → β) × γ) :=
  { src := LabelCoverRepetition.tupleCode (T' + 1) (j.insertNth d.src u_rest)
    dst := Nat.pair j.1 (Nat.pair (LabelCoverRepetition.tupleCode T' u_rest) d.dst)
    constraint := fun a => (a ∘ j.succAbove, d.constraint (a j)) }

/-- The `(T' + 1)`-tuple drop-1 smoothing of a Label Cover instance `H` with left vertices `< m`. -/
private def smoothDropOne {β γ : Type} (T' : ℕ) (m : ℕ) (H : Graph (β → γ)) :
    Graph ((Fin (T' + 1) → β) → (Fin T' → β) × γ) :=
  let M := maxEnd H
  let vBound :=
    max (LabelCoverRepetition.tupleCode (T' + 1) fun _ => m + M)
      (Nat.pair T' (Nat.pair (LabelCoverRepetition.tupleCode T' fun _ => m) M)) + 1
  { vertices := vBound
    edges := (List.finRange (T' + 1)).flatMap fun j =>
      (LabelCoverRepetition.tuples T' (List.range m)).flatMap fun u_rest =>
        H.edges.map (smoothEdge j u_rest) }

private theorem wellFormed_smoothDropOne {β γ : Type} (T' m : ℕ) (H : Graph (β → γ)) :
    (smoothDropOne T' m H).WellFormed := by
  intro e he
  simp only [smoothDropOne, List.mem_flatMap, List.mem_map] at he
  obtain ⟨j, _, u_rest, hu_rest, d, hd, rfl⟩ := he
  have hurest : ∀ i, u_rest i < m := fun i =>
    List.mem_range.mp ((LabelCoverRepetition.mem_tuples.mp hu_rest) i)
  have hdend := lt_maxEnd_of_mem hd
  constructor
  · have hsrc : LabelCoverRepetition.tupleCode (T' + 1) (j.insertNth d.src u_rest) ≤
        LabelCoverRepetition.tupleCode (T' + 1) (fun _ => m + maxEnd H) := by
      refine LabelCoverRepetition.tupleCode_mono (T' + 1) fun i => ?_
      by_cases hij : i = j
      · subst hij; simp only [Fin.insertNth_apply_same]; omega
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
        simp only [Fin.insertNth_apply_succAbove]; have := hurest r; omega
    simp only [smoothDropOne, smoothEdge]
    omega
  · have hcode : LabelCoverRepetition.tupleCode T' u_rest ≤
        LabelCoverRepetition.tupleCode T' (fun _ => m) :=
      LabelCoverRepetition.tupleCode_mono T' fun i => (hurest i).le
    have hjle : j.1 ≤ T' := Nat.lt_succ_iff.mp j.2
    have hpair : Nat.pair j.1 (Nat.pair (LabelCoverRepetition.tupleCode T' u_rest) d.dst) ≤
        Nat.pair T' (Nat.pair (LabelCoverRepetition.tupleCode T' fun _ => m) (maxEnd H)) :=
      pair_le_pair hjle (pair_le_pair hcode hdend.2.le)
    simp only [smoothDropOne, smoothEdge]
    omega

private theorem nodup_tuples {α : Type*} {l : List α} (hl : l.Nodup) (k : ℕ) :
    (LabelCoverRepetition.tuples k l).Nodup := by
  induction k with
  | zero =>
    simp [LabelCoverRepetition.tuples]
  | succ k ih =>
    simp only [LabelCoverRepetition.tuples]
    rw [List.nodup_flatMap]
    refine ⟨fun x _ => ih.map fun f g h => ?_, ?_⟩
    · funext i
      have := congrFun h i.succ
      simpa using this
    · refine hl.imp fun {x y} hne => ?_
      intro f hf1 hf2
      obtain ⟨g1, _, rfl⟩ := List.mem_map.mp hf1
      obtain ⟨g2, _, hEq⟩ := List.mem_map.mp hf2
      have h0 : y = x := by simpa using congrFun hEq 0
      exact hne h0.symm

private theorem noParallelEdges_smoothDropOne {β γ : Type} (T' m : ℕ) {H : Graph (β → γ)}
    (hpar : H.NoParallelEdges) :
    (smoothDropOne T' m H).NoParallelEdges := by
  unfold Graph.NoParallelEdges smoothDropOne
  dsimp only
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun u_rest _ => ?_, ?_⟩
    · rw [List.map_map]
      have hinj : Function.Injective (fun p : ℕ × ℕ =>
          (LabelCoverRepetition.tupleCode (T' + 1) (j.insertNth p.1 u_rest),
           Nat.pair j.1 (Nat.pair (LabelCoverRepetition.tupleCode T' u_rest) p.2))) := by
        intro p₁ p₂ h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        have hv1 := LabelCoverRepetition.tupleCode_injective (T' + 1) h1
        have hp1 : p₁.1 = p₂.1 := by
          have := congrFun hv1 j
          simpa using this
        have hp2 : p₁.2 = p₂.2 :=
          (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h2).2).2
        exact Prod.ext hp1 hp2
      have hcomp : ((fun d : Edge ((Fin (T' + 1) → β) → (Fin T' → β) × γ) => (d.src, d.dst)) ∘
          smoothEdge j u_rest) =
          (fun p : ℕ × ℕ =>
            (LabelCoverRepetition.tupleCode (T' + 1) (j.insertNth p.1 u_rest),
             Nat.pair j.1 (Nat.pair (LabelCoverRepetition.tupleCode T' u_rest) p.2))) ∘
          (fun d : Edge (β → γ) => (d.src, d.dst)) := rfl
      rw [hcomp, ← List.map_map]
      exact hpar.map hinj
    · refine (nodup_tuples List.nodup_range T').imp fun {u₁ u₂} hne => ?_
      intro p hp1 hp2
      obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨d1, _, rfl⟩ := List.mem_map.mp he1
      obtain ⟨e2, he2, hEq⟩ := List.mem_map.mp hp2
      obtain ⟨d2, _, rfl⟩ := List.mem_map.mp he2
      have hdst : (smoothEdge j u₂ d2).dst = (smoothEdge j u₁ d1).dst := congrArg Prod.snd hEq
      have hc := (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp hdst).2).1
      exact hne (LabelCoverRepetition.tupleCode_injective T' hc).symm
  · refine (List.nodup_finRange (T' + 1)).imp fun {j₁ j₂} hne => ?_
    intro p hp1 hp2
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨u1, _, he1'⟩ := List.mem_flatMap.mp he1
    obtain ⟨d1, _, rfl⟩ := List.mem_map.mp he1'
    obtain ⟨e2, he2, hEq⟩ := List.mem_map.mp hp2
    obtain ⟨u2, _, he2'⟩ := List.mem_flatMap.mp he2
    obtain ⟨d2, _, rfl⟩ := List.mem_map.mp he2'
    have hdst : (smoothEdge j₂ u2 d2).dst = (smoothEdge j₁ u1 d1).dst := congrArg Prod.snd hEq
    exact hne (Fin.ext (Nat.pair_eq_pair.mp hdst).1.symm)

private theorem satisfiable_smoothDropOne {β γ : Type} [DecidableEq β] [DecidableEq γ]
    (T' m : ℕ) {H : Graph (β → γ)} (hH : (H.toGraph projectionEval).Satisfiable) :
    ((smoothDropOne T' m H).toGraph projectionEval).Satisfiable := by
  obtain ⟨ℓ, r, hℓr⟩ := (satisfiable_toGraph_projectionEval_iff H).mp hH
  refine (satisfiable_toGraph_projectionEval_iff _).mpr
    ⟨fun U i => ℓ (LabelCoverRepetition.tupleDecode (T' + 1) U i),
     fun V =>
      (fun i => ℓ (LabelCoverRepetition.tupleDecode T' V.unpair.2.unpair.1 i),
       r V.unpair.2.unpair.2),
     fun e he => ?_⟩
  simp only [smoothDropOne, List.mem_flatMap, List.mem_map] at he
  obtain ⟨j, _, u_rest, _, d, hd, rfl⟩ := he
  simp only [smoothEdge, LabelCoverRepetition.tupleDecode_tupleCode, Nat.unpair_pair]
  refine Prod.ext ?_ ?_
  · funext i
    simp [Function.comp_apply, Fin.insertNth_apply_succAbove]
  · simp [Fin.insertNth_apply_same, hℓr d hd]

private theorem length_edges_smoothDropOne {β γ : Type} (T' m : ℕ) (H : Graph (β → γ)) :
    (smoothDropOne T' m H).edges.length = (T' + 1) * m ^ T' * H.edges.length := by
  simp only [smoothDropOne, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate, smul_eq_mul, LabelCoverRepetition.length_tuples, List.length_range,
    List.length_finRange]
  ring

private theorem unsatVal_le_smoothDropOne {β γ : Type} [DecidableEq β] [DecidableEq γ]
    [Nonempty β] [Nonempty γ] (T' m : ℕ) (hm : 0 < m) (H : Graph (β → γ)) :
    (H.toGraph projectionEval).unsatVal ≤
      ((smoothDropOne T' m H).toGraph projectionEval).unsatVal := by
  let : Nonempty (Fin (T' + 1) → β) := ⟨fun _ => Classical.arbitrary β⟩
  let : Nonempty ((Fin T' → β) × γ) := ⟨(fun _ => Classical.arbitrary β, Classical.arbitrary γ)⟩
  rcases List.eq_nil_or_concat H.edges with hnil | ⟨l, d₀, hne⟩
  · have h0 : (H.toGraph projectionEval).unsatVal = 0 := by
      rw [ConstraintGraph.unsatVal_eq_zero_iff, satisfiable_toGraph_projectionEval_iff]
      exact ⟨fun _ => Classical.arbitrary β, fun _ => Classical.arbitrary γ,
        fun _ hd => by simp [hnil] at hd⟩
    rw [h0]
    exact ConstraintGraph.unsatVal_nonneg _
  · have hHlen : 0 < H.edges.length := by rw [hne]; simp
    refine (ConstraintGraph.le_unsatVal_iff _).2 fun σ => ?_
    rw [Graph.unsatFrac_toGraph, length_edges_smoothDropOne]
    have hcount_ge :
        ((T' + 1) * m ^ T' : ℝ) * (H.toGraph projectionEval).unsatVal * (H.edges.length : ℝ) ≤
          ((smoothDropOne T' m H).edges.countP
            (fun e => !projectionEval e.constraint (σ e.src) (σ e.dst)) : ℝ) := by
      dsimp only [smoothDropOne]
      rw [List.countP_flatMap]
      have hslice : ∀ (j : Fin (T' + 1)) (u_rest : Fin T' → ℕ),
          (H.toGraph projectionEval).unsatVal * (H.edges.length : ℝ) ≤
            (H.edges.countP (fun d =>
              !projectionEval (smoothEdge j u_rest d).constraint
                (σ (smoothEdge j u_rest d).src)
                (σ (smoothEdge j u_rest d).dst)) : ℝ) := by
        intro j u_rest
        let τ : ℕ → β × γ := fun x =>
          ((σ (LabelCoverRepetition.tupleCode (T' + 1) (j.insertNth x u_rest))).1 j,
           (σ (Nat.pair j.1 (Nat.pair (LabelCoverRepetition.tupleCode T' u_rest) x))).2.2)
        have hval := (H.toGraph projectionEval).unsatVal_le τ
        rw [Graph.unsatFrac_toGraph] at hval
        have hmul := (le_div_iff₀ (by exact_mod_cast hHlen : (0 : ℝ) < H.edges.length)).mp hval
        refine hmul.trans ?_
        exact_mod_cast List.countP_mono_left fun d _ hbad => by
          rw [Bool.not_eq_true'] at hbad ⊢
          change decide _ = false at hbad ⊢
          rw [decide_eq_false_iff_not] at hbad ⊢
          intro heq
          exact hbad (congrArg Prod.snd heq)
      have hsum_inner : ∀ j : Fin (T' + 1),
          ((m ^ T' : ℕ) : ℝ) * ((H.toGraph projectionEval).unsatVal * (H.edges.length : ℝ)) ≤
            ((((LabelCoverRepetition.tuples T' (List.range m)).flatMap fun u_rest =>
              H.edges.map (smoothEdge j u_rest)).countP
                (fun e => !projectionEval e.constraint (σ e.src) (σ e.dst))) : ℝ) := by
        intro j
        rw [List.countP_flatMap, Nat.cast_list_sum, List.map_map]
        have hlen_t : (LabelCoverRepetition.tuples T' (List.range m)).length = m ^ T' := by
          simp [LabelCoverRepetition.length_tuples]
        have hle := List.length_nsmul_le_sum (M := ℝ)
          ((LabelCoverRepetition.tuples T' (List.range m)).map fun u_rest =>
            (((H.edges.map (smoothEdge j u_rest)).countP
              (fun e => !projectionEval e.constraint (σ e.src) (σ e.dst))) : ℝ))
          ((H.toGraph projectionEval).unsatVal * (H.edges.length : ℝ))
          (fun x hx => by
            obtain ⟨u_rest, _, rfl⟩ := List.mem_map.mp hx
            rw [List.countP_map]
            exact hslice j u_rest)
        simp only [List.length_map, hlen_t, nsmul_eq_mul] at hle
        exact hle
      rw [Nat.cast_list_sum, List.map_map]
      have hle := List.length_nsmul_le_sum (M := ℝ)
        ((List.finRange (T' + 1)).map fun j =>
          ((((LabelCoverRepetition.tuples T' (List.range m)).flatMap fun u_rest =>
            H.edges.map (smoothEdge j u_rest)).countP
              (fun e => !projectionEval e.constraint (σ e.src) (σ e.dst))) : ℝ))
        (((m ^ T' : ℕ) : ℝ) * ((H.toGraph projectionEval).unsatVal * (H.edges.length : ℝ)))
        (fun x hx => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
          exact hsum_inner j)
      simp only [List.length_map, List.length_finRange, nsmul_eq_mul] at hle
      change _ ≤ ((List.finRange (T' + 1)).map fun j =>
        ((((LabelCoverRepetition.tuples T' (List.range m)).flatMap fun u_rest =>
          H.edges.map (smoothEdge j u_rest)).countP
            (fun e => !projectionEval e.constraint (σ e.src) (σ e.dst))) : ℝ)).sum
      push_cast at hle ⊢
      linarith
    have hdenom_pos : (0 : ℝ) < (((T' + 1) * m ^ T' * H.edges.length : ℕ) : ℝ) := by
      have : 0 < (T' + 1) * m ^ T' * H.edges.length :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos T') (Nat.pow_pos hm)) hHlen
      exact_mod_cast this
    rw [le_div_iff₀ hdenom_pos]
    push_cast at hcount_ge ⊢
    linarith

private theorem isSmooth_smoothDropOne {β γ : Type} [DecidableEq β] [DecidableEq γ]
    (T' m : ℕ) {H : Graph (β → γ)}
    (hsrc : ∀ d ∈ H.edges, d.src < m)
    (hdeg : ∀ u < m, (H.edges.filter fun d => decide (d.src = u)).length = 2) :
    IsSmooth (1 / (T' + 1 : ℝ)) (smoothDropOne T' m H) := by
  intro U a b hab
  let vec := LabelCoverRepetition.tupleDecode (T' + 1) U
  by_cases hvalid : LabelCoverRepetition.tupleCode (T' + 1) vec = U ∧ ∀ i, vec i < m
  · obtain ⟨hUeq, hveclt⟩ := hvalid
    -- Helper: in the `j`-th slice, edges with `src = U` match `H.edges.filter (·.src = vec j)`.
    have hslice_src : ∀ j : Fin (T' + 1),
        (((LabelCoverRepetition.tuples T' (List.range m)).flatMap fun u_rest =>
          H.edges.map (smoothEdge j u_rest)).filter fun e => decide (e.src = U)).length = 2 := by
      intro j
      rw [List.filter_flatMap, List.length_flatMap]
      let u0 : Fin T' → ℕ := vec ∘ j.succAbove
      have hu0_mem : u0 ∈ LabelCoverRepetition.tuples T' (List.range m) :=
        LabelCoverRepetition.mem_tuples.mpr fun r => List.mem_range.mpr (hveclt (j.succAbove r))
      have hterm : ∀ u_rest : Fin T' → ℕ,
          (((H.edges.map (smoothEdge j u_rest)).filter fun e => decide (e.src = U)).length) =
          if u_rest = u0 then 2 else 0 := by
        intro u_rest
        rw [List.filter_map, List.length_map]
        by_cases hu : u_rest = u0
        · subst hu
          have hfilt : (H.edges.filter ((fun e => decide (e.src = U)) ∘ smoothEdge j u0)) =
              H.edges.filter (fun d => decide (d.src = vec j)) := by
            refine List.filter_congr fun d _ => ?_
            rw [Function.comp_apply, decide_eq_decide]
            simp only [smoothEdge, ← hUeq]
            constructor
            · intro h
              have := congrFun (LabelCoverRepetition.tupleCode_injective (T' + 1) h) j
              simpa using this
            · intro hd
              congr 1
              funext i
              by_cases hij : i = j
              · subst hij; simpa using hd
              · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
                simp [u0]
          simp only [↓reduceIte, hfilt, hdeg (vec j) (hveclt j)]
        · simp only [hu, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro d _ hEq
          rw [Function.comp_apply, decide_eq_true_eq] at hEq
          simp only [smoothEdge, ← hUeq] at hEq
          have hinj := LabelCoverRepetition.tupleCode_injective (T' + 1) hEq
          apply hu
          funext r
          have := congrFun hinj (j.succAbove r)
          simpa [u0] using this
      have hmap : ((LabelCoverRepetition.tuples T' (List.range m)).map fun u_rest =>
          ((H.edges.map (smoothEdge j u_rest)).filter fun e => decide (e.src = U)).length) =
          (LabelCoverRepetition.tuples T' (List.range m)).map fun u_rest =>
            if u_rest = u0 then 2 else 0 :=
        List.map_congr_left fun u_rest _ => hterm u_rest
      rw [hmap]
      exact list_sum_map_ite_eq _ (nodup_tuples List.nodup_range T') hu0_mem 2
    have htotal : ((smoothDropOne T' m H).edges.filter fun d => decide (d.src = U)).length =
        (T' + 1) * 2 := by
      dsimp only [smoothDropOne]
      rw [List.filter_flatMap, List.length_flatMap]
      have hmap : ((List.finRange (T' + 1)).map fun j =>
          (((LabelCoverRepetition.tuples T' (List.range m)).flatMap fun u_rest =>
            H.edges.map (smoothEdge j u_rest)).filter fun e => decide (e.src = U)).length) =
          (List.finRange (T' + 1)).map fun _ => 2 :=
        List.map_congr_left fun j _ => hslice_src j
      rw [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
    -- Find a coordinate `i₀` where `a i₀ ≠ b i₀`; all slices `j ≠ i₀` have zero collisions.
    have hex : ∃ i₀ : Fin (T' + 1), a i₀ ≠ b i₀ := by
      by_contra hno
      push Not at hno
      exact hab (funext hno)
    obtain ⟨i₀, hi₀⟩ := hex
    have hcoll : ((smoothDropOne T' m H).edges.filter fun d =>
        decide (d.src = U ∧ d.constraint a = d.constraint b)).length ≤ 2 := by
      dsimp only [smoothDropOne]
      rw [List.filter_flatMap, List.length_flatMap]
      have hslice_le : ∀ j : Fin (T' + 1),
          (((LabelCoverRepetition.tuples T' (List.range m)).flatMap fun u_rest =>
            H.edges.map (smoothEdge j u_rest)).filter fun e =>
              decide (e.src = U ∧ e.constraint a = e.constraint b)).length ≤
          if j = i₀ then 2 else 0 := by
        intro j
        by_cases hji : j = i₀
        · simp only [hji, ↓reduceIte, ← hslice_src i₀]
          simpa only [Bool.decide_and] using list_filter_and_length_le
            ((LabelCoverRepetition.tuples T' (List.range m)).flatMap fun u_rest =>
              H.edges.map (smoothEdge i₀ u_rest))
            (fun e => decide (e.src = U))
            (fun e => decide (e.constraint a = e.constraint b))
        · simp only [hji, ↓reduceIte, Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro e he hdec
          simp only [List.mem_flatMap, List.mem_map] at he
          obtain ⟨u_rest, _, d, _, rfl⟩ := he
          rw [decide_eq_true_eq] at hdec
          simp only [smoothEdge] at hdec
          obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Ne.symm hji)
          have hfst := congrFun (congrArg Prod.fst hdec.2) r
          simp only [Function.comp_apply, hr] at hfst
          exact hi₀ hfst
      have hsum_le : ((List.finRange (T' + 1)).map fun j =>
          (((LabelCoverRepetition.tuples T' (List.range m)).flatMap fun u_rest =>
            H.edges.map (smoothEdge j u_rest)).filter fun e =>
              decide (e.src = U ∧ e.constraint a = e.constraint b)).length).sum ≤
          ((List.finRange (T' + 1)).map fun j => if j = i₀ then 2 else 0).sum :=
        list_sum_map_le _ _ _ fun j _ => hslice_le j
      have hsum_rhs : ((List.finRange (T' + 1)).map fun j => if j = i₀ then 2 else 0).sum = 2 :=
        list_sum_map_ite_eq _ (List.nodup_finRange _) (List.mem_finRange i₀) 2
      omega
    rw [htotal]
    have hTpos : (0 : ℝ) < (T' + 1 : ℝ) := by positivity
    have hcollR : (((smoothDropOne T' m H).edges.filter fun d =>
        decide (d.src = U ∧ d.constraint a = d.constraint b)).length : ℝ) ≤ 2 := by
      exact_mod_cast hcoll
    calc _ ≤ (2 : ℝ) := hcollR
      _ = 1 / (T' + 1 : ℝ) * (((T' + 1) * 2 : ℕ) : ℝ) := by push_cast; field_simp
  · -- No edge of `smoothDropOne T' m H` has `src = U`.
    have hnil : ((smoothDropOne T' m H).edges.filter fun d =>
        decide (d.src = U ∧ d.constraint a = d.constraint b)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he hdec
      simp only [smoothDropOne, List.mem_flatMap, List.mem_map] at he
      obtain ⟨j, _, u_rest, hu_rest, d, hd, rfl⟩ := he
      rw [decide_eq_true_eq] at hdec
      simp only [smoothEdge] at hdec
      apply hvalid
      have hvec_eq : j.insertNth d.src u_rest = vec := by
        dsimp only [vec]
        rw [← hdec.1, LabelCoverRepetition.tupleDecode_tupleCode]
      refine ⟨hvec_eq ▸ hdec.1, fun i => ?_⟩
      rw [← hvec_eq]
      by_cases hij : i = j
      · subst hij; simpa using hsrc d hd
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
        simpa using List.mem_range.mp ((LabelCoverRepetition.mem_tuples.mp hu_rest) r)
    rw [hnil, List.length_nil, Nat.cast_zero]
    positivity

/-! ### Parallel repetition preserves smoothness -/

/-- **Parallel repetition preserves `IsSmooth η`** for every `k ≥ 1`. -/
public theorem isSmooth_pow {β γ : Type} [DecidableEq γ] {η : ℝ} (hη : 0 ≤ η)
    {g : Graph (β → γ)} (hg : IsSmooth η g) :
    ∀ {k : ℕ}, 1 ≤ k → IsSmooth η (LabelCoverRepetition.pow k g) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · -- Base case `k = 1`: `pow 1 g` edges are `consEdge d ⟨0, 0, Fin.elim0⟩`.
      intro U a b hab
      have hab0 : a 0 ≠ b 0 := fun h => hab (funext fun i => by
        rw [Fin.eq_zero i]; exact h)
      have hed : (LabelCoverRepetition.pow 1 g).edges =
          g.edges.map fun d => LabelCoverRepetition.consEdge d ⟨0, 0, fun _ => Fin.elim0⟩ := by
        rw [LabelCoverRepetition.edges_pow_succ]
        have h0 : (LabelCoverRepetition.pow 0 g).edges = [⟨0, 0, fun _ => Fin.elim0⟩] := by
          simp only [LabelCoverRepetition.pow, LabelCoverRepetition.tuples, List.map_cons,
            List.map_nil, LabelCoverRepetition.repEdge, LabelCoverRepetition.tupleCode]
          congr 1; congr 1; funext a i; exact i.elim0
        rw [h0]
        induction g.edges with
        | nil => rfl
        | cons d ds ih =>
          rw [List.flatMap_cons, List.map_cons, List.map_nil, List.singleton_append,
            List.map_cons, ih]
      rw [hed, List.filter_map, List.length_map, List.filter_map, List.length_map]
      by_cases hU2 : U.unpair.2 = 0
      · have hfilt1 : (g.edges.filter
            ((fun e => decide (e.src = U ∧ e.constraint a = e.constraint b)) ∘
              fun d => LabelCoverRepetition.consEdge d ⟨0, 0, fun _ => Fin.elim0⟩)) =
            g.edges.filter fun d =>
              decide (d.src = U.unpair.1 ∧ d.constraint (a 0) = d.constraint (b 0)) := by
          refine List.filter_congr fun d _ => ?_
          simp only [Function.comp_apply, LabelCoverRepetition.consEdge, decide_eq_decide]
          constructor
          · rintro ⟨hsrc, hcon⟩
            refine ⟨by rw [← hsrc, Nat.unpair_pair], ?_⟩
            have := congrFun hcon 0
            simpa using this
          · rintro ⟨hsrc, hcon⟩
            refine ⟨by rw [hsrc, ← hU2, Nat.pair_unpair], ?_⟩
            funext i
            rw [Fin.eq_zero i]
            simpa using hcon
        have hfilt2 : (g.edges.filter
            ((fun e => decide (e.src = U)) ∘
              fun d => LabelCoverRepetition.consEdge d ⟨0, 0, fun _ => Fin.elim0⟩)) =
            g.edges.filter fun d => decide (d.src = U.unpair.1) := by
          refine List.filter_congr fun d _ => ?_
          simp only [Function.comp_apply, LabelCoverRepetition.consEdge, decide_eq_decide]
          exact ⟨fun h => by rw [← h, Nat.unpair_pair],
            fun h => by rw [h, ← hU2, Nat.pair_unpair]⟩
        rw [hfilt1, hfilt2]
        exact hg U.unpair.1 (a 0) (b 0) hab0
      · have hnil : (g.edges.filter
            ((fun e => decide (e.src = U ∧ e.constraint a = e.constraint b)) ∘
              fun d => LabelCoverRepetition.consEdge d ⟨0, 0, fun _ => Fin.elim0⟩)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro d _ hdec
          simp only [Function.comp_apply, LabelCoverRepetition.consEdge, decide_eq_true_eq] at hdec
          exact hU2 (by rw [← hdec.1, Nat.unpair_pair])
        rw [hnil, List.length_nil, Nat.cast_zero]
        positivity
    · -- Inductive step `k + 2`: use `edges_pow_succ`.
      have hih := ih (Nat.succ_pos k)
      intro U a b hab
      set u0 := U.unpair.1
      set u1 := U.unpair.2
      have hpairU : Nat.pair u0 u1 = U := Nat.pair_unpair U
      have htotal :
          ((LabelCoverRepetition.pow (k + 2) g).edges.filter fun e =>
            decide (e.src = U)).length =
          (g.edges.filter fun d => decide (d.src = u0)).length *
          ((LabelCoverRepetition.pow (k + 1) g).edges.filter fun e =>
            decide (e.src = u1)).length := by
        rw [LabelCoverRepetition.edges_pow_succ, List.filter_flatMap, List.length_flatMap]
        have hmap : (g.edges.map fun d =>
            (((LabelCoverRepetition.pow (k + 1) g).edges.map
              (LabelCoverRepetition.consEdge d)).filter fun e => decide (e.src = U)).length) =
            g.edges.map fun d => if d.src = u0 then
              ((LabelCoverRepetition.pow (k + 1) g).edges.filter fun e =>
                decide (e.src = u1)).length else 0 := by
          refine List.map_congr_left fun d _ => ?_
          rw [List.filter_map, List.length_map]
          by_cases hd : d.src = u0
          · simp only [hd, ↓reduceIte]
            congr 1
            refine List.filter_congr fun e _ => ?_
            simp only [Function.comp_apply, LabelCoverRepetition.consEdge, ← hpairU, hd,
              Nat.pair_eq_pair, true_and]
          · simp only [hd, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e _ hdec
            simp only [Function.comp_apply, LabelCoverRepetition.consEdge, ← hpairU,
              Nat.pair_eq_pair, decide_eq_true_eq] at hdec
            exact hd hdec.1
        rw [hmap]
        exact list_sum_map_ite_const g.edges (fun d => d.src = u0) _
      rw [htotal, Nat.cast_mul]
      rw [LabelCoverRepetition.edges_pow_succ, List.filter_flatMap, List.length_flatMap]
      by_cases hab0 : a 0 ≠ b 0
      · -- Coordinate `0` differs: bound via smoothness of `g`.
        have hbound : (g.edges.map fun d =>
            (((LabelCoverRepetition.pow (k + 1) g).edges.map
              (LabelCoverRepetition.consEdge d)).filter fun e =>
                decide (e.src = U ∧ e.constraint a = e.constraint b)).length).sum ≤
            (g.edges.filter fun d =>
              decide (d.src = u0 ∧ d.constraint (a 0) = d.constraint (b 0))).length *
            ((LabelCoverRepetition.pow (k + 1) g).edges.filter fun e =>
              decide (e.src = u1)).length := by
          have hterm : ∀ d : Edge (β → γ),
              (((LabelCoverRepetition.pow (k + 1) g).edges.map
                (LabelCoverRepetition.consEdge d)).filter fun e =>
                  decide (e.src = U ∧ e.constraint a = e.constraint b)).length ≤
              if d.src = u0 ∧ d.constraint (a 0) = d.constraint (b 0) then
                ((LabelCoverRepetition.pow (k + 1) g).edges.filter fun e =>
                  decide (e.src = u1)).length else 0 := by
            intro d
            rw [List.filter_map, List.length_map]
            by_cases hd : d.src = u0 ∧ d.constraint (a 0) = d.constraint (b 0)
            · simp only [hd, and_self, ↓reduceIte]
              have hle : ∀ (l : List (Edge ((Fin (k + 1) → β) → Fin (k + 1) → γ))),
                  (l.filter ((fun e => decide (e.src = U ∧ e.constraint a = e.constraint b)) ∘
                    LabelCoverRepetition.consEdge d)).length ≤
                  (l.filter fun e => decide (e.src = u1)).length := by
                intro l; induction l with
                | nil => simp
                | cons e es ihe =>
                  simp only [List.filter_cons, Function.comp_apply]
                  by_cases h1 : e.src = u1
                  · simp only [h1, decide_true, ↓reduceIte, List.length_cons]
                    split_ifs <;> (try rw [List.length_cons]) <;> omega
                  · have hf : ¬ ((LabelCoverRepetition.consEdge d e).src = U ∧
                        (LabelCoverRepetition.consEdge d e).constraint a =
                        (LabelCoverRepetition.consEdge d e).constraint b) := by
                      rintro ⟨hs, _⟩
                      simp only [LabelCoverRepetition.consEdge, ← hpairU, Nat.pair_eq_pair] at hs
                      exact h1 hs.2
                    simp only [h1, hf, decide_false, Bool.false_eq_true, ↓reduceIte]
                    exact ihe
              exact hle _
            · simp only [hd, ↓reduceIte, Nat.le_zero, List.length_eq_zero_iff,
                List.filter_eq_nil_iff]
              intro e _ hdec
              simp only [Function.comp_apply, LabelCoverRepetition.consEdge, ← hpairU,
                Nat.pair_eq_pair, decide_eq_true_eq] at hdec
              exact hd ⟨hdec.1.1, by simpa using congrFun hdec.2 0⟩
          exact (list_sum_map_le _ _ _ fun d _ => hterm d).trans
            (le_of_eq (list_sum_map_ite_const g.edges
              (fun d => d.src = u0 ∧ d.constraint (a 0) = d.constraint (b 0)) _))
        calc _ ≤ ((g.edges.filter fun d =>
                decide (d.src = u0 ∧ d.constraint (a 0) = d.constraint (b 0))).length : ℝ) *
              (((LabelCoverRepetition.pow (k + 1) g).edges.filter fun e =>
                decide (e.src = u1)).length : ℝ) := by exact_mod_cast hbound
          _ ≤ (η * ((g.edges.filter fun d => decide (d.src = u0)).length : ℝ)) *
              (((LabelCoverRepetition.pow (k + 1) g).edges.filter fun e =>
                decide (e.src = u1)).length : ℝ) :=
            mul_le_mul_of_nonneg_right (hg u0 (a 0) (b 0) hab0) (Nat.cast_nonneg _)
          _ = _ := by ring
      · -- Coordinate `0` agrees: `Fin.tail a ≠ Fin.tail b`, bound via IH on `pow (k + 1) g`.
        push Not at hab0
        have htail : Fin.tail a ≠ Fin.tail b := by
          intro ht
          apply hab
          funext i
          refine Fin.cases hab0 (fun j => congrFun ht j) i
        have hbound : (g.edges.map fun d =>
            (((LabelCoverRepetition.pow (k + 1) g).edges.map
              (LabelCoverRepetition.consEdge d)).filter fun e =>
                decide (e.src = U ∧ e.constraint a = e.constraint b)).length).sum ≤
            (g.edges.filter fun d => decide (d.src = u0)).length *
            ((LabelCoverRepetition.pow (k + 1) g).edges.filter fun e =>
              decide (e.src = u1 ∧
                e.constraint (Fin.tail a) = e.constraint (Fin.tail b))).length := by
          have hterm : ∀ d : Edge (β → γ),
              (((LabelCoverRepetition.pow (k + 1) g).edges.map
                (LabelCoverRepetition.consEdge d)).filter fun e =>
                  decide (e.src = U ∧ e.constraint a = e.constraint b)).length ≤
              if d.src = u0 then
                ((LabelCoverRepetition.pow (k + 1) g).edges.filter fun e =>
                  decide (e.src = u1 ∧
                    e.constraint (Fin.tail a) = e.constraint (Fin.tail b))).length
              else 0 := by
            intro d
            rw [List.filter_map, List.length_map]
            by_cases hd : d.src = u0
            · simp only [hd, ↓reduceIte]
              have hle : ∀ (l : List (Edge ((Fin (k + 1) → β) → Fin (k + 1) → γ))),
                  (l.filter ((fun e => decide (e.src = U ∧ e.constraint a = e.constraint b)) ∘
                    LabelCoverRepetition.consEdge d)).length ≤
                  (l.filter fun e => decide (e.src = u1 ∧
                    e.constraint (Fin.tail a) = e.constraint (Fin.tail b))).length := by
                intro l; induction l with
                | nil => simp
                | cons e es ihe =>
                  simp only [List.filter_cons, Function.comp_apply]
                  by_cases h1 : e.src = u1 ∧ e.constraint (Fin.tail a) = e.constraint (Fin.tail b)
                  · simp only [h1, and_self, decide_true, ↓reduceIte, List.length_cons]
                    split_ifs <;> (try rw [List.length_cons]) <;> omega
                  · have hf : ¬ ((LabelCoverRepetition.consEdge d e).src = U ∧
                        (LabelCoverRepetition.consEdge d e).constraint a =
                        (LabelCoverRepetition.consEdge d e).constraint b) := by
                      rintro ⟨hs, hc⟩
                      simp only [LabelCoverRepetition.consEdge, ← hpairU, Nat.pair_eq_pair] at hs
                      apply h1
                      refine ⟨hs.2, funext fun j => ?_⟩
                      have := congrFun hc j.succ
                      simpa [LabelCoverRepetition.consEdge] using this
                    simp only [h1, hf, decide_false, Bool.false_eq_true, ↓reduceIte]
                    exact ihe
              exact hle _
            · simp only [hd, ↓reduceIte, Nat.le_zero, List.length_eq_zero_iff,
                List.filter_eq_nil_iff]
              intro e _ hdec
              simp only [Function.comp_apply, LabelCoverRepetition.consEdge, ← hpairU,
                Nat.pair_eq_pair, decide_eq_true_eq] at hdec
              exact hd hdec.1.1
          exact (list_sum_map_le _ _ _ fun d _ => hterm d).trans
            (le_of_eq (list_sum_map_ite_const g.edges (fun d => d.src = u0) _))
        calc _ ≤ ((g.edges.filter fun d => decide (d.src = u0)).length : ℝ) *
              (((LabelCoverRepetition.pow (k + 1) g).edges.filter fun e =>
                decide (e.src = u1 ∧
                  e.constraint (Fin.tail a) = e.constraint (Fin.tail b))).length : ℝ) := by
                exact_mod_cast hbound
          _ ≤ ((g.edges.filter fun d => decide (d.src = u0)).length : ℝ) *
              (η * (((LabelCoverRepetition.pow (k + 1) g).edges.filter fun e =>
                decide (e.src = u1)).length : ℝ)) :=
            mul_le_mul_of_nonneg_left (hih u1 (Fin.tail a) (Fin.tail b) htail) (Nat.cast_nonneg _)
          _ = _ := by ring

/-! ### Polynomial-time computability of the smoothing steps -/

/-- Recursive unary-vector encoding of `Fin k → ℕ`. -/
private def encVecUnary : (k : ℕ) → (Fin k → ℕ) ↪ List Bool
  | 0 => ⟨fun _ => [], fun f g _ => funext fun i => i.elim0⟩
  | k + 1 =>
    ⟨fun v => encPair encUnary (encVecUnary k) (v 0, Fin.tail v), fun u v h => by
      have hp := (encPair encUnary (encVecUnary k)).injective h
      have h0 : u 0 = v 0 := congrArg Prod.fst hp
      have ht : Fin.tail u = Fin.tail v := congrArg Prod.snd hp
      funext i
      exact Fin.cases h0 (fun j => congrFun ht j) i⟩

private theorem isPolyTime_tupleCode (k : ℕ) :
    ComputableInPolyTime (LabelCoverRepetition.tupleCode k) (encVecUnary k) encUnary := by
  induction k with
  | zero => exact .const 0
  | succ k ih =>
    have hsplit : ComputableInPolyTime (fun v : Fin (k + 1) → ℕ => (v 0, Fin.tail v))
        (encVecUnary (k + 1)) (encPair encUnary (encVecUnary k)) := .of_eq fun _ => rfl
    have hpair := ComputableInPolyTime.unary_pair.comp
      ((ComputableInPolyTime.fst _ _).prod (ih.comp (ComputableInPolyTime.snd _ _)))
    exact hpair.comp hsplit

private theorem isPolyTime_insertNth (k : ℕ) (j : Fin (k + 1)) :
    ComputableInPolyTime (fun p : ℕ × (Fin k → ℕ) => j.insertNth p.1 p.2)
      (encPair encUnary (encVecUnary k)) (encVecUnary (k + 1)) := by
  induction k with
  | zero =>
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have h : (fun p : ℕ × (Fin 0 → ℕ) => (0 : Fin 1).insertNth p.1 p.2) =
        fun p => Fin.cons (α := fun _ => ℕ) p.1 Fin.elim0 := by
      funext p i; rw [Fin.eq_zero i]; simp
    rw [h]
    exact ((ComputableInPolyTime.fst encUnary (encVecUnary 0)).prod
      (.const Fin.elim0)).of_enc_eq fun p => by
        simp only [encVecUnary, Function.Embedding.coeFn_mk, Fin.cons_zero]
        congr 1
  | succ k ih =>
    refine Fin.cases ?_ ?_ j
    · exact ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.id') fun p => by
        dsimp only [encVecUnary, Function.Embedding.coeFn_mk]
        exact congrArg (encPair encUnary (encVecUnary (k + 1)))
          (Prod.ext (by simp [Fin.insertNth_apply_same])
            (funext fun i => by simp [Fin.tail]))
    · intro j'
      have hsplit : ComputableInPolyTime
          (fun p : ℕ × (Fin (k + 1) → ℕ) => (p.2 0, (p.1, Fin.tail p.2)))
          (encPair encUnary (encVecUnary (k + 1)))
          (encPair encUnary (encPair encUnary (encVecUnary k))) := by
        have htail : ComputableInPolyTime (fun v : Fin (k + 1) → ℕ => (v 0, Fin.tail v))
            (encVecUnary (k + 1)) (encPair encUnary (encVecUnary k)) := .of_eq fun _ => rfl
        have h2 := htail.comp (ComputableInPolyTime.snd encUnary (encVecUnary (k + 1)))
        exact ((ComputableInPolyTime.fst encUnary (encVecUnary k)).comp h2).prod
          ((ComputableInPolyTime.fst encUnary (encVecUnary (k + 1))).prod
            ((ComputableInPolyTime.snd encUnary (encVecUnary k)).comp h2))
      have hrec := (ComputableInPolyTime.fst encUnary (encPair encUnary (encVecUnary k))).prod
        ((ih j').comp (ComputableInPolyTime.snd encUnary (encPair encUnary (encVecUnary k))))
      exact (hrec.comp hsplit).of_enc_eq fun p => by
        simp only [encVecUnary, Function.Embedding.coeFn_mk, Function.comp_apply]
        congr 1
        have hcons : j'.succ.insertNth (α := fun _ => ℕ) p.1 p.2 =
            Fin.cons (α := fun _ => ℕ) (p.2 0) (j'.insertNth (α :=
              fun _ => ℕ) p.1 (Fin.tail p.2)) := by
          rw [← Fin.insertNth_succ_cons, Fin.cons_self_tail]
        refine Prod.ext ?_ ?_
        · rw [hcons, Fin.cons_zero]
        · rw [hcons, Fin.tail_cons]

private theorem isPolyTime_tuples_range (k : ℕ) :
    ComputableInPolyTime (fun m : ℕ => LabelCoverRepetition.tuples k (List.range m))
      encUnary (encList (encVecUnary k)) := by
  induction k with
  | zero =>
    exact .const [Fin.elim0]
  | succ k ih =>
    have hcons : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (Fin k → ℕ) => Fin.cons (α := fun _ => ℕ) p.1.2 p.2)
        (encPair (encPair encUnary encUnary) (encVecUnary k)) (encVecUnary (k + 1)) := by
      have h := ((ComputableInPolyTime.snd encUnary encUnary).comp
          (ComputableInPolyTime.fst (encPair encUnary encUnary) (encVecUnary k))).prod
        (ComputableInPolyTime.snd (encPair encUnary encUnary) (encVecUnary k))
      exact h.of_enc_eq fun p => by
        dsimp only [encVecUnary, Function.Embedding.coeFn_mk]
        exact congrArg (encPair encUnary (encVecUnary k))
          (Prod.ext (by simp) (funext fun i => by simp [Fin.tail]))
    have hinner : ComputableInPolyTime
        (fun p : ℕ × ℕ => (LabelCoverRepetition.tuples k (List.range p.1)).map (Fin.cons p.2))
        (encPair encUnary encUnary) (encList (encVecUnary (k + 1))) :=
      ComputableInPolyTime.mapWithInput
        (f := fun (p : ℕ × ℕ) (f : Fin k → ℕ) => Fin.cons (α := fun _ => ℕ) p.2 f)
        (ih.comp (ComputableInPolyTime.fst encUnary encUnary)) hcons
    have hflat := ComputableInPolyTime.flatMapWithInput
      (encA := encUnary) (encB := encVecUnary (k + 1))
      (f := fun m x => (LabelCoverRepetition.tuples k (List.range m)).map (Fin.cons x))
      (ComputableInPolyTime.unary_range' ComputableInPolyTime.id') hinner
    simpa only [LabelCoverRepetition.tuples] using hflat

private theorem isPolyTime_maxEnd {C : Type} (encC : C ↪ List Bool) :
    ComputableInPolyTime (maxEnd (C := C)) (Graph.encoding encC) encUnary := by
  have hstep : ComputableInPolyTime
      (fun p : ℕ × Edge C => max p.1 (max p.2.src p.2.dst + 1))
      (encPair encUnary (Edge.encoding encC)) encUnary := by
    have hsrc : ComputableInPolyTime (fun p : ℕ × Edge C => p.2.src)
        (encPair encUnary (Edge.encoding encC)) encUnary :=
      Edge.isPolyTime_src (ComputableInPolyTime.snd _ _)
    have hdst : ComputableInPolyTime (fun p : ℕ × Edge C => p.2.dst)
        (encPair encUnary (Edge.encoding encC)) encUnary :=
      Edge.isPolyTime_dst (ComputableInPolyTime.snd _ _)
    have hinner := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_max.comp (hsrc.prod hdst)) (.const 1)
    exact ComputableInPolyTime.unary_max.comp ((ComputableInPolyTime.fst _ _).prod hinner)
  have hbound : ∀ (g : Graph C) (i : ℕ), i ≤ g.edges.length →
      (encUnary ((g.edges.take i).foldl
        (fun acc d => max acc (max d.src d.dst + 1)) 0)).length ≤
      (Graph.encoding encC g).length + 2 := by
    intro g i _
    have hle : ∀ (l : List (Edge C)) (init : ℕ),
        l.foldl (fun acc d => max acc (max d.src d.dst + 1)) init ≤
        max init ((encList (Edge.encoding encC) l).length + 1) := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons d ds ih =>
        intro init
        refine (ih (max init (max d.src d.dst + 1))).trans ?_
        have hd_le : max d.src d.dst ≤ (Edge.encoding encC d).length := by
          rw [Edge.length_encoding]; omega
        have hmem : (Edge.encoding encC d).length ≤
            (encList (Edge.encoding encC) (d :: ds)).length :=
          length_le_encList_of_mem (Edge.encoding encC) (List.mem_cons_self)
        have htail : (encList (Edge.encoding encC) ds).length ≤
            (encList (Edge.encoding encC) (d :: ds)).length := by
          rw [encList_cons, List.length_append]; omega
        omega
    have htake : (encList (Edge.encoding encC) (g.edges.take i)).length ≤
        (encList (Edge.encoding encC) g.edges).length := by
      have hlen_sub : ∀ (l₁ l₂ : List (Edge C)),
          (encList (Edge.encoding encC) l₁).length ≤
            (encList (Edge.encoding encC) (l₁ ++ l₂)).length := by
        intro l₁ l₂; induction l₁ with
        | nil => rw [encList_nil, List.length_nil]; exact Nat.zero_le _
        | cons x xs ih =>
          rw [List.cons_append, encList_cons, encList_cons, List.length_append,
            List.length_append]; omega
      simpa [List.take_append_drop] using hlen_sub (g.edges.take i) (g.edges.drop i)
    have hgraph : (encList (Edge.encoding encC) g.edges).length ≤
        (Graph.encoding encC g).length := by
      change (encList (Edge.encoding encC) g.edges).length ≤
        (encPair encUnary (encList (Edge.encoding encC)) (g.vertices, g.edges)).length
      rw [length_encPair]; dsimp only; omega
    have hval := hle (g.edges.take i) 0
    rw [encUnary_apply, List.length_replicate]
    omega
  exact ComputableInPolyTime.foldl' (Graph.isPolyTime_edges .id') (.const 0) hstep
    (PolyBounded.of_forall_le 2 1 fun g => by simp; omega) hbound

private theorem zipIdx_edges_eq {α : Type} (g : Graph (α → α → Bool)) : g.edges.zipIdx =
    (List.range g.edges.length).map fun i =>
      (g.edges.getD i ⟨0, 0, fun _ _ => false⟩, i) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_zipIdx] at hi
  simp [List.getD_eq_getElem?_getD, hi]

private theorem isPolyTime_regReduce {α : Type} [Fintype α]
    (pairs : List (α × α)) (a b : α) (encA : α ↪ List Bool) :
    ComputableInPolyTime (regReduce pairs a b)
      (Graph.encoding encConstraintTable) (Graph.encoding (encPi encA)) := by
  have hbadEdge : ComputableInPolyTime
      (fun R : α → α → Bool => !(pairs.any fun p => R p.1 p.2))
      (encPi (encPi encBool)) encBool := .of_finite _
  have hblk : ComputableInPolyTime
      (fun p : Edge (α → α → Bool) × ℕ => LabelCoverIncidence.block pairs (a, a) p.1 p.2)
      (encPair (Edge.encoding encConstraintTable) encUnary)
      (encList (Edge.encoding (encPi encA))) := by
    have hf1 : ComputableInPolyTime
        (fun R : α → α → Bool => fun p : α × α => (LabelCoverIncidence.repair pairs (a, a) R p).1)
        (encPi (encPi encBool)) (encPi encA) := .of_finite _
    have hf2 : ComputableInPolyTime
        (fun R : α → α → Bool => fun p : α × α => (LabelCoverIncidence.repair pairs (a, a) R p).2)
        (encPi (encPi encBool)) (encPi encA) := .of_finite _
    unfold LabelCoverIncidence.block encConstraintTable
    exact (Edge.isPolyTime_mk (by fun_prop) (by fun_prop) (hf1.comp (by fun_prop))).cons'
      ((Edge.isPolyTime_mk (by fun_prop) (by fun_prop) (hf2.comp (by fun_prop))).cons' (.const []))
  have hinc : ComputableInPolyTime (LabelCoverIncidence.incidence pairs (a, a))
      (Graph.encoding encConstraintTable) (Graph.encoding (encPi encA)) := by
    have hcall : ComputableInPolyTime
        (fun p : Graph (α → α → Bool) × ℕ =>
          LabelCoverIncidence.block pairs (a, a)
            (p.1.edges.getD p.2 ⟨0, 0, fun _ _ => false⟩) p.2)
        (encPair (Graph.encoding (encPi (encPi encBool))) encUnary)
        (encList (Edge.encoding (encPi encA))) := by
      simpa only [Function.comp_def, Graph.edgeAt, encConstraintTable] using
        hblk.comp
          ((Graph.isPolyTime_edgeAt (.fst _ _) (.snd _ _) (fun _ _ => false)).prod (.snd _ _))
    unfold LabelCoverIncidence.incidence encConstraintTable
    simp_rw [zipIdx_edges_eq, List.flatMap_map]
    exact Graph.isPolyTime_mk (by fun_prop)
      (ComputableInPolyTime.flatMapWithInput
        (list := fun g : Graph (α → α → Bool) => List.range g.edges.length) (by fun_prop) hcall)
  unfold regReduce encConstraintTable
  fun_prop

private theorem isPolyTime_regLeftCount {α : Type} [Fintype α]
    (pairs : List (α × α)) :
    ComputableInPolyTime (regLeftCount pairs) (Graph.encoding encConstraintTable) encUnary := by
  have hbadEdge : ComputableInPolyTime
      (fun d : Edge (α → α → Bool) => !(pairs.any fun p => d.constraint p.1 p.2))
      (Edge.encoding encConstraintTable) encBool :=
    (ComputableInPolyTime.of_finite
      (fun c : α → α → Bool => !(pairs.any fun p => c p.1 p.2))).comp
      (Edge.isPolyTime_constraint .id')
  have hcond : ComputableInPolyTime
      (fun g : Graph (α → α → Bool) =>
        g.edges.any fun d => !(pairs.any fun p => d.constraint p.1 p.2))
      (Graph.encoding encConstraintTable) encBool :=
    ComputableInPolyTime.anyWithInput (Graph.isPolyTime_edges .id') (hbadEdge.comp (.snd _ _))
  have hlen := (ComputableInPolyTime.length_list (Edge.encoding (encConstraintTable (α := α)))).comp
    (Graph.isPolyTime_edges .id')
  exact hcond.ite (.const 2) hlen

private theorem isPolyTime_smoothDropOne {β γ : Type} [Fintype β] [Finite γ]
    (encB : β ↪ List Bool) (encG : γ ↪ List Bool) (T' : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Graph (β → γ) => smoothDropOne T' p.1 p.2)
      (encPair encUnary (Graph.encoding (encPi encG)))
      (Graph.encoding (encPi (Index := Fin (T' + 1) → β)
        (encPair (encPi (Index := Fin T') encB) encG))) := by
  let encEdgeOut :=
    Edge.encoding (encPi (Index := Fin (T' + 1) → β)
      (encPair (encPi (Index := Fin T') encB) encG))
  let encIn := encPair encUnary (Graph.encoding (encPi (Index := β) encG))
  have hm : ComputableInPolyTime (fun p : ℕ × Graph (β → γ) => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hH : ComputableInPolyTime (fun p : ℕ × Graph (β → γ) => p.2)
      encIn (Graph.encoding (encPi encG)) :=
    ComputableInPolyTime.snd _ _
  have hM : ComputableInPolyTime (fun p : ℕ × Graph (β → γ) => maxEnd p.2) encIn encUnary :=
    (isPolyTime_maxEnd (encPi encG)).comp hH
  have hconst_vec : ∀ k : ℕ, ComputableInPolyTime (fun n : ℕ => (fun _ : Fin k => n))
      encUnary (encVecUnary k) := by
    intro k; induction k with
    | zero =>
      have h : (fun _ : ℕ => (Fin.elim0 : Fin 0 → ℕ)) = fun n _ => n :=
        funext fun _ => funext fun i => i.elim0
      rw [← h]; exact ComputableInPolyTime.const Fin.elim0
    | succ k ih =>
      exact (ComputableInPolyTime.id'.prod ih).of_enc_eq fun n => by
        dsimp only [encVecUnary, Function.Embedding.coeFn_mk]; rfl
  have hv1 := (isPolyTime_tupleCode (T' + 1)).comp
    ((hconst_vec (T' + 1)).comp (ComputableInPolyTime.unary_add' hm hM))
  have hv2 := ComputableInPolyTime.unary_pair.comp ((ComputableInPolyTime.const T').prod
    (ComputableInPolyTime.unary_pair.comp
      (((isPolyTime_tupleCode T').comp ((hconst_vec T').comp hm)).prod hM)))
  have hv := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_max.comp (hv1.prod hv2)) (.const 1)
  -- Polytime for each fixed `j : Fin (T' + 1)`.
  have hslice (j : Fin (T' + 1)) : ComputableInPolyTime
      (fun p : ℕ × Graph (β → γ) =>
        (LabelCoverRepetition.tuples T' (List.range p.1)).flatMap fun u_rest =>
          p.2.edges.map (smoothEdge j u_rest))
      encIn (encList encEdgeOut) := by
    have hedge : ComputableInPolyTime
        (fun q : ((ℕ × Graph (β → γ)) × (Fin T' → ℕ)) × Edge (β → γ) =>
          smoothEdge j q.1.2 q.2)
        (encPair (encPair encIn (encVecUnary T')) (Edge.encoding (encPi encG))) encEdgeOut := by
      have hu : ComputableInPolyTime
          (fun q : ((ℕ × Graph (β → γ)) × (Fin T' → ℕ)) × Edge (β → γ) => q.1.2)
          (encPair (encPair encIn (encVecUnary T')) (Edge.encoding (encPi encG)))
          (encVecUnary T') :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hd : ComputableInPolyTime
          (fun q : ((ℕ × Graph (β → γ)) × (Fin T' → ℕ)) × Edge (β → γ) => q.2)
          (encPair (encPair encIn (encVecUnary T')) (Edge.encoding (encPi encG)))
          (Edge.encoding (encPi encG)) :=
        ComputableInPolyTime.snd _ _
      have hsrc := (isPolyTime_tupleCode (T' + 1)).comp
        ((isPolyTime_insertNth T' j).comp ((Edge.isPolyTime_src hd).prod hu))
      have hdst := ComputableInPolyTime.unary_pair.comp
        ((ComputableInPolyTime.const j.1).prod
          (ComputableInPolyTime.unary_pair.comp
            (((isPolyTime_tupleCode T').comp hu).prod (Edge.isPolyTime_dst hd))))
      have hcon : ComputableInPolyTime
          (fun c : β → γ => fun a : Fin (T' + 1) → β => (a ∘ j.succAbove, c (a j)))
          (encPi encG) (encPi (encPair (encPi encB) encG)) := .of_finite _
      exact Edge.isPolyTime_mk hsrc hdst (hcon.comp (Edge.isPolyTime_constraint hd))
    have hmap : ComputableInPolyTime
        (fun q : (ℕ × Graph (β → γ)) × (Fin T' → ℕ) => q.1.2.edges.map (smoothEdge j q.2))
        (encPair encIn (encVecUnary T')) (encList encEdgeOut) :=
      ComputableInPolyTime.mapWithInput
        (Graph.isPolyTime_edges (hH.comp (ComputableInPolyTime.fst _ _))) hedge
    exact ComputableInPolyTime.flatMapWithInput
      ((isPolyTime_tuples_range T').comp hm) hmap
  have hallSlices : ComputableInPolyTime
      (fun p : ℕ × Graph (β → γ) =>
        (List.finRange (T' + 1)).map fun j =>
          (LabelCoverRepetition.tuples T' (List.range p.1)).flatMap fun u_rest =>
            p.2.edges.map (smoothEdge j u_rest))
      encIn (encList (encList encEdgeOut)) :=
    ComputableInPolyTime.mapConst (List.finRange (T' + 1)) fun j _ => hslice j
  have hedges : ComputableInPolyTime
      (fun p : ℕ × Graph (β → γ) => (smoothDropOne T' p.1 p.2).edges)
      encIn (encList encEdgeOut) := by
    have h := (ComputableInPolyTime.flatten encEdgeOut).comp hallSlices
    have heq : (List.flatten ∘ fun p : ℕ × Graph (β → γ) =>
        (List.finRange (T' + 1)).map fun j =>
          (LabelCoverRepetition.tuples T' (List.range p.1)).flatMap fun u_rest =>
            p.2.edges.map (smoothEdge j u_rest)) =
        fun p => (smoothDropOne T' p.1 p.2).edges := funext fun p => by
      change (List.map _ (List.finRange (T' + 1))).flatten = (List.finRange (T' + 1)).flatMap _
      generalize List.finRange (T' + 1) = l
      induction l with
      | nil => rfl
      | cons x xs ih => simp [ih]
    rwa [heq] at h
  exact Graph.isPolyTime_mk hv hedges

/-- Relabel the finite alphabets of a Label Cover instance along equivalences `eL, eR`. -/
private def reindexGraph {β₁ γ₁ β₂ γ₂ : Type} (eL : β₁ ≃ β₂) (eR : γ₁ ≃ γ₂)
    (g : Graph (β₁ → γ₁)) : Graph (β₂ → γ₂) :=
  ⟨g.vertices, g.edges.map fun d => ⟨d.src, d.dst, fun x => eR (d.constraint (eL.symm x))⟩⟩

private theorem wellFormed_reindexGraph {β₁ γ₁ β₂ γ₂ : Type} (eL : β₁ ≃ β₂) (eR : γ₁ ≃ γ₂)
    {g : Graph (β₁ → γ₁)} (hg : g.WellFormed) : (reindexGraph eL eR g).WellFormed := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  exact hg d hd

private theorem isSmooth_reindexGraph {β₁ γ₁ β₂ γ₂ : Type} [DecidableEq γ₁] [DecidableEq γ₂]
    (eL : β₁ ≃ β₂) (eR : γ₁ ≃ γ₂) {η : ℝ} {g : Graph (β₁ → γ₁)} (hg : IsSmooth η g) :
    IsSmooth η (reindexGraph eL eR g) := by
  intro u a b hab
  have hab' : eL.symm a ≠ eL.symm b := fun h => hab (eL.symm.injective h)
  simp only [reindexGraph, List.filter_map, List.length_map]
  have h1 : (g.edges.filter ((fun d : Edge (β₂ → γ₂) =>
      decide (d.src = u ∧ d.constraint a = d.constraint b)) ∘
      fun d => Edge.mk d.src d.dst (fun x => eR (d.constraint (eL.symm x))))) =
      g.edges.filter fun d =>
        decide (d.src = u ∧ d.constraint (eL.symm a) = d.constraint (eL.symm b)) :=
    List.filter_congr fun d _ => by
      rw [Function.comp_apply, decide_eq_decide]
      simp [eR.injective.eq_iff]
  have h2 : (g.edges.filter ((fun d : Edge (β₂ → γ₂) => decide (d.src = u)) ∘
      fun d => Edge.mk d.src d.dst (fun x => eR (d.constraint (eL.symm x))))) =
      g.edges.filter fun d => decide (d.src = u) :=
    List.filter_congr fun d _ => rfl
  rw [h1, h2]
  exact hg u (eL.symm a) (eL.symm b) hab'

private theorem satisfiable_reindexGraph {β₁ γ₁ β₂ γ₂ : Type} [DecidableEq γ₁] [DecidableEq γ₂]
    (eL : β₁ ≃ β₂) (eR : γ₁ ≃ γ₂) {g : Graph (β₁ → γ₁)}
    (hg : (g.toGraph projectionEval).Satisfiable) :
    ((reindexGraph eL eR g).toGraph projectionEval).Satisfiable := by
  obtain ⟨ℓ, r, hℓr⟩ := (satisfiable_toGraph_projectionEval_iff g).mp hg
  refine (satisfiable_toGraph_projectionEval_iff _).mpr ⟨fun u => eL (ℓ u), fun v => eR (r v), ?_⟩
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  simp [hℓr d hd]

private theorem unsatVal_reindexGraph {β₁ γ₁ β₂ γ₂ : Type} [DecidableEq γ₁] [DecidableEq γ₂]
    [Nonempty β₁] [Nonempty γ₁] (eL : β₁ ≃ β₂) (eR : γ₁ ≃ γ₂) (g : Graph (β₁ → γ₁)) :
    (g.toGraph projectionEval).unsatVal ≤
      ((reindexGraph eL eR g).toGraph projectionEval).unsatVal := by
  let : Nonempty β₂ := ⟨eL (Classical.arbitrary β₁)⟩
  let : Nonempty γ₂ := ⟨eR (Classical.arbitrary γ₁)⟩
  refine (ConstraintGraph.le_unsatVal_iff _).2 fun τ => ?_
  let σ : ℕ → β₁ × γ₁ := fun v => (eL.symm (τ v).1, eR.symm (τ v).2)
  have hval := (g.toGraph projectionEval).unsatVal_le σ
  rw [Graph.unsatFrac_toGraph] at hval ⊢
  refine hval.trans (le_of_eq ?_)
  simp only [reindexGraph, List.length_map, List.countP_map]
  congr 1; congr 1
  refine List.countP_congr fun d _ => ?_
  simp only [Function.comp_apply, projectionEval, σ, Bool.not_eq_true',
    decide_eq_false_iff_not, Equiv.eq_symm_apply]

private theorem isPolyTime_reindexGraph {β₁ γ₁ β₂ γ₂ : Type} [Fintype β₁] [Finite γ₁]
    [Fintype β₂] (encG₁ : γ₁ ↪ List Bool) (encG₂ : γ₂ ↪ List Bool)
    (eL : β₁ ≃ β₂) (eR : γ₁ ≃ γ₂) :
    ComputableInPolyTime (reindexGraph eL eR)
      (Graph.encoding (encPi encG₁)) (Graph.encoding (encPi encG₂)) := by
  have hcon : ComputableInPolyTime
      (fun c : β₁ → γ₁ => fun x : β₂ => eR (c (eL.symm x)))
      (encPi encG₁) (encPi encG₂) := .of_finite _
  have hedge : ComputableInPolyTime
      (fun d : Edge (β₁ → γ₁) => Edge.mk d.src d.dst (fun x => eR (d.constraint (eL.symm x))))
      (Edge.encoding (encPi encG₁)) (Edge.encoding (encPi encG₂)) :=
    Edge.isPolyTime_mk (Edge.isPolyTime_src .id') (Edge.isPolyTime_dst .id')
      (hcon.comp (Edge.isPolyTime_constraint .id'))
  exact Graph.isPolyTime_mk (Graph.isPolyTime_vertices .id')
    ((ComputableInPolyTime.map hedge).comp (Graph.isPolyTime_edges .id'))

private theorem exists_complete_list (γ : Type) [Finite γ] : ∃ l : List γ, ∀ x, x ∈ l := by
  let := Fintype.ofFinite γ
  exact ⟨(Finset.univ : Finset γ).toList, fun x => Finset.mem_toList.mpr (Finset.mem_univ x)⟩

/-- Generic reduction from `GapTwoCSP α (1 - ε)` to `SmoothGapLabelCover (Fin L) (Fin R) η 1 δ`
for any finite alphabet `α` with at least two elements. -/
private theorem smoothLabelCover_reducible_of_gapTwoCSP {α : Type} [Fintype α]
    (encA : α ↪ List Bool) (a₀ b₀ : α) (hab : a₀ ≠ b₀) {ε η δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (L R : ℕ), 0 < L ∧ 0 < R ∧
      PromiseProblem.PolyTimeReducible (Graph.encoding (encConstraintTable (α := α)))
        (Graph.encoding (encPi (encFinEnum (Fin R))))
        (GapTwoCSP α (1 - ε)) (SmoothGapLabelCover (Fin L) (Fin R) η 1 δ) := by
  classical
  let : Nonempty α := ⟨a₀⟩
  obtain ⟨T', hT'⟩ := exists_nat_gt (1 / η)
  have hSmoothLe : 1 / ((T' : ℝ) + 1) ≤ η := by
    have hpos : (0 : ℝ) < (T' : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos]
    have h1 : 1 / η < (T' : ℝ) + 1 := by linarith
    have h2 := (div_lt_iff₀ hη).mp h1
    linarith
  obtain ⟨pairs, hpairs⟩ := exists_complete_list (α × α)
  let β₁ := Fin (T' + 1) → α × α
  let γ₁ := (Fin T' → α × α) × α
  let encB₁ : α × α ↪ List Bool := encPair encA encA
  let encG₁ : γ₁ ↪ List Bool := encPair (encPi (Index := Fin T') encB₁) encA
  have hcard : 2 ≤ Fintype.card β₁ * Fintype.card γ₁ := by
    have hβ : 2 ≤ Fintype.card β₁ := by
      have : Nonempty (Fin (T' + 1)) := ⟨0⟩
      have hne : (fun _ : Fin (T' + 1) => (a₀, a₀)) ≠ (fun _ => (b₀, b₀)) := fun h =>
        hab (congrArg Prod.fst (congrFun h 0))
      exact Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
    have hγ : 1 ≤ Fintype.card γ₁ :=
      Fintype.card_pos_iff.mpr ⟨(fun _ => (a₀, a₀), a₀)⟩
    exact hβ.trans (Nat.le_mul_of_pos_right _ hγ)
  let c : ℝ := 1 - (ε / 2) ^ 3 / 6000
  have hc0 : 0 < c := by
    have h1 : (ε / 2) ^ 3 < 1 := by
      have hhalf : ε / 2 < 1 := by linarith
      have hpos : 0 < ε / 2 := by positivity
      nlinarith [sq_nonneg (ε / 2)]
    dsimp [c]; linarith
  have hc1 : c < 1 := by
    have : 0 < (ε / 2) ^ 3 / 6000 := by positivity
    dsimp [c]; linarith
  have hlog : 0 < Real.logb 2 (Fintype.card β₁ * Fintype.card γ₁ : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hcard)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ hc1
  obtain ⟨k, hk⟩ := exists_nat_gt ((N + 1 : ℝ) * Real.logb 2 (Fintype.card β₁ * Fintype.card γ₁))
  have hkpos : 1 ≤ k := by
    have : (0 : ℝ) < (N + 1 : ℝ) * Real.logb 2 (Fintype.card β₁ * Fintype.card γ₁) := by
      positivity
    have : (0 : ℝ) < k := this.trans hk
    exact_mod_cast this
  let L := Fintype.card (Fin k → β₁)
  let R := Fintype.card (Fin k → γ₁)
  let eL : (Fin k → β₁) ≃ Fin L := Fintype.equivFin (Fin k → β₁)
  let eR : (Fin k → γ₁) ≃ Fin R := Fintype.equivFin (Fin k → γ₁)
  have hLpos : 0 < L := Fintype.card_pos_iff.mpr ⟨fun _ _ => (a₀, a₀)⟩
  have hRpos : 0 < R := Fintype.card_pos_iff.mpr ⟨fun _ => (fun _ => (a₀, a₀), a₀)⟩
  let : Nonempty (Fin L) := ⟨⟨0, hLpos⟩⟩
  let : Nonempty (Fin R) := ⟨⟨0, hRpos⟩⟩
  refine ⟨L, R, hLpos, hRpos, ?_⟩
  let red (g : Graph (α → α → Bool)) : Graph (Fin L → Fin R) :=
    let g₁ := Graph.deloop g
    let m := regLeftCount pairs g₁
    let H := regReduce pairs a₀ b₀ g₁
    let S := smoothDropOne T' m H
    reindexGraph eL eR (LabelCoverRepetition.pow k S)
  have hpoly : ComputableInPolyTime red (Graph.encoding (encConstraintTable (α := α)))
      (Graph.encoding (encPi (encFinEnum (Fin R)))) := by
    have hstep1 : ComputableInPolyTime
        (fun g : Graph (α → α → Bool) =>
          (regLeftCount pairs (Graph.deloop g), regReduce pairs a₀ b₀ (Graph.deloop g)))
        (Graph.encoding (encConstraintTable (α := α)))
        (encPair encUnary (Graph.encoding (encPi (Index := α × α) encA))) :=
      ((isPolyTime_regLeftCount pairs).comp Graph.isPolyTime_deloop).prod
        ((isPolyTime_regReduce pairs a₀ b₀ encA).comp Graph.isPolyTime_deloop)
    have hstep2 := (isPolyTime_smoothDropOne encB₁ encA T').comp hstep1
    have hstep3 := (LabelCoverRepetition.isPolyTime_pow encG₁ k).comp hstep2
    exact (isPolyTime_reindexGraph (encPi (Index := Fin k) encG₁)
      (encFinEnum (Fin R)) eL eR).comp hstep3
  have hwf_smooth : ∀ g : Graph (α → α → Bool), (red g).WellFormed ∧ IsSmooth η (red g) := by
    intro g
    set g₁ := Graph.deloop g
    set m := regLeftCount pairs g₁
    set H := regReduce pairs a₀ b₀ g₁
    set S := smoothDropOne T' m H
    have hsmS : IsSmooth (1 / (T' + 1 : ℝ)) S :=
      isSmooth_smoothDropOne T' m (fun d hd => regReduce_src_lt pairs a₀ b₀ g₁ hd)
        (fun u hu => regReduce_left_deg pairs a₀ b₀ g₁ hu)
    have hsmP : IsSmooth (1 / (T' + 1 : ℝ)) (LabelCoverRepetition.pow k S) :=
      isSmooth_pow (by positivity) hsmS hkpos
    exact ⟨wellFormed_reindexGraph eL eR (LabelCoverRepetition.wellFormed_pow k
        (wellFormed_smoothDropOne T' m H)),
      fun u a b hab => (isSmooth_reindexGraph eL eR hsmP u a b hab).trans
        (mul_le_mul_of_nonneg_right hSmoothLe (Nat.cast_nonneg _))⟩
  refine ⟨red, hpoly, fun g hg => ?_, fun g hg => ?_⟩
  · have hsatR : ((red g).toGraph projectionEval).Satisfiable :=
      satisfiable_reindexGraph eL eR (LabelCoverRepetition.satisfiable_pow k
        (satisfiable_smoothDropOne T' _ (satisfiable_regReduce pairs hpairs a₀ b₀
          ((Graph.satisfiable_deloop_iff g).mpr (mem_yes_GapTwoCSP.mp hg)))))
    rw [SmoothGapLabelCover, PromiseProblem.yes_restrict]
    refine ⟨?_, hwf_smooth g⟩
    rw [GapLabelCover, PromiseProblem.mem_yes_gapMax,
      (ConstraintGraph.unsatVal_eq_zero_iff _).mpr hsatR]
    norm_num
  · set g₁ := Graph.deloop g
    set m := regLeftCount pairs g₁
    set H := regReduce pairs a₀ b₀ g₁
    set S := smoothDropOne T' m H
    have hno := (mem_no_GapTwoCSP (by linarith)).mp hg
    have hgapH : ε / 2 ≤ (H.toGraph projectionEval).unsatVal := by
      have h1 := half_unsatVal_le_regReduce pairs a₀ b₀ hab g₁
      rw [Graph.unsatVal_deloop] at h1
      linarith
    have hm_pos : 0 < m := by
      dsimp only [m, regLeftCount]
      split_ifs
      · omega
      · by_contra h0
        have hsat : (g₁.toGraph id).Satisfiable :=
          ⟨fun _ => a₀, fun i => False.elim (h0 (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))⟩
        have hval0 : (g₁.toGraph id).unsatVal = 0 :=
          (ConstraintGraph.unsatVal_eq_zero_iff _).mpr hsat
        rw [Graph.unsatVal_deloop] at hval0
        linarith
    have hgapS : ε / 2 ≤ (S.toGraph projectionEval).unsatVal :=
      hgapH.trans (unsatVal_le_smoothDropOne T' m hm_pos H)
    have hparS : S.NoParallelEdges :=
      noParallelEdges_smoothDropOne T' m (noParallelEdges_regReduce pairs a₀ b₀
        (Graph.isLoopless_deloop g))
    have hpow := LabelCoverRepetition.one_sub_unsatVal_pow_le hparS hcard (ε := ε / 2)
      hgapS k
    have hvalR : 1 - ((red g).toGraph projectionEval).unsatVal ≤
        1 - ((LabelCoverRepetition.pow k S).toGraph projectionEval).unsatVal := by
      have := unsatVal_reindexGraph eL eR (LabelCoverRepetition.pow k S)
      linarith
    have hexp_le : c ^ ((k : ℝ) / Real.logb 2 (Fintype.card β₁ * Fintype.card γ₁)) ≤ δ := by
      have hratio : (N + 1 : ℝ) ≤ (k : ℝ) / Real.logb 2 (Fintype.card β₁ * Fintype.card γ₁) :=
        (le_div_iff₀ hlog).mpr hk.le
      calc c ^ ((k : ℝ) / Real.logb 2 (Fintype.card β₁ * Fintype.card γ₁))
          ≤ c ^ (N + 1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le hratio
        _ = c ^ (N + 1) := by rw [← Real.rpow_natCast]; push_cast; rfl
        _ ≤ c ^ N := pow_le_pow_of_le_one hc0.le hc1.le (Nat.le_succ N)
        _ ≤ δ := hN.le
    rw [SmoothGapLabelCover, PromiseProblem.no_restrict]
    refine ⟨?_, hwf_smooth g⟩
    rw [GapLabelCover, PromiseProblem.mem_no_gapMax]
    exact ⟨hvalR.trans (hpow.trans hexp_le), by simpa using hδ1⟩

end Helpers

/-! ### Main Smooth Label Cover NP-hardness theorem -/

/-- **Smooth Label Cover is NP-hard** for every smoothness `η > 0` and soundness `0 < δ < 1`:
there exist finite label alphabets `Fin L` and `Fin R` (`0 < L`, `0 < R`) such that
`SmoothGapLabelCover (Fin L) (Fin R) η 1 δ` is NP-hard. -/
theorem exists_smoothLabelCover_npHard {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (L R : ℕ), 0 < L ∧ 0 < R ∧
      PromiseProblem.NPHard (Graph.encoding (encPi (encFinEnum (Fin R))))
        (SmoothGapLabelCover (Fin L) (Fin R) η 1 δ) := by
  let α := Bool × (Fin 6 → Bool)
  let encA : α ↪ List Bool := encPair encBool (encPi (Index := Fin 6) encBool)
  let a₀ : α := (false, fun _ => false)
  let b₀ : α := (true, fun _ => false)
  have hab : a₀ ≠ b₀ := fun h => Bool.false_ne_true (congrArg Prod.fst h)
  obtain ⟨L, R, hL, hR, hred⟩ := smoothLabelCover_reducible_of_gapTwoCSP encA a₀ b₀ hab
    (ε := 1 / 2 ^ 61) (by norm_num) (by norm_num) hη hδ hδ1
  exact ⟨L, R, hL, hR, GapTwoCSP_npHard.trans hred⟩

end CslibFrontier.Computability.PCP.Approximation.LabelCover

end
