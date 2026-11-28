module

public import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.TowerTable.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.PCP.DegreeReduction
import CslibFrontier.Computability.PCP.Encoded.Constraints
import CslibFrontier.Computability.PCP.Encoded.DegreeReduction
import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
import CslibFrontier.Foundations.Combinatorics.Expander.Reindex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of Bounded-Occurrence MAX-E3LIN-2

This module establishes optimal NP-hardness with imperfect completeness for bounded-occurrence
systems of three-variable parity equations over distinct variables (`GapBoundedOccThreeXOR`).
For every `0 < δ` and `0 < ε` with `1 / 2 + ε < 1 - δ`, there exists a constant occurrence bound
`d_occ ≥ 1` such that distinguishing nonempty 3-XOR instances where every variable appears in at
most `d_occ` equations, of value at least `1 - δ` from those of value at most `1 / 2 + ε`, is
NP-hard.

The proof composes `Cslib.Complexity.GapTwoCSP_npHard` with executable expander degree reduction
(`Cslib.PCP.Encoded.Graph.degreeReduce` via `Cslib.RotationMap.arithmeticExpander`), constraint
table tabulation, loop removal, incidence Label Cover, parallel repetition, and the folded Long
Code reduction (`Cslib.PCP.Hastad.Reduction.reduce`), tracking per-vertex in-degree and out-degree
bounds across every stage.

## Main definitions

* `CslibFrontier.Complexity.GapBoundedOccThreeXOR`: bounded-occurrence MAX-E3LIN-2 promise problem
  on nonempty systems of distinct 3-variable parity equations.

## Main results

* `CslibFrontier.Complexity.mem_yes_GapBoundedOccThreeXOR`,
  `CslibFrontier.Complexity.mem_no_GapBoundedOccThreeXOR`: yes/no instance characterizations.
* `CslibFrontier.Complexity.GapBoundedOccThreeXOR_npHard`: NP-hardness of
  `GapBoundedOccThreeXOR d_occ (1 - δ) (1 / 2 + ε)` for some constant `d_occ ≥ 1`.
-/

public section

noncomputable section

namespace CslibFrontier.Complexity

open Finset Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Cslib.PCP.Hastad Cslib.PCP.Hastad.Reduction
  Cslib.Complexity Cslib.RotationMap Turing.MultiTapeTM

/-! ### 1. Bounded-Occurrence 3-XOR Promise Problem -/

/-- Bounded-occurrence MAX-E3LIN-2 promise problem: nonempty systems `F : CSP Bool ℕ` of
three-variable parity equations over distinct variables in which every variable `v : ℕ` appears in
at most `d_occ` equations, separating value `≥ c` from value `≤ s`. -/
@[expose] def GapBoundedOccThreeXOR (d_occ : ℕ) (c s : ℝ) : PromiseProblem (CSP Bool ℕ) :=
  (GapExactThreeLin c s).restrict
    {F | 0 < F.length ∧ ∀ v : ℕ, F.countP (fun e ↦ decide (v ∈ e.scope)) ≤ d_occ}

/-- Characterization of yes-instances of `GapBoundedOccThreeXOR`. -/
theorem mem_yes_GapBoundedOccThreeXOR {d_occ : ℕ} {c s : ℝ} {F : CSP Bool ℕ} :
    F ∈ (GapBoundedOccThreeXOR d_occ c s).yes ↔
      (0 < F.length ∧ ∀ v : ℕ, F.countP (fun e ↦ decide (v ∈ e.scope)) ≤ d_occ) ∧
      (∀ e ∈ F, e.scope.length = 3 ∧ e.scope.Nodup) ∧
      c ≤ 1 - F.unsatVal CSP.paritySem := by
  simp only [GapBoundedOccThreeXOR, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    mem_yes_GapExactThreeLin, Set.mem_ofPred_eq]
  tauto

/-- Characterization of no-instances of `GapBoundedOccThreeXOR`. -/
theorem mem_no_GapBoundedOccThreeXOR {d_occ : ℕ} {c s : ℝ} (hsc : s < c) {F : CSP Bool ℕ} :
    F ∈ (GapBoundedOccThreeXOR d_occ c s).no ↔
      (0 < F.length ∧ ∀ v : ℕ, F.countP (fun e ↦ decide (v ∈ e.scope)) ≤ d_occ) ∧
      (∀ e ∈ F, e.scope.length = 3 ∧ e.scope.Nodup) ∧
      1 - F.unsatVal CSP.paritySem ≤ s := by
  simp only [GapBoundedOccThreeXOR, PromiseProblem.no_restrict, Set.mem_inter_iff,
    mem_no_GapExactThreeLin hsc, Set.mem_ofPred_eq]
  tauto

/-! ### 2. Bounded-Degree Binary CSP via Executable Expander Degree Reduction -/

private abbrev DinurAlpha := Bool × (Fin 6 → Bool)
private abbrev DinurLabel := AffinePlaneFamilyLabel (ZMod 257) 257

private def allList (α : Type*) [Fintype α] : List α :=
  (Finset.univ : Finset α).toList

private theorem allList_nodup (α : Type*) [Fintype α] : (allList α).Nodup :=
  Finset.nodup_toList _

private theorem mem_allList {α : Type*} [Fintype α] (a : α) : a ∈ allList α :=
  Finset.mem_toList.mpr (Finset.mem_univ a)

private def degreeReduceTable (g : Graph (DinurAlpha → DinurAlpha → Bool)) :
    Graph (DinurAlpha → DinurAlpha → Bool) :=
  (g.degreeReduce (fun _ _ ↦ true) arithmeticExpanderRotate
    (allList DinurLabel)).mapConstraints (Graph.degreeReduceEval id)

private theorem isPolyTime_degreeReduceTable :
    ComputableInPolyTime degreeReduceTable
      (Graph.encoding encConstraintTable) (Graph.encoding encConstraintTable) := by
  have hcost := polytime_arithmeticExpanderRotate (encFinite DinurLabel)
  have hdeg := Graph.isPolyTime_degreeReduce (C := DinurAlpha → DinurAlpha → Bool)
    (enc := encConstraintTable) (labelEncoding := encFinite DinurLabel)
    (fun _ _ ↦ true) (allList DinurLabel) arithmeticExpanderRotate hcost
  have htab : ComputableInPolyTime
      (Graph.degreeReduceEval (α := DinurAlpha) (id : (DinurAlpha → DinurAlpha → Bool) → _))
      (Graph.encDegreeReduceConstraint encConstraintTable) encConstraintTable :=
    Graph.isPolyTime_constraintTable
      (Graph.isPolyTime_degreeReduceEval
        (Graph.isPolyTime_constraintTableEval (encPair encBool (encPi encBool))))
  exact Graph.isPolyTime_mapConstraints hdeg htab

private theorem list_countP_eq_card_fin {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (Finset.univ.filter fun i : Fin l.length ↦ p (l.get i) = true).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, ih]
    have hsplit :
        (Finset.univ.filter fun i : Fin (a :: t).length ↦ p ((a :: t).get i) = true).card =
          (if p a = true then 1 else 0) +
            (Finset.univ.filter fun i : Fin t.length ↦ p (t.get i) = true).card := by
      rw [Finset.card_filter]
      change (∑ i : Fin (t.length + 1), if p ((a :: t).get i) = true then 1 else 0) = _
      rw [Fin.sum_univ_succ]
      simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, ← Finset.card_filter]
      rfl
    rw [hsplit]
    cases p a <;> simp [Nat.add_comm]

private theorem degreeReduceTable_degree_le (g : Graph (DinurAlpha → DinurAlpha → Bool))
    (v : ℕ) :
    (degreeReduceTable g).edges.countP (fun d ↦ decide (d.src = v)) ≤
      1 + Fintype.card DinurLabel ∧
    (degreeReduceTable g).edges.countP (fun d ↦ decide (d.dst = v)) ≤
      1 + Fintype.card DinurLabel := by
  classical
  let g1 := g.degreeReduce (fun _ _ ↦ true) arithmeticExpanderRotate (allList DinurLabel)
  let R := (g.toGraph id).degreeReduce
    (g.cloudFamily id (fun _ _ ↦ true) arithmeticExpander)
  let e := (g.degreeReduceEnumeration (fun _ _ ↦ true) arithmeticExpanderRotate
    (allList DinurLabel) (allList_nodup DinurLabel) mem_allList).equiv
  have htoG := g.toGraph_degreeReduce id (fun _ _ ↦ true) arithmeticExpander
    arithmeticExpanderRotate arithmeticExpanderRotate_eq (allList DinurLabel)
    (allList_nodup DinurLabel) mem_allList
  have hsrc_eq (i : Fin g1.edges.length) :
      (g1.edges.get i).src = Graph.halfEdgeNumber ((e i).1.1.val, (e i).1.2) := by
    have h := congrFun (congrArg ConstraintGraph.src htoG) i
    simpa [Graph.toGraph, ConstraintGraph.comap, ConstraintGraph.map,
      RegularConstraintGraph.toConstraintGraph] using h
  have hdst_eq (i : Fin g1.edges.length) :
      (g1.edges.get i).dst =
        Graph.halfEdgeNumber ((R.graph.neighbor (e i).1 (e i).2).1.val,
          (R.graph.neighbor (e i).1 (e i).2).2) := by
    have h := congrFun (congrArg ConstraintGraph.dst htoG) i
    simpa [Graph.toGraph, ConstraintGraph.comap, ConstraintGraph.map,
      RegularConstraintGraph.toConstraintGraph, R] using h
  have hcardL : Fintype.card (Unit ⊕ DinurLabel) = 1 + Fintype.card DinurLabel := by
    simp [Fintype.card_sum]
  have hsrc_cnt : (degreeReduceTable g).edges.countP (fun d ↦ decide (d.src = v)) =
      g1.edges.countP (fun d ↦ decide (d.src = v)) := by
    simp [degreeReduceTable, g1, Graph.mapConstraints, List.countP_map, Function.comp_def]
  have hdst_cnt : (degreeReduceTable g).edges.countP (fun d ↦ decide (d.dst = v)) =
      g1.edges.countP (fun d ↦ decide (d.dst = v)) := by
    simp [degreeReduceTable, g1, Graph.mapConstraints, List.countP_map, Function.comp_def]
  rw [hsrc_cnt, hdst_cnt, list_countP_eq_card_fin, list_countP_eq_card_fin, ← hcardL]
  constructor
  · rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun i : (Finset.univ.filter fun i : Fin g1.edges.length ↦
        decide ((g1.edges.get i).src = v) = true) ↦ (e i.1).2) ?_
    intro i₁ i₂ hEq
    have h1 : (g1.edges.get i₁.1).src = v := of_decide_eq_true (Finset.mem_filter.mp i₁.2).2
    have h2 : (g1.edges.get i₂.1).src = v := of_decide_eq_true (Finset.mem_filter.mp i₂.2).2
    rw [hsrc_eq i₁.1] at h1
    rw [hsrc_eq i₂.1] at h2
    have hp1 : (e i₁.1).1 = (e i₂.1).1 := Graph.halfEdgeNumber_fin_injective _ (h1.trans h2.symm)
    exact Subtype.ext (e.injective (Prod.ext hp1 hEq))
  · rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun i : (Finset.univ.filter fun i : Fin g1.edges.length ↦
        decide ((g1.edges.get i).dst = v) = true) ↦ (R.graph.rot (e i.1)).2) ?_
    intro i₁ i₂ hEq
    have h1 : (g1.edges.get i₁.1).dst = v := of_decide_eq_true (Finset.mem_filter.mp i₁.2).2
    have h2 : (g1.edges.get i₂.1).dst = v := of_decide_eq_true (Finset.mem_filter.mp i₂.2).2
    rw [hdst_eq i₁.1] at h1
    rw [hdst_eq i₂.1] at h2
    have hp1 : R.graph.neighbor (e i₁.1).1 (e i₁.1).2 = R.graph.neighbor (e i₂.1).1 (e i₂.1).2 :=
      Graph.halfEdgeNumber_fin_injective _ (h1.trans h2.symm)
    have hrot : R.graph.rot (e i₁.1) = R.graph.rot (e i₂.1) := Prod.ext hp1 hEq
    have heq : e i₁.1 = e i₂.1 := by
      have := congrArg R.graph.rot hrot
      simpa [Cslib.RotationMap.rot_rot] using this
    exact Subtype.ext (e.injective heq)

private theorem degreeReduceTable_semantics (g : Graph (DinurAlpha → DinurAlpha → Bool)) :
    (((degreeReduceTable g).toGraph id).Satisfiable ↔ (g.toGraph id).Satisfiable) ∧
    min 1 ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * Fintype.card DinurLabel) /
        (2 * (1 + Fintype.card DinurLabel)) * (g.toGraph id).unsatVal ≤
      ((degreeReduceTable g).toGraph id).unsatVal := by
  let g1 := g.degreeReduce (fun _ _ ↦ true) arithmeticExpanderRotate (allList DinurLabel)
  have hμ : (1 - 9 / (400 * (257 : ℝ) ^ 16)) < 1 := by norm_num
  have hgap : ∀ n : ℕ, (arithmeticExpander n).spectralExpansion ≤
      1 - 9 / (400 * (257 : ℝ) ^ 16) :=
    fun n ↦ spectralExpansion_arithmeticExpander_le n
  have hcloud : ∀ v : ℕ,
      (g.cloudFamily id (fun _ _ ↦ true) arithmeticExpander v).spectralExpansion ≤
        1 - 9 / (400 * (257 : ℝ) ^ 16) := by
    intro v
    simpa only [Graph.cloudFamily, Cslib.RotationMap.spectralExpansion_reindex] using
      hgap (g.cloud (fun _ _ ↦ true) v).length
  constructor
  · rw [degreeReduceTable, Graph.satisfiable_mapConstraints_iff]
    change (g1.toGraph (Graph.degreeReduceEval id)).Satisfiable ↔ _
    rw [Graph.satisfiable_degreeReduce_iff g id (fun _ _ ↦ true) arithmeticExpander
      arithmeticExpanderRotate arithmeticExpanderRotate_eq (allList DinurLabel)
      (allList_nodup DinurLabel) mem_allList]
    exact ConstraintGraph.satisfiable_degreeReduce_iff _ hμ hcloud
  · rw [degreeReduceTable, Graph.unsatVal_mapConstraints]
    change _ ≤ (g1.toGraph (Graph.degreeReduceEval id)).unsatVal
    exact Graph.le_unsatVal_degreeReduce g id (fun _ _ ↦ true) arithmeticExpander
      arithmeticExpanderRotate arithmeticExpanderRotate_eq (allList DinurLabel)
      (allList_nodup DinurLabel) mem_allList _ hgap

/-! ### 3. Degree Tracking Through Deloop, Incidence, Repetition, and Folded Long Code -/

private theorem countP_le_countP_of_imp {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    have ht := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ht.trans (Nat.le_add_right _ _)
    · have hq := h a (List.mem_cons_self ..) hp
      simp only [hq, ↓reduceIte]
      omega

private theorem deloop_degree_le {α : Type} (g : Graph (α → α → Bool)) {D : ℕ}
    (hsrc : ∀ v, g.edges.countP (fun d ↦ decide (d.src = v)) ≤ D)
    (hdst : ∀ v, g.edges.countP (fun d ↦ decide (d.dst = v)) ≤ D) (v : ℕ) :
    (Graph.deloop g).edges.countP (fun d ↦ decide (d.src = v)) ≤ D ∧
    (Graph.deloop g).edges.countP (fun d ↦ decide (d.dst = v)) ≤ D := by
  simp only [Graph.deloop, List.countP_map]
  constructor
  · refine (countP_le_countP_of_imp g.edges fun d _ hd ↦ ?_).trans (hsrc (v / 2))
    simp only [Function.comp_apply, decide_eq_true_eq] at hd ⊢
    unfold Graph.deloopEdge at hd
    split at hd <;> simp only at hd <;> omega
  · refine (countP_le_countP_of_imp g.edges fun d _ hd ↦ ?_).trans (hdst (v / 2))
    simp only [Function.comp_apply, decide_eq_true_eq] at hd ⊢
    unfold Graph.deloopEdge at hd
    split at hd
    · rename_i heq
      have hsd : d.src = d.dst := by simpa using heq
      simp only at hd; omega
    · simp only at hd; omega

private theorem incidence_degree_le {α : Type} (pairs : List (α × α)) (a b : α)
    (g : Graph (α → α → Bool)) {D : ℕ} (hD : 1 ≤ D)
    (hsrc : ∀ v, g.edges.countP (fun d ↦ decide (d.src = v)) ≤ D)
    (hdst : ∀ v, g.edges.countP (fun d ↦ decide (d.dst = v)) ≤ D) (v : ℕ) :
    (LabelCoverIncidence.reduce pairs a b g).edges.countP (fun d ↦ decide (d.src = v)) ≤ 2 ∧
    (LabelCoverIncidence.reduce pairs a b g).edges.countP (fun d ↦ decide (d.dst = v)) ≤ 2 * D := by
  unfold LabelCoverIncidence.reduce
  split_ifs
  · simp only [LabelCoverIncidence.contradiction, List.countP_cons, List.countP_nil]
    split_ifs <;> omega
  · simp only [LabelCoverIncidence.incidence, List.countP_flatMap, LabelCoverIncidence.block,
      List.countP_cons, List.countP_nil, Function.comp_def]
    constructor
    · have hsum : (g.edges.zipIdx.map fun p ↦
          (if decide (p.2 = v) then 1 else 0) + (if decide (p.2 = v) then 1 else 0)).sum =
          2 * (List.range g.edges.length).countP (fun i ↦ decide (i = v)) := by
        have h1 : ∀ l : List (Edge (α → α → Bool) × ℕ),
            (l.map fun p ↦ (if decide (p.2 = v) then 1 else 0) +
              (if decide (p.2 = v) then 1 else 0)).sum =
            2 * (l.map Prod.snd).countP (fun i ↦ decide (i = v)) := by
          intro l
          induction l with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
            by_cases hx : x.2 = v
            · simp [hx]; omega
            · simp [hx]
        rw [h1, List.zipIdx_map_snd, List.range'_eq_map_range]
        simp
      have hcnt1 : (List.range g.edges.length).countP (fun i ↦ decide (i = v)) ≤ 1 := by
        rw [list_countP_eq_card_fin]
        calc (Finset.univ.filter fun i : Fin (List.range g.edges.length).length ↦
                decide ((List.range g.edges.length).get i = v) = true).card
            ≤ (Finset.univ.filter fun i : Fin g.edges.length ↦ i.1 = v).card := by
              refine Finset.card_le_card_of_injOn
                (fun i ↦ ⟨i.1, by simpa using i.2⟩)
                (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have h := of_decide_eq_true (Finset.mem_filter.mp hi).2
                  simpa [List.get_eq_getElem] using h⟩)
                (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          _ ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
              Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      have heq : (g.edges.zipIdx.map fun p ↦
          0 + (if decide (p.2 = v) then 1 else 0) + (if decide (p.2 = v) then 1 else 0)).sum =
          (g.edges.zipIdx.map fun p ↦
            (if decide (p.2 = v) then 1 else 0) + (if decide (p.2 = v) then 1 else 0)).sum := by
        congr 1; exact List.map_congr_left fun _ _ ↦ by omega
      rw [heq, hsum]; omega
    · have hsum : ∀ l : List (Edge (α → α → Bool) × ℕ),
          (l.map fun p ↦ 0 + (if decide (p.1.dst = v) then 1 else 0) +
            (if decide (p.1.src = v) then 1 else 0)).sum =
          (l.map Prod.fst).countP (fun d ↦ decide (d.src = v)) +
            (l.map Prod.fst).countP (fun d ↦ decide (d.dst = v)) := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
          by_cases h1 : x.1.src = v <;> by_cases h2 : x.1.dst = v <;> simp [h1, h2] <;> omega
      rw [hsum, List.zipIdx_map_fst]
      have := hsrc v
      have := hdst v
      omega

private theorem pow_degree_le {β γ : Type} (k : ℕ) (g : Graph (β → γ)) {D_L D_R : ℕ}
    (hsrc : ∀ u, g.edges.countP (fun d ↦ decide (d.src = u)) ≤ D_L)
    (hdst : ∀ v, g.edges.countP (fun d ↦ decide (d.dst = v)) ≤ D_R) (w : ℕ) :
    (LabelCoverRepetition.pow k g).edges.countP (fun d ↦ decide (d.src = w)) ≤ D_L ^ k ∧
    (LabelCoverRepetition.pow k g).edges.countP (fun d ↦ decide (d.dst = w)) ≤ D_R ^ k := by
  classical
  simp only [LabelCoverRepetition.edges_pow, List.countP_map, Function.comp_def,
    LabelCoverRepetition.countP_tuples]
  constructor
  · let S (j : Fin k) : Finset (Fin g.edges.length) :=
      Finset.univ.filter fun i ↦ (g.edges.get i).src = LabelCoverRepetition.tupleDecode k w j
    have hsub :
        (Finset.univ.filter fun t : Fin k → Fin g.edges.length ↦
          decide ((LabelCoverRepetition.repEdge fun i ↦ g.edges.get (t i)).src = w) = true) ⊆
        Fintype.piFinset S := by
      intro t ht
      have hcode : LabelCoverRepetition.tupleCode k (fun i ↦ (g.edges.get (t i)).src) = w :=
        of_decide_eq_true (Finset.mem_filter.mp ht).2
      rw [Fintype.mem_piFinset]
      intro j
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have := congrFun (congrArg (LabelCoverRepetition.tupleDecode k) hcode) j
      simpa [LabelCoverRepetition.tupleDecode_tupleCode] using this
    calc _ ≤ (Fintype.piFinset S).card := Finset.card_le_card hsub
      _ = ∏ j : Fin k, (S j).card := Fintype.card_piFinset S
      _ ≤ ∏ _j : Fin k, D_L := by
          refine Finset.prod_le_prod fun j _ ↦ ?_
          have hcnt := hsrc (LabelCoverRepetition.tupleDecode k w j)
          rw [list_countP_eq_card_fin] at hcnt
          simpa [S] using hcnt
      _ = D_L ^ k := by simp
  · let S (j : Fin k) : Finset (Fin g.edges.length) :=
      Finset.univ.filter fun i ↦ (g.edges.get i).dst = LabelCoverRepetition.tupleDecode k w j
    have hsub :
        (Finset.univ.filter fun t : Fin k → Fin g.edges.length ↦
          decide ((LabelCoverRepetition.repEdge fun i ↦ g.edges.get (t i)).dst = w) = true) ⊆
        Fintype.piFinset S := by
      intro t ht
      have hcode : LabelCoverRepetition.tupleCode k (fun i ↦ (g.edges.get (t i)).dst) = w :=
        of_decide_eq_true (Finset.mem_filter.mp ht).2
      rw [Fintype.mem_piFinset]
      intro j
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have := congrFun (congrArg (LabelCoverRepetition.tupleDecode k) hcode) j
      simpa [LabelCoverRepetition.tupleDecode_tupleCode] using this
    calc _ ≤ (Fintype.piFinset S).card := Finset.card_le_card hsub
      _ = ∏ j : Fin k, (S j).card := Fintype.card_piFinset S
      _ ≤ ∏ _j : Fin k, D_R := by
          refine Finset.prod_le_prod fun j _ ↦ ?_
          have hcnt := hdst (LabelCoverRepetition.tupleDecode k w j)
          rw [list_countP_eq_card_fin] at hcnt
          simpa [S] using hcnt
      _ = D_R ^ k := by simp

private theorem length_edgeEquations_le {β γ : Type} [Fintype β] {m : ℕ}
    (T : Tables β γ m) (d : Edge (β → γ)) :
    (edgeEquations T d).length ≤
      T.rightQueries.length * T.noiseDigits.length * T.leftQueries.length := by
  simp only [edgeEquations, List.length_flatMap, List.length_map]
  have h1 : ∀ f ∈ T.rightQueries,
      ((T.noiseDigits.filter fun r ↦ decide (f ∘ d.constraint ≠ noiseMask r)).map
        fun _ ↦ T.leftQueries.length).sum ≤ T.noiseDigits.length * T.leftQueries.length := by
    intro f _
    rw [List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)
  calc (T.rightQueries.map fun f ↦
          ((T.noiseDigits.filter fun r ↦ decide (f ∘ d.constraint ≠ noiseMask r)).map
            fun _ ↦ T.leftQueries.length).sum).sum
      ≤ (T.rightQueries.map fun _ ↦ T.noiseDigits.length * T.leftQueries.length).sum := by
        have haux : ∀ l : List (γ → Bool),
            (∀ f ∈ l, ((T.noiseDigits.filter fun r ↦ decide (f ∘ d.constraint ≠ noiseMask r)).map
              fun _ ↦ T.leftQueries.length).sum ≤ T.noiseDigits.length * T.leftQueries.length) →
            (l.map fun f ↦
              ((T.noiseDigits.filter fun r ↦ decide (f ∘ d.constraint ≠ noiseMask r)).map
                fun _ ↦ T.leftQueries.length).sum).sum ≤
            (l.map fun _ ↦ T.noiseDigits.length * T.leftQueries.length).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons f fs ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (hl f (List.mem_cons_self ..))
              (ih fun f' hf' ↦ hl f' (List.mem_cons_of_mem f hf'))
        exact haux T.rightQueries h1
    _ = T.rightQueries.length * (T.noiseDigits.length * T.leftQueries.length) := by
        rw [List.map_const', List.sum_replicate, smul_eq_mul]
    _ = T.rightQueries.length * T.noiseDigits.length * T.leftQueries.length := by ring

private theorem reduce_occ_le {β γ : Type} [Fintype β] {m : ℕ}
    (T : Tables β γ m) (g : Graph (β → γ)) {D : ℕ}
    (hsrc : ∀ u, g.edges.countP (fun d ↦ decide (d.src = u)) ≤ D)
    (hdst : ∀ v, g.edges.countP (fun d ↦ decide (d.dst = v)) ≤ D) (v : ℕ) :
    (reduce T g).countP (fun e ↦ decide (v ∈ e.scope)) ≤
      max 1 (D * (T.rightQueries.length * T.noiseDigits.length * T.leftQueries.length)) := by
  set E_edge := T.rightQueries.length * T.noiseDigits.length * T.leftQueries.length
  by_cases hg : g.edges = []
  · rw [reduce_of_edges_nil T hg, List.countP_cons, List.countP_nil]
    split_ifs <;> omega
  · rw [reduce_of_edges_ne_nil T hg, List.countP_flatMap]
    refine le_trans ?_ (le_max_right 1 _)
    have hsum_le (p : Edge (β → γ) → Bool)
        (hzero : ∀ d ∈ g.edges, p d = false →
          (edgeEquations T d).countP (fun e ↦ decide (v ∈ e.scope)) = 0) :
        (g.edges.map fun d ↦ (edgeEquations T d).countP (fun e ↦ decide (v ∈ e.scope))).sum ≤
          g.edges.countP p * E_edge := by
      have hterm (d : Edge (β → γ)) (hd : d ∈ g.edges) :
          (edgeEquations T d).countP (fun e ↦ decide (v ∈ e.scope)) ≤
            if p d then E_edge else 0 := by
        cases hpd : p d
        · rw [hzero d hd hpd]; simp
        · simp only [↓reduceIte]
          exact (List.countP_le_length ..).trans (length_edgeEquations_le T d)
      have haux : ∀ l : List (Edge (β → γ)),
          (∀ d ∈ l, (edgeEquations T d).countP (fun e ↦ decide (v ∈ e.scope)) ≤
            if p d then E_edge else 0) →
          (l.map fun d ↦ (edgeEquations T d).countP (fun e ↦ decide (v ∈ e.scope))).sum ≤
            l.countP p * E_edge := by
        intro l hl
        induction l with
        | nil => simp
        | cons d ds ih =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons]
          have hd := hl d (List.mem_cons_self ..)
          have hds := ih fun x hx ↦ hl x (List.mem_cons_of_mem d hx)
          cases hpd : p d <;> simp only [hpd, Bool.false_eq_true, ↓reduceIte, add_zero,
            Nat.add_mul, one_mul] at hd ⊢ <;> omega
      exact haux g.edges hterm
    by_cases heven : v % 2 = 0
    · refine (hsum_le (fun d ↦ decide (d.dst = (Nat.unpair (v / 2)).1)) fun d _ hne ↦ ?_).trans
        (Nat.mul_le_mul_right E_edge (hdst _))
      rw [List.countP_eq_zero]
      intro c hc hmem
      have hvc : v ∈ c.scope := of_decide_eq_true hmem
      obtain ⟨f, _, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨r, _, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨g', _, rfl⟩ := List.mem_map.mp hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvc
      rcases hvc with h1 | h2 | h3
      · simp only [rightVar] at h1
        have hp : Nat.pair d.dst (T.rightIdx (foldArg T.pivot f)) = v / 2 := by omega
        have hdst_eq : d.dst = (Nat.unpair (v / 2)).1 := by rw [← hp, Nat.unpair_pair]
        simp [hdst_eq] at hne
      · simp only [leftVar] at h2; omega
      · simp only [leftVar] at h3; omega
    · refine (hsum_le (fun d ↦ decide (d.src = (Nat.unpair (v / 2)).1)) fun d _ hne ↦ ?_).trans
        (Nat.mul_le_mul_right E_edge (hsrc _))
      rw [List.countP_eq_zero]
      intro c hc hmem
      have hvc : v ∈ c.scope := of_decide_eq_true hmem
      obtain ⟨f, _, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨r, _, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨g', _, rfl⟩ := List.mem_map.mp hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvc
      rcases hvc with h1 | h2 | h3
      · simp only [rightVar] at h1; omega
      · simp only [leftVar] at h2
        have hp : Nat.pair d.src (T.leftIdx g') = v / 2 := by omega
        have hsrc_eq : d.src = (Nat.unpair (v / 2)).1 := by rw [← hp, Nat.unpair_pair]
        simp [hsrc_eq] at hne
      · simp only [leftVar] at h3
        have hp : Nat.pair d.src (T.leftIdx ((f ∘ d.constraint) + g' + noiseMask r)) = v / 2 := by
          omega
        have hsrc_eq : d.src = (Nat.unpair (v / 2)).1 := by rw [← hp, Nat.unpair_pair]
        simp [hsrc_eq] at hne

/-! ### 4. NP-Hardness of Bounded-Occurrence MAX-E3LIN-2 -/

private theorem countSat_div_add_countUnsat_div_local {F : CSP Bool ℕ} (hF : 0 < F.length)
    (σ : ℕ → Bool) :
    (F.countP (Constraint.eval CSP.paritySem σ) : ℝ) / F.length +
      (F.countP (fun c ↦ !Constraint.eval CSP.paritySem σ c) : ℝ) / F.length = 1 := by
  have hsplit : F.countP (Constraint.eval CSP.paritySem σ) +
      F.countP (fun c ↦ !Constraint.eval CSP.paritySem σ c) = F.length :=
    (List.length_eq_countP_add_countP (Constraint.eval CSP.paritySem σ) (l := F)).symm
  rw [← add_div, ← Nat.cast_add, hsplit, div_self (Nat.cast_ne_zero.2 hF.ne')]

/-- For every `0 < δ`, `0 < ε` with `1 / 2 + ε < 1 - δ`, there exists a constant occurrence bound
`d_occ ≥ 1` such that `GapBoundedOccThreeXOR d_occ (1 - δ) (1 / 2 + ε)` is NP-hard. -/
theorem GapBoundedOccThreeXOR_npHard {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hgap : 1 / 2 + ε < 1 - δ) :
    ∃ d_occ : ℕ, 1 ≤ d_occ ∧
      PromiseProblem.NPHard (encCSP encBool encNat)
        (GapBoundedOccThreeXOR d_occ (1 - δ) (1 / 2 + ε)) := by
  let m : ℕ := Nat.ceil (2 / δ) + 3
  have hm2 : 2 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by positivity
  have hinv_le : 1 / (m : ℝ) ≤ δ / 2 := by
    have hm_ge : 2 / δ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 3)
    rw [div_le_iff₀ hm0, div_mul_eq_mul_div, le_div_iff₀ two_pos]
    rw [div_le_iff₀ hδ] at hm_ge; linarith
  have hinv_lt_half : 1 / (m : ℝ) < 1 / 2 :=
    one_div_lt_one_div_of_lt two_pos (by exact_mod_cast (by omega : 2 < m))
  obtain ⟨η, hη0, hη1, hdich⟩ :=
    gapLabelCover_dichotomy_lt_one (ε := ε / 8) (δ := 1 / (m : ℝ))
      (by linarith) (by positivity) hinv_lt_half
  set c_deg : ℝ := min 1 ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * Fintype.card DinurLabel) /
      (2 * (1 + Fintype.card DinurLabel))
  have hc_deg_pos : 0 < c_deg := by
    dsimp only [c_deg]
    have hcard_pos : (0 : ℝ) < Fintype.card DinurLabel := by
      have hcard_eq : Fintype.card DinurLabel = 2 * 257 ^ 12 := by
        simpa only [Fintype.card_eq_nat_card] using
          card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
      rw [hcard_eq]
      positivity
    have hmin_pos : 0 < min (1 : ℝ) ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) *
        Fintype.card DinurLabel) := lt_min one_pos (by positivity)
    positivity
  have hc_deg_le : c_deg ≤ 1 := by
    dsimp only [c_deg]
    have hden : (1 : ℝ) ≤ 2 * (1 + Fintype.card DinurLabel) := by
      have : (0 : ℝ) ≤ Fintype.card DinurLabel := Nat.cast_nonneg _
      linarith
    exact (div_le_one (by linarith)).mpr ((min_le_left _ _).trans hden)
  set eps0 : ℝ := c_deg * (1 / 2 ^ 61)
  have heps0_pos : 0 < eps0 := by dsimp only [eps0]; positivity
  have heps0_le : eps0 ≤ 1 := by
    dsimp only [eps0]
    have : (1 / 2 ^ 61 : ℝ) ≤ 1 := by norm_num
    nlinarith
  let baseLC : ℝ := 1 - (eps0 / 2) ^ 3 / 6000
  have hbaseLC_nonneg : 0 ≤ baseLC := by
    dsimp only [baseLC]
    have : (eps0 / 2) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  have hbaseLC_lt1 : baseLC < 1 := by
    dsimp only [baseLC]
    have hpos : 0 < (eps0 / 2) ^ 3 / 6000 := by positivity
    linarith
  let wMax : ℝ := min (δ / 2) (ε / 4)
  let baseDrop : ℝ := 1 - 1 / (m : ℝ)
  have hbaseDrop1 : baseDrop < 1 := sub_lt_self 1 (by positivity)
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one hη0 hbaseLC_lt1
  obtain ⟨n₂, hn₂⟩ := exists_pow_lt_of_lt_one (lt_min (by linarith) (by linarith) : 0 < wMax)
    hbaseDrop1
  let n : ℕ := max n₁ n₂ + 1
  let k : ℕ := 21 * n
  let β := Fin k → DinurAlpha × DinurAlpha
  let γ := Fin k → DinurAlpha
  have hcard_ge : n₂ ≤ Fintype.card β := by
    have hcard_β : Fintype.card β = (128 * 128) ^ k := by simp [β, DinurAlpha, Fintype.card_prod]
    have := Nat.lt_two_pow_self (n := k)
    have := Nat.pow_le_pow_left (by norm_num : 2 ≤ 128 * 128) k
    have : n₂ ≤ n := (le_max_right n₁ n₂).trans (Nat.le_succ _)
    dsimp only [k] at *; omega
  set w : ℝ := (1 - 1 / (m : ℝ)) ^ Fintype.card β
  have hw_lt : w < wMax :=
    (pow_le_pow_of_le_one (by dsimp only [baseDrop]; linarith) hbaseDrop1.le hcard_ge).trans_lt hn₂
  have hw_lt_δ : w < δ / 2 := hw_lt.trans_le (min_le_left _ _)
  have hw_lt_ε : w < ε / 4 := hw_lt.trans_le (min_le_right _ _)
  let a₀ : DinurAlpha := (false, fun _ ↦ false)
  let b₀ : DinurAlpha := (true, fun _ ↦ false)
  have hab₀ : a₀ ≠ b₀ := by decide
  let pairs : List (DinurAlpha × DinurAlpha) := allList (DinurAlpha × DinurAlpha)
  have hpairs : ∀ p, p ∈ pairs := mem_allList
  let y₀ : γ := fun _ ↦ a₀
  let T : Tables β γ m := Tables.ofFintype m y₀
  have hT : T.Valid := Tables.valid_ofFintype m y₀
  let D_deg : ℕ := 1 + Fintype.card DinurLabel
  let d_occ : ℕ :=
    max 1 ((2 * D_deg) ^ k * (T.rightQueries.length * T.noiseDigits.length * T.leftQueries.length))
  refine ⟨d_occ, le_max_left 1 _, ?_⟩
  let toLC : Graph (DinurAlpha → DinurAlpha → Bool) → Graph (β → γ) :=
    fun g ↦ LabelCoverRepetition.pow k
      (LabelCoverIncidence.reduce pairs a₀ b₀ (Graph.deloop (degreeReduceTable g)))
  let fullRed : Graph (DinurAlpha → DinurAlpha → Bool) → CSP Bool ℕ :=
    fun g ↦ reduce T (toLC g)
  have hpoly : ComputableInPolyTime fullRed
      (Graph.encoding encConstraintTable) (encCSP encBool encNat) :=
    (isPolyTime_reduce T (encPi (encPair encBool (encPi encBool)))).comp
      ((LabelCoverRepetition.isPolyTime_pow (encPair encBool (encPi encBool)) k).comp
        ((LabelCoverIncidence.isPolyTime_reduce pairs a₀ b₀ (encPair encBool (encPi encBool))).comp
          (Graph.isPolyTime_deloop.comp isPolyTime_degreeReduceTable)))
  have hocc_all (g : Graph (DinurAlpha → DinurAlpha → Bool)) (v : ℕ) :
      (fullRed g).countP (fun e ↦ decide (v ∈ e.scope)) ≤ d_occ := by
    have h1 := degreeReduceTable_degree_le g
    have h2 := deloop_degree_le (degreeReduceTable g) (fun u ↦ (h1 u).1) (fun u ↦ (h1 u).2)
    have h3 := incidence_degree_le pairs a₀ b₀ (Graph.deloop (degreeReduceTable g))
      (by omega : 1 ≤ D_deg) (fun u ↦ (h2 u).1) (fun u ↦ (h2 u).2)
    have h4 := pow_degree_le k
      (LabelCoverIncidence.reduce pairs a₀ b₀ (Graph.deloop (degreeReduceTable g)))
      (fun u ↦ (h3 u).1) (fun u ↦ (h3 u).2)
    have h2le : 2 ≤ 2 * D_deg := by omega
    exact reduce_occ_le T (toLC g)
      (fun u ↦ (h4 u).1.trans (Nat.pow_le_pow_left h2le k))
      (fun u ↦ (h4 u).2) v
  have hlog :
      Real.logb 2 (Fintype.card (DinurAlpha × DinurAlpha) * Fintype.card DinurAlpha) = 21 := by
    rw [show (Fintype.card (DinurAlpha × DinurAlpha) * Fintype.card DinurAlpha : ℝ) =
        2 ^ (21 : ℝ) by
      simp only [DinurAlpha, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
        Fintype.card_fin]
      norm_num]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  have hcard_lc : 2 ≤ Fintype.card (DinurAlpha × DinurAlpha) * Fintype.card DinurAlpha := by
    simp [DinurAlpha, Fintype.card_prod]
  refine GapTwoCSP_npHard.trans ⟨fullRed, hpoly, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · rw [mem_yes_GapBoundedOccThreeXOR]
    refine ⟨⟨length_reduce_pos hm2 hT (toLC g), hocc_all g⟩, scopes_reduce hT (toLC g), ?_⟩
    have hsat_deg : ((degreeReduceTable g).toGraph id).Satisfiable :=
      (degreeReduceTable_semantics g).1.mpr (mem_yes_GapTwoCSP.mp hg)
    have hsat_lc : ((toLC g).toGraph projectionEval).Satisfiable :=
      LabelCoverRepetition.satisfiable_pow k
        (LabelCoverIncidence.satisfiable_reduce pairs hpairs a₀ b₀
          ((Graph.satisfiable_deloop_iff _).mpr hsat_deg))
    have hlc_yes : toLC g ∈ (GapLabelCover β γ 1 η).yes := by
      rw [GapLabelCover, PromiseProblem.mem_yes_gapMax,
        (ConstraintGraph.unsatVal_eq_zero_iff _).mpr hsat_lc]
      norm_num
    by_cases hedge : (toLC g).edges = []
    · dsimp only [fullRed]
      rw [reduce_of_edges_nil T hedge,
        (CSP.unsatVal_eq_zero_iff CSP.paritySem [trivialEq]).mpr ⟨fun _ ↦ false, by decide⟩]
      linarith
    · obtain ⟨B, A_tbl, hB, hprob⟩ := (hdich hedge).1 hlc_yes
      obtain ⟨σ, hσ⟩ := exists_countSat_reduce_ge hm2 hT hedge hB A_tbl
      rw [hprob] at hσ
      linarith [countSat_div_add_countUnsat_div_local (length_reduce_pos hm2 hT (toLC g)) σ,
        CSP.unsatVal_le CSP.paritySem (fullRed g) σ]
  · rw [mem_no_GapBoundedOccThreeXOR hgap]
    refine ⟨⟨length_reduce_pos hm2 hT (toLC g), hocc_all g⟩, scopes_reduce hT (toLC g), ?_⟩
    have hno := (mem_no_GapTwoCSP (by norm_num)).mp hg
    have hdeg_gap : eps0 ≤ ((degreeReduceTable g).toGraph id).unsatVal := by
      have h1 := (degreeReduceTable_semantics g).2
      have h2 : 1 / 2 ^ 61 ≤ (g.toGraph id).unsatVal := by linarith
      exact (mul_le_mul_of_nonneg_left h2 hc_deg_pos.le).trans h1
    have hinc_gap : eps0 / 2 ≤
        ((LabelCoverIncidence.reduce pairs a₀ b₀
          (Graph.deloop (degreeReduceTable g))).toGraph projectionEval).unsatVal := by
      have h1 := LabelCoverIncidence.half_unsatVal_le_reduce pairs a₀ b₀ hab₀
        (Graph.deloop (degreeReduceTable g))
      rw [Graph.unsatVal_deloop] at h1
      linarith
    have hpow := LabelCoverRepetition.one_sub_unsatVal_pow_le
      (LabelCoverIncidence.noParallelEdges_reduce pairs a₀ b₀ (Graph.isLoopless_deloop _))
      hcard_lc (ε := eps0 / 2) hinc_gap k
    rw [hlog] at hpow
    have hlc_no : toLC g ∈ (GapLabelCover β γ 1 η).no := by
      rw [GapLabelCover, PromiseProblem.mem_no_gapMax]
      have hk : (k : ℝ) / 21 = n := by push_cast [k]; ring
      rw [hk, Real.rpow_natCast] at hpow
      exact ⟨hpow.trans <| (pow_le_pow_of_le_one hbaseLC_nonneg hbaseLC_lt1.le
        ((le_max_left n₁ n₂).trans (Nat.le_succ _))).trans hn₁.le, hη1⟩
    have hedge : (toLC g).edges ≠ [] := by
      intro hnil
      rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hlc_no
      have hsat : ((toLC g).toGraph projectionEval).Satisfiable :=
        ⟨fun _ ↦ ((fun _ ↦ (a₀, a₀)), y₀),
          fun i ↦ absurd (i.isLt.trans_eq (congrArg List.length hnil)) (Nat.not_lt_zero _)⟩
      rw [(ConstraintGraph.unsatVal_eq_zero_iff _).2 hsat] at hlc_no; linarith
    refine sub_le_comm.mp ((CSP.le_unsatVal_iff _ _).2 fun σ ↦ ?_)
    have hprob := (hdich hedge).2 hlc_no (decodeRight T σ) (decodeLeft T σ) (isOdd_decodeRight T σ)
    have h1w : 0 < 1 - w := by linarith
    have hsat_le : _ ≤ 1 / 2 + ε := (countSat_reduce_div_length_le hm2 hT hedge σ).trans <|
      (div_le_div_of_nonneg_right hprob h1w.le).trans ((div_le_iff₀ h1w).2 (by
        have hmul : (1 / 2 + ε) * w ≤ (1 / 2 + ε) * (ε / 4) :=
          mul_le_mul_of_nonneg_left hw_lt_ε.le (by linarith)
        have hε2 : ε < 1 / 2 := by linarith
        nlinarith only [hprob, hmul, hε, hε2]))
    linarith [countSat_div_add_countUnsat_div_local (length_reduce_pos hm2 hT (toLC g)) σ]

end CslibFrontier.Complexity

end
